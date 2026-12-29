use std::borrow::Cow;
use std::collections::{HashSet, VecDeque};
use std::fmt;
use std::io::{self, Write};
use std::rc::Rc;

use crate::analysis::{AnalysisError, Embedding};
use crate::coset::{self, CosetCanonicalisation, CosetError};
use crate::group::StabilizerChain;
use crate::order::Order;
use crate::{
    CanonicalisationError, Generator, PermutationDomain, Sign, validate_action,
    validate_permutation,
};

use super::membership::PointSupport;
use super::{
    Canon, Coefficient, Convention, Evidence, Exhausted, Outcome, Replay, Size, Subject, Support,
    WordCanon,
};

/// An action supplied separately from any proposed solution. The position
/// permutation pulls back, the label permutation pushes forward and signs xor.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Word<'a> {
    pub input: &'a [usize],
    pub label_count: usize,
    pub generators: &'a [Generator],
}

/// What an independent check should establish.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Check {
    /// Reachability, valid fixers, their exact subgroup order, and any
    /// witnessed zero. Neither minimality nor full generation is required.
    Witnesses,
    /// Additionally check the minimum and full stabiliser by orbit and order.
    /// The budget counts distinct **unsigned** words, including the input.
    Complete { image_budget: usize },
}

/// A request for a word answer. The production budget and the optional
/// independent replay budget measure different things.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Request {
    /// Search nodes including the root. Either direct strategy costs one node.
    pub node_budget: usize,
    /// With `None`, return the producer's answer without replay.
    pub check: Option<Check>,
}

/// Which structural test succeeded. This choice confers no evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Strategy {
    /// All input generators fix the unsigned word. The whole group survives.
    Fixed,
    /// One generator squares to the identity on **all** points and moves the word.
    Involution,
    /// Exact general search on the original generators.
    Cosets,
}

/// Public, untrusted data. An omitted generator may give a valid lower bound.
/// Only [`Word::check`] can turn this record into a checked view.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Submission<'a> {
    pub representative: &'a [usize],
    pub transporter: &'a Generator,
    pub generators: &'a [Generator],
    pub order: Order,
    pub sign: Sign,
}

impl<'a> WordCanon<'a> {
    /// Write only the mathematical claim in `answer-v1` format. Supply the
    /// action and the required replay level separately to the checker.
    /// No evidence status, search trace or trusted flags are serialised.
    pub fn write_submission(&self, out: &mut impl Write) -> io::Result<()> {
        fn element(out: &mut impl Write, g: &Generator) -> io::Result<()> {
            write!(out, "{}", if g.negative { '-' } else { '+' })?;
            for i in g.positions.iter().chain(&g.labels) {
                write!(out, " {i}")?;
            }
            writeln!(out)
        }
        let c = self.submission();
        let sign = match c.sign {
            Sign::Positive => '+',
            Sign::Negative => '-',
            Sign::Zero => '0',
        };
        write!(out, "answer-v1\nresult {sign}")?;
        for i in c.representative {
            write!(out, " {i}")?;
        }
        write!(out, "\ntransporter ")?;
        element(out, c.transporter)?;
        writeln!(out, "fixers {}", c.generators.len())?;
        for g in c.generators {
            element(out, g)?;
        }
        writeln!(out, "order {}", c.order)
    }

    /// Extract the data for replay. This intentionally carries no evidence.
    pub fn submission(&self) -> Submission<'a> {
        Submission {
            representative: self.representative,
            transporter: self.transporter,
            generators: self.stabiliser,
            order: self.stabiliser_order(),
            sign: self.coefficient.scalar().expect("signed word coefficient"),
        }
    }
}

/// A bad problem, a failure constructing the action, or a rejected answer.
/// Budget exhaustion is reported separately by [`Outcome::Inconclusive`].
#[derive(Debug)]
pub enum WordError {
    InvalidAction(CanonicalisationError),
    Analysis(AnalysisError),
    Search(CosetError),
    /// Malformed, outside the group, or fails to reach the displayed word.
    Transport,
    /// Malformed, outside the group, or moves the input.
    Fixer {
        index: usize,
    },
    /// Order disagrees with that of the displayed subgroup.
    Order,
    /// The sign is inconsistent even with the displayed coset.
    Sign,
    /// An unsigned image is lexicographically smaller.
    Minimum,
    /// The displayed subgroup is proper.
    Coverage,
}

impl fmt::Display for WordError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidAction(e) => e.fmt(out),
            Self::Analysis(e) => e.fmt(out),
            Self::Search(e) => e.fmt(out),
            Self::Transport => out.write_str("the proposed transport is invalid"),
            Self::Fixer { index } => write!(out, "invalid input stabiliser generator {index}"),
            Self::Order => out.write_str("incorrect subgroup order"),
            Self::Sign => out.write_str("incorrect sign for the displayed coset"),
            Self::Minimum => out.write_str("a smaller word is reachable"),
            Self::Coverage => out.write_str("the displayed subgroup omits input symmetries"),
        }
    }
}

impl std::error::Error for WordError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::InvalidAction(e) => Some(e),
            Self::Analysis(e) => Some(e),
            Self::Search(e) => Some(e),
            _ => None,
        }
    }
}

impl From<AnalysisError> for WordError {
    fn from(error: AnalysisError) -> Self {
        Self::Analysis(error)
    }
}

// Keep the native coset result inline. Boxing it would allocate on the
// general path solely to make the two direct cases smaller on the stack.
#[allow(clippy::large_enum_variant)]
#[derive(Debug)]
enum Solution<'a> {
    Fixed {
        problem: Word<'a>,
        identity: Generator,
        order: Order,
        sign: Sign,
    },
    Involution {
        representative: Cow<'a, [usize]>,
        transporter: Cow<'a, Generator>,
    },
    Cosets(CosetCanonicalisation),
}

/// Owns the solver's native result, borrowing any data already present in the
/// input. Creating a view does not copy the word, the moves or the count.
#[derive(Debug)]
pub struct WordAnswer<'a> {
    solution: Solution<'a>,
    replay: Replay<'a>,
}

impl WordAnswer<'_> {
    /// Why the selected producer applies.
    pub fn strategy(&self) -> Strategy {
        match self.solution {
            Solution::Fixed { .. } => Strategy::Fixed,
            Solution::Involution { .. } => Strategy::Involution,
            Solution::Cosets(_) => Strategy::Cosets,
        }
    }

    /// Access the general engine's result, if selected.
    pub fn cosets(&self) -> Option<&CosetCanonicalisation> {
        match &self.solution {
            Solution::Cosets(solved) => Some(solved),
            _ => None,
        }
    }

    /// Borrow the answer at the evidence level actually obtained.
    pub fn canon(&self) -> WordCanon<'_> {
        let mut result: WordCanon<'_> = match &self.solution {
            Solution::Fixed {
                problem,
                identity,
                order,
                sign,
            } => Canon::produced(
                Convention::Word,
                problem.input,
                identity,
                problem.generators,
                Size::Count(order),
                Coefficient::Scalar(*sign),
            ),
            Solution::Involution {
                representative,
                transporter,
            } => Canon::produced(
                Convention::Word,
                representative.as_ref(),
                transporter.as_ref(),
                &[],
                Size::Small(1),
                Coefficient::Scalar(signs(transporter, &[])),
            ),
            Solution::Cosets(solved) => solved.canon(),
        };
        result.evidence.replay = self.replay;
        result
    }
}

fn chain_order(chain: &StabilizerChain) -> Order {
    chain.order_factors().iter().copied().product()
}

fn signs(t: &Generator, generators: &[Generator]) -> Sign {
    if generators.iter().any(|g| g.negative) {
        Sign::Zero
    } else if t.negative {
        Sign::Negative
    } else {
        Sign::Positive
    }
}

fn squares_to_one(p: &[usize]) -> bool {
    p.iter().enumerate().all(|(i, &j)| p.get(j) == Some(&i))
}

impl<'a> Word<'a> {
    /// Select a producer and independently check exactly what was requested.
    /// Both direct tests include the kernel and sign. Otherwise the original
    /// action is passed intact to the general coset engine.
    ///
    /// The action is validated even for a zero budget. A failed check is an
    /// error. Neither an error nor exhausted replay returns the producer's data.
    pub fn solve(self, request: Request) -> Result<Outcome<WordAnswer<'a>>, WordError> {
        let solution = match self.produce(request.node_budget) {
            Ok(solution) => solution,
            Err(WordError::Search(CosetError::NodeBudgetExceeded { node_budget })) => {
                return Ok(Outcome::Inconclusive(Exhausted::Nodes {
                    limit: node_budget,
                }));
            }
            Err(error) => return Err(error),
        };
        let mut answer = WordAnswer {
            solution,
            replay: Replay::None,
        };
        if let Some(check) = request.check {
            answer.replay = match self.verify(&answer.canon().submission(), check)? {
                Outcome::Answer(replay) => replay,
                Outcome::Inconclusive(limit) => return Ok(Outcome::Inconclusive(limit)),
            };
        }
        Ok(Outcome::Answer(answer))
    }

    fn validate(self) -> Result<(), WordError> {
        validate_action(self.input, self.label_count, self.generators)
            .map_err(WordError::InvalidAction)
    }

    fn identity(self) -> Result<Generator, AnalysisError> {
        let mut labels = Vec::new();
        labels.try_reserve_exact(self.label_count)?;
        labels.extend(0..self.label_count);
        Ok(Generator {
            negative: false,
            positions: (0..self.input.len()).collect(),
            labels,
        })
    }

    fn produce(self, node_budget: usize) -> Result<Solution<'a>, WordError> {
        // Use checked indexing before validation. Only the chosen branch
        // validates the whole action, exactly once on the production path.
        let fixed = self.generators.iter().all(|g| {
            g.positions.len() == self.input.len()
                && g.positions
                    .iter()
                    .zip(self.input)
                    .all(|(&j, v)| self.input.get(j).and_then(|&a| g.labels.get(a)) == Some(v))
        });
        if !fixed
            && !matches!(self.generators, [g]
            if squares_to_one(&g.positions) && squares_to_one(&g.labels))
        {
            return coset::canonicalise(self.input, self.label_count, self.generators, node_budget)
                .map(Solution::Cosets)
                .map_err(|e| match e {
                    CosetError::InvalidAction(error) => WordError::InvalidAction(error),
                    other => WordError::Search(other),
                });
        }
        self.validate()?;
        if node_budget == 0 {
            return Err(WordError::Search(CosetError::NodeBudgetExceeded {
                node_budget,
            }));
        }
        let embedding = Embedding::new(self.input.len(), self.label_count)?;
        if fixed {
            let t = self.identity()?;
            let support = PointSupport::new(&embedding, self.generators)?;
            let order = chain_order(&support.chain(&embedding, self.generators)?);
            return Ok(Solution::Fixed {
                problem: self,
                sign: signs(&t, self.generators),
                identity: t,
                order,
            });
        }
        // The only nonidentity group element moves the input. All labels,
        // including unused ones, were tested by the involution guard.
        let g = &self.generators[0];
        let image = g.positions.iter().map(|&j| g.labels[self.input[j]]);
        let (representative, transporter) = if image.clone().lt(self.input.iter().copied()) {
            (Cow::Owned(image.collect()), Cow::Borrowed(g))
        } else {
            (Cow::Borrowed(self.input), Cow::Owned(self.identity()?))
        };
        Ok(Solution::Involution {
            representative,
            transporter,
        })
    }

    /// Verify a submission against **this** signed group, input and ordering.
    /// The checker never calls a canonicaliser. It checks the proposal using
    /// fresh chains and, for full replay, an independent unsigned traversal.
    ///
    /// Witness-only acceptance checks that the sign agrees with the displayed
    /// coset. Only a witnessed zero then determines the full coefficient.
    pub fn check(
        self,
        submission: &'a Submission<'a>,
        check: Check,
    ) -> Result<Outcome<WordCanon<'a>>, WordError> {
        let replay = match self.verify(submission, check)? {
            Outcome::Answer(replay) => replay,
            Outcome::Inconclusive(limit) => return Ok(Outcome::Inconclusive(limit)),
        };
        Ok(Outcome::Answer(Canon {
            convention: Convention::Word,
            representative: submission.representative,
            transporter: submission.transporter,
            stabiliser: submission.generators,
            size: Size::Count(&submission.order),
            coefficient: Coefficient::Scalar(submission.sign),
            evidence: Evidence {
                origin: Support::Claimed,
                replay,
            },
        }))
    }

    fn verify(
        self,
        submission: &Submission<'_>,
        check: Check,
    ) -> Result<Outcome<Replay<'a>>, WordError> {
        self.validate()?;
        let n = self.input.len();
        let embedding = Embedding::new(n, self.label_count)?;
        // Derive the support solely from the action supplied by the caller.
        // Submitted maps must fix all omitted points individually.
        let support = PointSupport::new(&embedding, self.generators)?;
        let group = support.chain(&embedding, self.generators)?;
        let reaches = |g: &Generator, target: &[usize]| -> Result<bool, WordError> {
            if target.len() != n
                || validate_permutation(&g.positions, n, 0, PermutationDomain::Positions).is_err()
                || validate_permutation(&g.labels, self.label_count, 0, PermutationDomain::Labels)
                    .is_err()
            {
                return Ok(false);
            }
            Ok(g.positions
                .iter()
                .zip(target)
                .all(|(&j, &v)| g.labels[self.input[j]] == v)
                && support
                    .project(embedding.encode(g)?)
                    .map_err(AnalysisError::from)?
                    .is_some_and(|p| group.contains(&p)))
        };
        if !reaches(submission.transporter, submission.representative)? {
            return Err(WordError::Transport);
        }
        // The fixed strategy borrows this exact slice. Reuse the freshly
        // checked group only after establishing equality and checking fixation.
        let same = std::ptr::eq(submission.generators, self.generators)
            || submission.generators == self.generators;
        for (index, g) in submission.generators.iter().enumerate() {
            let valid = if same {
                g.fixes(self.input)
            } else {
                reaches(g, self.input)?
            };
            if !valid {
                return Err(WordError::Fixer { index });
            }
        }
        if signs(submission.transporter, submission.generators) != submission.sign {
            return Err(WordError::Sign);
        }
        let mut order = if same {
            chain_order(&group)
        } else {
            chain_order(&support.chain(&embedding, submission.generators)?)
        };
        if order != submission.order {
            return Err(WordError::Order);
        }

        let subject = Subject::Word(self);
        let Check::Complete { image_budget } = check else {
            return Ok(Outcome::Answer(Replay::Witnesses {
                subject,
                coefficient: submission.sign == Sign::Zero,
            }));
        };
        let Some((images, least)) = self.orbit(submission.representative, image_budget) else {
            return Ok(Outcome::Inconclusive(Exhausted::Images {
                limit: image_budget,
            }));
        };
        if !least {
            return Err(WordError::Minimum);
        }
        order *= images;
        if order != chain_order(&group) {
            return Err(WordError::Coverage);
        }
        Ok(Outcome::Answer(Replay::Complete(subject)))
    }

    // One shared allocation per distinct unsigned state. Never enumerate
    // kernel elements or double the queue for cancellation.
    fn orbit(self, candidate: &[usize], limit: usize) -> Option<(usize, bool)> {
        if limit == 0 {
            return None;
        }
        let root: Rc<[usize]> = Rc::from(self.input);
        let mut seen = HashSet::from([Rc::clone(&root)]);
        let mut queue = VecDeque::from([root]);
        let mut next = vec![0; self.input.len()];
        let mut least = candidate <= self.input;
        while let Some(word) = queue.pop_front() {
            for g in self.generators {
                g.apply_into(&word, &mut next);
                if seen.contains(next.as_slice()) {
                    continue;
                }
                if seen.len() == limit {
                    return None;
                }
                least &= candidate <= next.as_slice();
                let child = Rc::<[usize]>::from(next.as_slice());
                seen.insert(Rc::clone(&child));
                queue.push_back(child);
            }
        }
        Some((seen.len(), least))
    }
}
