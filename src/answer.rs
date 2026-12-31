//! Borrow a representative, a transport coset, a coefficient and the evidence
//! for each claim. Products act in written order. The displayed group acts on
//! the **input**, before the displayed transport.
//!
//! A producer can supply all these data without proving any of them. Check
//! [`Canon::evidence`] before relying on completeness. In particular, a
//! subgroup of the input stabiliser describes only a subset of the transports.
//!
//! The [guide](https://github.com/tobiasosborne/canonicalisation/blob/main/docs/answer.md)
//! has an example for each convention and lists the evidence each entry point
//! can award. The
//! [proof](https://github.com/tobiasosborne/canonicalisation/blob/main/docs/proofs/common-answer.md)
//! names the Lean theorem or the assumption behind each claim.
//!
//! ```
//! use canonicalisation::{Generator, Sign, answer::*, coset};
//!
//! let flip = Generator { negative: true, positions: vec![1, 0], labels: vec![0, 1] };
//! let group = [flip];
//! let solved = coset::canonicalise(&[1, 0], 2, &group, 16)?;
//! let view = solved.canon();
//! assert_eq!(view.representative(), &[0, 1]);
//! assert_eq!(view.coefficient().scalar(), Some(Sign::Negative));
//! assert_eq!(view.evidence().canonicality(), Support::Produced);
//! assert!(view.transports()?.contains(&group[0])?);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

mod membership;
mod qed;
mod sparse;
mod word;

pub use membership::Transports;
pub use qed::{
    QedAnswer, QedCanon, QedGroup, QedMarkCheckError, QedMarkClaim, QedMarkError, QedMarked,
    QedMarkedGraph, check_qed, check_qed_mark,
};
pub use sparse::{SparseAnswer, SparseCanon, check_sparse, covered};
pub use word::{Check, Request, Strategy, Submission, Word, WordAnswer, WordError};

use crate::coset::{Certificate, CosetCanonicalisation};
use crate::group::Permutation;
use crate::network::Move;
use crate::network::boundary::{BoundaryGroup, BoundarySign};
use crate::network::open::{Boundary, OpenAnalysis, OpenError, OpenNetwork};
use crate::order::Order;
use crate::sparse::Graph;
use crate::{Generator, Sign};

/// What the representative and the maps mean. Matching conventions alone
/// still do not establish that two inputs have the same frame or action.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Convention {
    /// Lexicographically least word. Positions pull back and labels push forward.
    Word,
    /// Least compiled mate word, then leg numbers in port order within each
    /// class. All three components of a move are pushforwards.
    Open(Boundary),
    /// The ordinary sparse solver's graph order, with vertex pushforwards.
    Sparse,
    /// The separately specified order of a sparse coverage search.
    SparseCoverage,
    /// Quartic atlas order. The transport acts on flags by pushforward.
    Quartic,
    /// Directed QED traversal with pinned legs and vertex pushforwards.
    /// For a marked diagram, minimise the sorted edge set on that graph.
    Qed,
}

/// A particular claim's strongest justification within this API.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Support {
    /// An unchecked assertion from the submitter.
    Claimed,
    /// Returned by a solver. A certificate waiting for replay also has this status.
    Produced,
    /// Established by the indicated Rust check against the caller's problem.
    Checked,
}

/// What the reported order establishes about the *full* input stabiliser.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OrderEvidence {
    /// The producer reports this order. Nothing has rechecked it.
    Produced,
    /// The checked subgroup has exactly this order. A larger group remains possible.
    LowerBound,
    /// A complete replay established equality with the full stabiliser order.
    /// See [`Evidence`] for what such a replay can share with the producer.
    Exact,
}

/// The original input to which a check is bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Subject<'a> {
    Word(Word<'a>),
    Sparse(&'a Graph),
    Qed(&'a crate::qed::Graph),
    QedMarked(&'a crate::qed::Graph, &'a [crate::qed::Edge]),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Replay<'a> {
    None,
    Witnesses {
        subject: Subject<'a>,
        coefficient: bool,
    },
    Complete(Subject<'a>),
}

/// Evidence stays attached to the borrowed data. Only the checkers in this
/// module can award checked status. No caller-supplied flags are trusted.
///
/// A complete replay here is a Rust recheck against the input. The QED
/// verifier shares its rooted traversal with the producer. Running a
/// separate Lean checker has its own acceptance result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Evidence<'a> {
    origin: Support,
    replay: Replay<'a>,
}

impl<'a> Evidence<'a> {
    const PRODUCED: Self = Self {
        origin: Support::Produced,
        replay: Replay::None,
    };

    /// The problem actually checked, including the signed generating set for a word.
    pub fn checked_against(self) -> Option<Subject<'a>> {
        match self.replay {
            Replay::None => None,
            Replay::Witnesses { subject, .. } | Replay::Complete(subject) => Some(subject),
        }
    }

    /// The displayed transport belongs to the allowed group and reaches this image.
    pub fn reachability(self) -> Support {
        match self.replay {
            Replay::None => self.origin,
            _ => Support::Checked,
        }
    }

    /// The displayed image is canonical in the stated convention.
    pub fn canonicality(self) -> Support {
        if self.complete_replay() {
            Support::Checked
        } else {
            self.origin
        }
    }

    /// Every displayed generator is allowed and fixes the input.
    pub fn fixers(self) -> Support {
        self.reachability()
    }

    /// The displayed group is the whole stabiliser. Together with reachability
    /// this settles whether the displayed coset contains *all* transports.
    pub fn completeness(self) -> Support {
        self.canonicality()
    }

    /// Scope of the count returned by [`Canon::stabiliser_order`].
    pub fn order(self) -> OrderEvidence {
        match self.replay {
            Replay::None => OrderEvidence::Produced,
            Replay::Witnesses { .. } => OrderEvidence::LowerBound,
            Replay::Complete(_) => OrderEvidence::Exact,
        }
    }

    /// The coefficient outcome. An exhibited odd fixer can already certify
    /// cancellation without a proof of minimality or of full generation.
    pub fn coefficient(self) -> Support {
        match self.replay {
            Replay::Complete(_)
            | Replay::Witnesses {
                coefficient: true, ..
            } => Support::Checked,
            _ => self.origin,
        }
    }

    /// Whether a complete replay settled every claim in this view.
    /// It need not be independent of the producer. See [`Evidence`].
    pub fn complete_replay(self) -> bool {
        matches!(self.replay, Replay::Complete(_))
    }
}

/// A limit stops the request without returning a partial answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Exhausted {
    /// The production search ran out of nodes, counting the root.
    Nodes { limit: usize },
    /// The independent replay needed more distinct unsigned images, including the root.
    Images { limit: usize },
}

/// The distinction between a result at the requested level and exhaustion.
/// Malformed problems and failed checks are separate errors.
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use]
pub enum Outcome<T> {
    Answer(T),
    Inconclusive(Exhausted),
}

/// A scalar outcome or a character conditional on how the legs move.
/// The transporter's own bit remains available even on cancellation.
#[derive(Clone, Copy, Debug)]
pub enum Coefficient<'a> {
    Scalar(Sign),
    Boundary {
        transport: &'a Move,
        group: &'a BoundaryGroup,
    },
}

impl Coefficient<'_> {
    /// A closed scalar. An open character needs the requested leg permutation.
    pub fn scalar(&self) -> Option<Sign> {
        match self {
            Self::Scalar(sign) => Some(*sign),
            Self::Boundary { .. } => None,
        }
    }

    /// Signs of transports inducing exactly this leg permutation. Returns
    /// `None` if that leg action is absent or the coefficient is scalar.
    /// Only an odd element in the pointwise kernel gives both signs.
    pub fn with_legs(&self, legs: &Permutation) -> Option<Sign> {
        let Self::Boundary { transport, group } = self else {
            return None;
        };
        let needed = legs.then(&transport.legs().inverse()).ok()?;
        let lift = group.lift(&needed)?;
        Some(if matches!(group.sign(), BoundarySign::Vanishing(_)) {
            Sign::Zero
        } else if lift.negative() ^ transport.negative() {
            Sign::Negative
        } else {
            Sign::Positive
        })
    }
}

/// Keep each producer's native order representation until a caller asks
/// for digits. Constructing a view does not build a chain or clone a count.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Size<'a> {
    Small(u128),
    Count(&'a Order),
    Factors(&'a [usize]),
    Coset(&'a CosetCanonicalisation),
    Certificate(&'a Certificate),
}

impl Size<'_> {
    fn order(self) -> Order {
        match self {
            Self::Small(n) => {
                let mut a = Order::from((n >> 64) as u64);
                a.mul_add_small(1 << 32, (n as u64) >> 32);
                a.mul_add_small(1 << 32, u64::from(n as u32));
                a
            }
            Self::Count(n) => n.clone(),
            Self::Factors(factors) => factors.iter().copied().product(),
            Self::Coset(solved) => solved.stabiliser_order(),
            Self::Certificate(cert) => cert.stabiliser_order(),
        }
    }
}

/// A read-only view over existing data. `R` is the representative, `T` the
/// transport, `S` a compact description of the input stabiliser, and `C`
/// the coefficient data. A solver can retain a specialised coefficient space
/// or a group with its own membership algorithm. No equality across frames
/// or conventions is implied.
#[derive(Debug)]
pub struct Canon<'a, R: ?Sized, T: ?Sized, S: ?Sized, C = Coefficient<'a>> {
    convention: Convention,
    representative: &'a R,
    transporter: &'a T,
    stabiliser: &'a S,
    size: Size<'a>,
    coefficient: C,
    evidence: Evidence<'a>,
}

impl<'a, R: ?Sized, T: ?Sized, S: ?Sized, C> Canon<'a, R, T, S, C> {
    pub(crate) fn produced(
        convention: Convention,
        representative: &'a R,
        transporter: &'a T,
        stabiliser: &'a S,
        size: Size<'a>,
        coefficient: C,
    ) -> Self {
        Self {
            convention,
            representative,
            transporter,
            stabiliser,
            size,
            coefficient,
            evidence: Evidence::PRODUCED,
        }
    }

    /// Which action conventions and choice of representative apply.
    pub fn convention(&self) -> Convention {
        self.convention
    }

    /// The displayed image. Its minimality can be a separate claim.
    pub fn representative(&self) -> &'a R {
        self.representative
    }

    /// One move from the input to the image.
    pub fn transporter(&self) -> &'a T {
        self.transporter
    }

    /// The displayed input subgroup. Its elements precede the transporter.
    pub fn stabiliser(&self) -> &'a S {
        self.stabiliser
    }

    /// Order of the displayed subgroup, and hence size of the displayed
    /// transport coset. See [`Evidence::order`] for the scope of this count.
    pub fn stabiliser_order(&self) -> Order {
        self.size.order()
    }

    /// The coefficient reading, including any boundary data.
    pub fn coefficient(&self) -> &C {
        &self.coefficient
    }

    /// Support for each property, including what was actually checked.
    pub fn evidence(&self) -> Evidence<'a> {
        self.evidence
    }
}

impl<'a, R: ?Sized, T: ?Sized, G, C> Canon<'a, R, T, [G], C> {
    /// Generators in **input** coordinates, without implicit conjugation.
    pub fn stabiliser_generators(&self) -> &'a [G] {
        self.stabiliser
    }
}

/// A lexicographic signed word.
pub type WordCanon<'a> = Canon<'a, [usize], Generator, [Generator]>;
/// A mate word under pushforwards of flags.
pub type FlagCanon<'a, C = Coefficient<'a>> = Canon<'a, [usize], [usize], [Vec<usize>], C>;
/// An open network with its group on occurrences, ports, legs and sign.
pub type OpenCanon<'a> = Canon<'a, OpenNetwork, Move, BoundaryGroup>;

impl CosetCanonicalisation {
    /// Borrow the solver output without constructing either natural-base chain.
    pub fn canon(&self) -> WordCanon<'_> {
        Canon::produced(
            Convention::Word,
            self.word(),
            self.transporter(),
            self.stabiliser_generators(),
            Size::Coset(self),
            Coefficient::Scalar(self.sign()),
        )
    }
}

impl Certificate {
    /// Borrow the claim in this certificate. A certificate alone confers no
    /// replay evidence.
    pub fn canon(&self) -> WordCanon<'_> {
        Canon::produced(
            Convention::Word,
            self.word(),
            self.transporter(),
            self.stabiliser_generators(),
            Size::Certificate(self),
            Coefficient::Scalar(self.sign()),
        )
    }
}

impl OpenAnalysis {
    /// Borrow the complete boundary action, including the internal kernel.
    pub fn canon(&self) -> OpenCanon<'_> {
        Canon::produced(
            Convention::Open(self.boundary()),
            self.canonical(),
            self.transport(),
            self.symmetry(),
            Size::Factors(self.symmetry().order_factors()),
            Coefficient::Boundary {
                transport: self.transport(),
                group: self.symmetry(),
            },
        )
    }
}

/// Analyse a typed open piece with the same explicit exhaustion convention
/// as [`Word::solve`]. The specialist output remains available for gluing.
pub fn open(
    network: &OpenNetwork,
    boundary: Boundary,
    node_budget: usize,
) -> Result<Outcome<OpenAnalysis>, OpenError> {
    match network.analyse(boundary, node_budget) {
        Ok(solved) => Ok(Outcome::Answer(solved)),
        Err(OpenError::Search(crate::coset::CosetError::NodeBudgetExceeded { node_budget })) => {
            Ok(Outcome::Inconclusive(Exhausted::Nodes {
                limit: node_budget,
            }))
        }
        Err(error) => Err(error),
    }
}

// Compile and run every Rust example in docs/answer.md. The link under src
// keeps this working in the published crate, which leaves out docs.
#[cfg(doctest)]
#[doc = include_str!("answer/guide.md")]
struct Guide;
