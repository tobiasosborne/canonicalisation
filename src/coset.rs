//! Signed word canonicalisation by branch-and-bound on a stabilizer chain.
//!
//! A search node represents a transporter followed by the subgroup fixing
//! all earlier base points. The search compares unsigned words. The chain
//! includes two sign points so that it also retains sign-reversing fixers.
//!
//! Base points alternate between output positions and the labels that the
//! least word has there. Symmetries of the input found along the way merge
//! the branches they exchange, so repeated factors cost one branch each.
//!
//! [`canonicalise`] returns the answer. [`certify`] also returns evidence
//! that can be replayed without trusting the search.

mod ceiling;
mod certificate;
mod chain;
mod search;

use std::collections::TryReserveError;
use std::fmt;
use std::sync::OnceLock;

pub use certificate::{Certificate, write_certificate};

use crate::analysis::{AnalysisError, Embedding};
use crate::group::{Permutation, PermutationError, StabilizerChain};
use crate::order::Order;
use crate::{CanonicalisationError, Generator, Sign, validate_action};
use chain::{Chain, Images};
use search::Search;

/// Failure to complete a coset search.
#[derive(Debug)]
pub enum CosetError {
    /// The input word or an action generator was invalid.
    InvalidAction(CanonicalisationError),
    /// Completing the search requires more nodes than the caller permits.
    NodeBudgetExceeded {
        /// Maximum number of visited nodes, including the root.
        node_budget: usize,
    },
    /// The embedded action or its chains could not be constructed.
    Analysis(AnalysisError),
    /// The inverse transversal for a known orbit point could not be obtained.
    ///
    /// The current search keeps its own transversals and does not return this.
    TransversalUnavailable {
        /// Base point of the stabilizer level.
        base: usize,
        /// Point in the orbit of the base point.
        point: usize,
    },
}

impl fmt::Display for CosetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidAction(error) => error.fmt(f),
            Self::NodeBudgetExceeded { node_budget } => {
                write!(f, "coset search exceeds the node budget of {node_budget}")
            }
            Self::Analysis(error) => error.fmt(f),
            Self::TransversalUnavailable { base, point } => {
                write!(
                    f,
                    "cannot obtain inverse transversal for point {point} at base {base}"
                )
            }
        }
    }
}

impl std::error::Error for CosetError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::InvalidAction(error) => Some(error),
            Self::Analysis(error) => Some(error),
            Self::NodeBudgetExceeded { .. } | Self::TransversalUnavailable { .. } => None,
        }
    }
}

impl From<AnalysisError> for CosetError {
    fn from(error: AnalysisError) -> Self {
        Self::Analysis(error)
    }
}

impl From<PermutationError> for CosetError {
    fn from(error: PermutationError) -> Self {
        Self::Analysis(error.into())
    }
}

impl From<TryReserveError> for CosetError {
    fn from(error: TryReserveError) -> Self {
        Self::Analysis(error.into())
    }
}

/// Counts from a complete coset search.
///
/// A visited node contributes to at most one of the other counts. A node
/// contributes to none if a symmetry or a better word settles its branch first.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SearchStats {
    /// Nodes inspected, including the root, and excluding skipped singleton levels.
    pub visited: usize,
    /// Nodes split into smaller cosets.
    pub expanded: usize,
    /// Nodes whose lower bound was strictly greater than the incumbent word.
    pub pruned: usize,
    /// Nodes with the same unsigned word and residual subgroup as an earlier node.
    pub reused: usize,
    /// Nodes whose residual subgroup fixes their unsigned word.
    pub leaves: usize,
}

/// The parts of a result shared by both entry points.
#[derive(Debug)]
struct Answer {
    word: Vec<usize>,
    sign: Sign,
    transporter: Generator,
    stabiliser_generators: Vec<Generator>,
    stats: SearchStats,
}

/// The least word, its signed transport, and the full input stabiliser.
#[derive(Debug)]
pub struct CosetCanonicalisation {
    answer: Answer,
    degree: usize,
    group_generators: Vec<Permutation>,
    group_lengths: Vec<usize>,
    stabiliser_lengths: Vec<usize>,
    group_chain: OnceLock<StabilizerChain>,
    stabiliser_chain: OnceLock<StabilizerChain>,
}

impl CosetCanonicalisation {
    /// Returns the lexicographically least reachable word.
    pub fn word(&self) -> &[usize] {
        &self.answer.word
    }

    /// Returns the sign of the least word, with zero when both signs reach it.
    pub fn sign(&self) -> Sign {
        self.answer.sign
    }

    /// Returns a signed action taking the input to the least word.
    pub fn transporter(&self) -> &Generator {
        &self.answer.transporter
    }

    /// Returns a negative action fixing the unsigned input, if one exists.
    ///
    /// Applying it before the transporter witnesses the other sign.
    pub fn odd_stabiliser(&self) -> Option<&Generator> {
        self.stabiliser_generators()
            .iter()
            .find(|fixer| fixer.negative)
    }

    /// Returns generators for the subgroup fixing the unsigned input.
    ///
    /// The generators are sorted by their embedded point images.
    pub fn stabiliser_generators(&self) -> &[Generator] {
        &self.answer.stabiliser_generators
    }

    /// Returns the exact order of the full input group.
    pub fn group_order(&self) -> Order {
        self.group_lengths.iter().copied().product()
    }

    /// Returns the exact order of the subgroup fixing the unsigned input.
    pub fn stabiliser_order(&self) -> Order {
        self.stabiliser_lengths.iter().copied().product()
    }

    /// Returns whether the group contains an element that only flips the sign.
    pub(crate) fn has_odd_identity(&self) -> bool {
        // The sign points stay last in every base order used by the search.
        self.group_lengths.iter().rev().nth(1) == Some(&2)
    }

    /// Returns the orbit lengths of the group and of the stabiliser at every
    /// base point except the sign.
    pub(crate) fn unsigned_factors(&self) -> [&[usize]; 2] {
        [&self.group_lengths, &self.stabiliser_lengths]
            .map(|lengths| &lengths[..lengths.len().saturating_sub(2)])
    }

    /// Returns the exact number of distinct unsigned words in the orbit.
    pub fn orbit_size(&self) -> Order {
        quotient(
            self.group_lengths.iter().copied(),
            self.stabiliser_lengths.iter().copied(),
        )
    }

    /// Returns the chain for the full input group.
    ///
    /// The search uses other base orders. The first call builds this chain on
    /// the natural base order. [`Self::group_order`] does not need it.
    pub fn group_chain(&self) -> &StabilizerChain {
        self.group_chain
            .get_or_init(|| build_natural(self.degree, &self.group_generators))
    }

    /// Returns the chain for the subgroup fixing the unsigned input.
    ///
    /// The first call builds it. [`Self::stabiliser_order`] does not need it.
    pub fn stabiliser_chain(&self) -> &StabilizerChain {
        self.stabiliser_chain.get_or_init(|| {
            let embedding = Embedding::new(self.word().len(), self.transporter().labels.len())
                .expect("the degree was already accepted");
            let fixers: Vec<_> = self
                .stabiliser_generators()
                .iter()
                .map(|fixer| {
                    embedding
                        .encode(fixer)
                        .expect("a stored fixer consists of permutations")
                })
                .collect();
            build_natural(self.degree, &fixers)
        })
    }

    /// Returns the search counts.
    pub fn stats(&self) -> SearchStats {
        self.answer.stats
    }
}

fn build_natural(degree: usize, generators: &[Permutation]) -> StabilizerChain {
    StabilizerChain::build(degree, generators).expect("all generators have the embedding degree")
}

/// Divides one product of orbit lengths by another that divides it.
fn quotient(group: impl Iterator<Item = usize>, subgroup: impl Iterator<Item = usize>) -> Order {
    let mut order: Order = group.product();
    for factor in subgroup {
        order.div_exact_assign(factor);
    }
    order
}

/// Canonicalises an arbitrary signed word action by depth-first coset search.
///
/// The budget counts visited cosets, including the root, pruned branches and
/// reused nodes. Singleton levels require no visit, and neither do branches
/// that a known symmetry of the input exchanges with a visited one. The
/// chains and point-orbit bounds are computed independently of the budget.
///
/// # Errors
///
/// Returns an error for an invalid action, an exhausted budget, or failure
/// to construct the embedded search and chains. Validation precedes the
/// budget check.
pub fn canonicalise(
    input: &[usize],
    label_count: usize,
    generators: &[Generator],
    node_budget: usize,
) -> Result<CosetCanonicalisation, CosetError> {
    let action = Embedded::new(input, label_count, generators, node_budget)?;
    if action.generators.iter().all(is_identity) {
        // Dense tables are unnecessary for a trivial group. Construct just
        // the output identity, including its explicit label domain.
        let mut labels = Vec::new();
        labels.try_reserve_exact(label_count)?;
        labels.extend(0..label_count);
        return Ok(CosetCanonicalisation {
            answer: Answer {
                word: input.to_vec(),
                sign: Sign::Positive,
                transporter: Generator {
                    negative: false,
                    positions: (0..input.len()).collect(),
                    labels,
                },
                stabiliser_generators: Vec::new(),
                stats: SearchStats {
                    visited: 1,
                    leaves: 1,
                    ..SearchStats::default()
                },
            },
            degree: action.embedding.degree,
            group_generators: Vec::new(),
            group_lengths: Vec::new(),
            stabiliser_lengths: Vec::new(),
            group_chain: OnceLock::new(),
            stabiliser_chain: OnceLock::new(),
        });
    }

    let search = action.search(input, node_budget)?;
    let mut fixers = search.fixers.clone();
    fixers.sort_unstable();
    Ok(CosetCanonicalisation {
        answer: action.answer(&search, &fixers)?,
        degree: action.embedding.degree,
        group_lengths: search.chain.orbit_lengths(),
        stabiliser_lengths: search.stabiliser_lengths(),
        group_generators: action.generators,
        group_chain: OnceLock::new(),
        stabiliser_chain: OnceLock::new(),
    })
}

/// Canonicalises a signed word action and records replayable evidence.
///
/// The certificate determines the least word, its possible signs, a transport,
/// and the exact group and stabiliser orders. It lists a search over cosets of
/// a base and strong generating set, all derived from `generators`.
///
/// The budget applies to the search for the answer and again to the pass that
/// records its evidence. The second pass knows the answer and its symmetries.
///
/// # Errors
///
/// Returns the same errors as [`canonicalise`].
pub fn certify(
    input: &[usize],
    label_count: usize,
    generators: &[Generator],
    node_budget: usize,
) -> Result<Certificate, CosetError> {
    let action = Embedded::new(input, label_count, generators, node_budget)?;
    let search = action.search(input, node_budget)?;
    Certificate::new(search, &action, node_budget)
}

/// The caller's generators as permutations of position, label and sign points.
struct Embedded {
    embedding: Embedding,
    generators: Vec<Permutation>,
    /// The points used in dense tables, in order. A label is left out if no
    /// generator moves it and the input does not contain it. No reachable word
    /// contains it either, and the others keep their order.
    points: Vec<usize>,
}

impl Embedded {
    fn new(
        input: &[usize],
        label_count: usize,
        generators: &[Generator],
        node_budget: usize,
    ) -> Result<Self, CosetError> {
        validate_action(input, label_count, generators).map_err(CosetError::InvalidAction)?;
        if node_budget == 0 {
            return Err(CosetError::NodeBudgetExceeded { node_budget });
        }
        let embedding = Embedding::new(input.len(), label_count)?;
        let mut embedded = Vec::new();
        embedded.try_reserve_exact(generators.len())?;
        for generator in generators {
            embedded.push(embedding.encode(generator)?);
        }
        let mut used = vec![false; label_count];
        for &label in input {
            used[label] = true;
        }
        for generator in generators {
            for (label, &image) in generator.labels.iter().enumerate() {
                used[label] |= label != image;
            }
        }
        let labels = (0..label_count).filter(|&label| used[label]);
        let points = (0..input.len())
            .chain(labels.map(|label| input.len() + label))
            .chain([embedding.degree - 2, embedding.degree - 1])
            .collect();
        Ok(Self {
            embedding,
            generators: embedded,
            points,
        })
    }

    /// The name of a used point in the dense tables.
    fn name(&self, point: usize) -> u32 {
        self.points
            .binary_search(&point)
            .expect("generators preserve the used points") as u32
    }

    fn tables(&self) -> Vec<Images> {
        self.generators
            .iter()
            .map(|generator| {
                self.points
                    .iter()
                    .map(|&point| self.name(generator.images()[point]))
                    .collect()
            })
            .collect()
    }

    fn search(&self, input: &[usize], node_budget: usize) -> Result<Search, CosetError> {
        // Certificates and tables name points by `u32`. The largest value marks
        // a missing table entry.
        if u32::try_from(self.embedding.degree).is_err() {
            return Err(AnalysisError::UnsupportedDegree {
                position_count: input.len(),
                label_count: self.embedding.degree - 2 - input.len(),
            }
            .into());
        }
        let word: Vec<_> = input
            .iter()
            .map(|label| self.name(input.len() + label) - input.len() as u32)
            .collect();
        let chain = Chain::build(
            (0..self.points.len() as u32).collect(),
            &self.tables(),
            None,
        );
        let mut search = Search::new(&word, chain, node_budget);
        search.run()?;
        Ok(search)
    }

    fn answer(&self, search: &Search, fixers: &[Images]) -> Result<Answer, CosetError> {
        let transporter = self.decode(search.transport())?;
        let stabiliser_generators: Vec<_> = fixers
            .iter()
            .map(|fixer| self.decode(fixer))
            .collect::<Result<_, _>>()?;
        // The sign is a character, so an odd fixer exists exactly if one of
        // the generators is odd.
        let sign = if stabiliser_generators.iter().any(|fixer| fixer.negative) {
            Sign::Zero
        } else if transporter.negative {
            Sign::Negative
        } else {
            Sign::Positive
        };
        let length = search.best.len();
        Ok(Answer {
            word: search
                .best
                .iter()
                .map(|&label| self.points[length + label as usize] - length)
                .collect(),
            sign,
            transporter,
            stabiliser_generators,
            stats: search.stats,
        })
    }

    fn decode(&self, images: &[u32]) -> Result<Generator, CosetError> {
        let mut result: Vec<_> = (0..self.embedding.degree).collect();
        for (&point, &image) in self.points.iter().zip(images) {
            result[point] = self.points[image as usize];
        }
        Ok(self.embedding.decode(&Permutation::new(result)?)?)
    }
}

fn is_identity(permutation: &Permutation) -> bool {
    permutation
        .images()
        .iter()
        .copied()
        .eq(0..permutation.degree())
}

#[cfg(test)]
mod tests;
