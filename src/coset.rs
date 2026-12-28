//! Signed word canonicalisation by branch-and-bound on a stabilizer chain.
//!
//! A search node represents a transporter followed by the subgroup fixing
//! all earlier base points. The search compares unsigned words. The chain
//! includes two sign points so that it also retains sign-reversing fixers.

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet, TryReserveError};
use std::fmt;
use std::rc::Rc;
use std::vec::IntoIter;

use crate::analysis::{AnalysisError, Embedding};
use crate::group::{Permutation, PermutationError, StabilizerChain};
use crate::{CanonicalisationError, Generator, Sign, validate_action};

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
/// Each visited node contributes to exactly one of the other counts.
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

/// The least word, its signed transport, and the full input stabiliser.
#[derive(Debug)]
pub struct CosetCanonicalisation {
    word: Vec<usize>,
    sign: Sign,
    transporter: Generator,
    stabiliser_generators: Vec<Generator>,
    group_chain: StabilizerChain,
    stabiliser_chain: StabilizerChain,
    stats: SearchStats,
}

impl CosetCanonicalisation {
    /// Returns the lexicographically least reachable word.
    pub fn word(&self) -> &[usize] {
        &self.word
    }

    /// Returns the sign of the least word, with zero when both signs reach it.
    pub fn sign(&self) -> Sign {
        self.sign
    }

    /// Returns a signed action taking the input to the least word.
    pub fn transporter(&self) -> &Generator {
        &self.transporter
    }

    /// Returns a negative action fixing the unsigned input, if one exists.
    ///
    /// Applying it before the transporter witnesses the other sign.
    pub fn odd_stabiliser(&self) -> Option<&Generator> {
        self.stabiliser_generators
            .iter()
            .find(|fixer| fixer.negative)
    }

    /// Returns generators for the subgroup fixing the unsigned input.
    ///
    /// The generators are sorted by their embedded point images.
    pub fn stabiliser_generators(&self) -> &[Generator] {
        &self.stabiliser_generators
    }

    /// Returns the chain for the full input group.
    pub fn group_chain(&self) -> &StabilizerChain {
        &self.group_chain
    }

    /// Returns the chain for the subgroup fixing the unsigned input.
    pub fn stabiliser_chain(&self) -> &StabilizerChain {
        &self.stabiliser_chain
    }

    /// Returns the search counts.
    pub fn stats(&self) -> SearchStats {
        self.stats
    }
}

/// Canonicalises an arbitrary signed word action by depth-first coset search.
///
/// The chain embeds position points, then label points, then two sign points.
/// The budget counts visited cosets, including the root, pruned branches and
/// reused nodes. Singleton levels require no visit. The group chain and
/// point-orbit bounds are computed independently of the search budget.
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
    let group_chain = StabilizerChain::build(embedding.degree, &embedded)?;
    drop(embedded);
    if group_chain.order_factors().is_empty() {
        // The trivial chain has no dense tables. Construct just the output
        // identity action, including its explicitly represented label domain.
        let mut labels = Vec::new();
        labels.try_reserve_exact(label_count)?;
        labels.extend(0..label_count);
        return Ok(CosetCanonicalisation {
            word: input.to_vec(),
            sign: Sign::Positive,
            transporter: Generator {
                negative: false,
                positions: (0..input.len()).collect(),
                labels,
            },
            stabiliser_generators: Vec::new(),
            stabiliser_chain: group_chain.clone(),
            group_chain,
            stats: SearchStats {
                visited: 1,
                leaves: 1,
                ..SearchStats::default()
            },
        });
    }

    let mut search = Search::new(input, &group_chain, node_budget);
    search.run()?;
    let Search {
        best,
        fixers,
        stats,
        ..
    } = search;
    let mut fixers: Vec<_> = fixers.into_iter().collect();
    fixers.sort_unstable_by(|a, b| a.images().cmp(b.images()));
    let stabiliser_chain = StabilizerChain::build(embedding.degree, &fixers)?;
    let mut stabiliser_generators = Vec::new();
    stabiliser_generators.try_reserve_exact(fixers.len())?;
    for fixer in &fixers {
        stabiliser_generators.push(embedding.decode(fixer)?);
    }
    let transporter = embedding.decode(&best.transport)?;
    let sign = if stabiliser_generators.iter().any(|fixer| fixer.negative) {
        Sign::Zero
    } else if transporter.negative {
        Sign::Negative
    } else {
        Sign::Positive
    };
    Ok(CosetCanonicalisation {
        word: best.word.to_vec(),
        sign,
        transporter,
        stabiliser_generators,
        group_chain,
        stabiliser_chain,
        stats,
    })
}

#[derive(Clone)]
struct State {
    word: Rc<[usize]>,
    transport: Rc<Permutation>,
}

struct Level {
    base: usize,
    // The least tagged point in each point's orbit. The terminal level uses
    // no table because its bound is exactly the current word.
    orbit_minima: Option<Vec<usize>>,
    seen: HashMap<Rc<[usize]>, Rc<Permutation>>,
}

struct Child {
    point: usize,
    bound: Vec<usize>,
}

struct Frame {
    level: usize,
    state: State,
    children: IntoIter<Child>,
}

struct Search<'a> {
    group: &'a StabilizerChain,
    levels: Vec<Level>,
    best: State,
    fixers: HashSet<Permutation>,
    stats: SearchStats,
    node_budget: usize,
}

impl<'a> Search<'a> {
    fn new(input: &[usize], group: &'a StabilizerChain, node_budget: usize) -> Self {
        Self {
            group,
            levels: search_levels(group),
            best: State {
                word: Rc::from(input),
                transport: Rc::new(Permutation::identity(group.degree())),
            },
            fixers: HashSet::new(),
            stats: SearchStats::default(),
            node_budget,
        }
    }

    fn run(&mut self) -> Result<(), CosetError> {
        self.stats.visited = 1;
        let mut stack = Vec::new();
        if let Some(frame) = self.visit(0, self.best.clone())? {
            stack.push(frame);
        }
        while let Some(frame) = stack.last_mut() {
            let Some(child) = frame.children.next() else {
                stack.pop();
                continue;
            };
            if self.stats.visited == self.node_budget {
                return Err(CosetError::NodeBudgetExceeded {
                    node_budget: self.node_budget,
                });
            }
            self.stats.visited += 1;
            if child.bound.as_slice() > self.best.word.as_ref() {
                self.stats.pruned += 1;
                continue;
            }

            let base = self.levels[frame.level].base;
            let step = self.inverse_transversal(base, child.point)?;
            let next_level = frame.level + 1;
            let word = if self.levels[next_level].orbit_minima.is_none() {
                child.bound
            } else {
                apply(&frame.state.word, &step)
            };
            let state = State {
                word: Rc::from(word),
                transport: Rc::new(frame.state.transport.then(&step)?),
            };
            if let Some(child_frame) = self.visit(next_level, state)? {
                stack.push(child_frame);
            }
        }
        Ok(())
    }

    fn visit(&mut self, depth: usize, state: State) -> Result<Option<Frame>, CosetError> {
        let level = &mut self.levels[depth];
        if let Some(previous) = level.seen.get(state.word.as_ref()) {
            self.stats.reused += 1;
            // Both transports produce this word. Apply the earlier inverse
            // after the new transport to obtain a fixer of the input.
            let fixer = state.transport.then(&previous.inverse())?;
            self.retain(fixer)?;
            return Ok(None);
        }
        level.seen.try_reserve(1)?;
        level
            .seen
            .insert(state.word.clone(), state.transport.clone());

        let base = level.base;
        if self
            .group
            .stabilizer_generators(base)
            .all(|generator| fixes(&state.word, generator))
        {
            self.stats.leaves += 1;
            self.observe_leaf(state, base)?;
            return Ok(None);
        }
        self.stats.expanded += 1;
        let children = self.children(depth, &state.word)?;
        Ok(Some(Frame {
            level: depth,
            state,
            children: children.into_iter(),
        }))
    }

    fn observe_leaf(&mut self, state: State, base: usize) -> Result<(), CosetError> {
        match state.word.cmp(&self.best.word) {
            Ordering::Greater => return Ok(()),
            Ordering::Less => self.best = state.clone(),
            Ordering::Equal if state.transport != self.best.transport => {
                self.retain(state.transport.then(&self.best.transport.inverse())?)?;
            }
            Ordering::Equal => {}
        }

        let return_to_input = state.transport.inverse();
        for generator in self.group.stabilizer_generators(base) {
            // Every residual generator fixes this leaf's image. Conjugate it
            // back to the input, where it stays valid if the incumbent changes.
            let fixer = state.transport.then(generator)?.then(&return_to_input)?;
            self.retain(fixer)?;
        }
        Ok(())
    }

    fn retain(&mut self, fixer: Permutation) -> Result<(), CosetError> {
        if fixer.images().iter().copied().eq(0..fixer.degree()) || self.fixers.contains(&fixer) {
            return Ok(());
        }
        self.fixers.try_reserve(1)?;
        self.fixers.insert(fixer);
        Ok(())
    }

    fn children(&self, depth: usize, word: &[usize]) -> Result<Vec<Child>, CosetError> {
        let base = self.levels[depth].base;
        let orbit = self
            .group
            .stabilizer_orbit(base)
            .expect("a split occurs at a nontrivial base point");
        if orbit.len() > self.node_budget - self.stats.visited {
            return Err(CosetError::NodeBudgetExceeded {
                node_budget: self.node_budget,
            });
        }

        let mut children = Vec::new();
        children.try_reserve_exact(orbit.len())?;
        let mut position_minima = vec![usize::MAX; word.len()];
        let level = &self.levels[depth + 1];
        // Each coset consists of one inverse transversal followed by the
        // next residual subgroup. Sort by its lower bound and break ties
        // by the orbit point to make the transporter deterministic.
        for &point in orbit.iter() {
            let step = self.inverse_transversal(base, point)?;
            let bound = match &level.orbit_minima {
                Some(orbit_minima) => lower_bound(word, &step, orbit_minima, &mut position_minima),
                None => apply(word, &step),
            };
            children.push(Child { point, bound });
        }
        children.sort_unstable_by(|a, b| a.bound.cmp(&b.bound).then(a.point.cmp(&b.point)));
        Ok(children)
    }

    fn inverse_transversal(&self, base: usize, point: usize) -> Result<Permutation, CosetError> {
        self.group
            .inverse_transversal(base, point)
            .ok_or(CosetError::TransversalUnavailable { base, point })
    }
}

fn fixes(word: &[usize], permutation: &Permutation) -> bool {
    let images = permutation.images();
    let offset = word.len();
    word.iter()
        .enumerate()
        .all(|(source, &label)| images[offset + label] == offset + word[images[source]])
}

fn apply(word: &[usize], permutation: &Permutation) -> Vec<usize> {
    let images = permutation.images();
    let offset = word.len();
    let mut result = vec![0; offset];
    for (source, &label) in word.iter().enumerate() {
        result[images[source]] = images[offset + label] - offset;
    }
    result
}

fn lower_bound(
    word: &[usize],
    step: &Permutation,
    orbit_minima: &[usize],
    position_minima: &mut [usize],
) -> Vec<usize> {
    let images = step.images();
    let offset = word.len();
    position_minima.fill(usize::MAX);
    // Bin the labels of the child image by residual position orbit. A bound
    // may use minima from different residual actions at different positions.
    for (source, &label) in word.iter().enumerate() {
        let position_orbit = orbit_minima[images[source]];
        let label_minimum = orbit_minima[images[offset + label]] - offset;
        position_minima[position_orbit] = position_minima[position_orbit].min(label_minimum);
    }
    orbit_minima[..offset]
        .iter()
        .map(|&orbit| position_minima[orbit])
        .collect()
}

fn search_levels(group: &StabilizerChain) -> Vec<Level> {
    let mut levels = vec![Level {
        base: group.degree(),
        orbit_minima: None,
        seen: HashMap::new(),
    }];
    let mut generators: Vec<_> = group
        .strong_generators()
        .filter_map(|generator| {
            let pivot = generator
                .images()
                .iter()
                .enumerate()
                .position(|(point, &image)| point != image)?;
            Some((pivot, generator))
        })
        .collect();
    generators.sort_unstable_by_key(|&(pivot, _)| pivot);
    let mut generators = generators.into_iter().rev().peekable();
    let mut orbits = PointOrbits {
        roots: (0..group.degree() - 2).collect(),
    };
    // From the deepest subgroup upwards, add each strong generator once.
    // Its edges join points from the same orbit and preserve the point tags.
    for (base, &factor) in group.order_factors().iter().enumerate().rev() {
        if factor == 1 {
            continue;
        }
        while let Some((_, generator)) = generators.next_if(|&(pivot, _)| pivot >= base) {
            for (point, &image) in generator.images()[..orbits.roots.len()].iter().enumerate() {
                orbits.join(point, image);
            }
        }
        levels.push(Level {
            base,
            orbit_minima: Some(
                (0..orbits.roots.len())
                    .map(|point| orbits.root(point))
                    .collect(),
            ),
            seen: HashMap::new(),
        });
    }
    levels.reverse();
    levels
}

struct PointOrbits {
    roots: Vec<usize>,
}

impl PointOrbits {
    fn root(&mut self, mut point: usize) -> usize {
        while self.roots[point] != point {
            self.roots[point] = self.roots[self.roots[point]];
            point = self.roots[point];
        }
        point
    }

    fn join(&mut self, a: usize, b: usize) {
        let a = self.root(a);
        let b = self.root(b);
        self.roots[a.max(b)] = a.min(b);
    }
}

#[cfg(test)]
mod tests;
