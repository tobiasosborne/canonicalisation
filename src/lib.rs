//! Canonicalise tensors and diagrams, keeping the maps needed to use the result.
//!
//! Two expressions may have the same representative and opposite signs.
//! A negative symmetry fixing one expression even forces it to vanish over
//! the rationals. Keep the representative and the symmetry in that case.
//!
//! ```
//! use canonicalisation::{Generator, Sign, canonicalise};
//!
//! // Exchange the two slots of an antisymmetric tensor with equal labels.
//! let swap = Generator { negative: true, positions: vec![1, 0], labels: vec![0] };
//! let result = canonicalise(&[0, 0], 1, &[swap], 2)?;
//! assert_eq!(result.word(), &[0, 0]);
//! assert_eq!(result.sign(), Sign::Zero);
//! assert!(result.transporter().is_empty());
//! assert_eq!(result.opposite_transporter(), Some(vec![0]));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! # Select a representation
//!
//! - For signed words, [`canonicalise`] explores a bounded orbit breadth
//!   first. Use [`coset::certify`] for a compact search certificate and
//!   the full input stabiliser. Compare two results with [`transport`].
//! - For written [`tensor`] products, specify the slot actions, types and
//!   allowed factor exchanges. [`sparse`] offers a graph order when a
//!   lexicographic minimum is unnecessary.
//! - For diagrams, [`network`] describes ports and wires. [`wick`] assembles
//!   diagrams, [`paired`] classifies two-sided pair wirings and [`qed`]
//!   streams labelled scattering diagrams up to internal relabelling.
//! - For linear identities, [`lines`] handles scalar phase relations and
//!   [`linear`] handles rational systems. [`quartic`] reduces curvature
//!   contractions on a fixed topology. [`quartic_counts`] counts dimensions
//!   without enumerating the topologies.
//!
//! # Evidence
//!
//! A path establishes reachability. Proving minimality or that a set of
//! generators gives every symmetry requires coverage as well. The
//! [proof index](https://github.com/tobiasosborne/canonicalisation/blob/main/docs/proofs/README.md)
//! lists the scope of each independent Lean check and its assumptions.

pub mod analysis;
pub mod answer;
pub mod blocks;
pub mod category;
pub mod coset;
pub mod crossed;
pub mod defect;
pub mod fibonacci;
pub mod fusion;
pub mod glued;
pub mod group;
pub mod invar;
pub mod linear;
pub mod lines;
pub mod network;
pub mod order;
pub mod paired;
pub mod pointed;
pub mod power;
pub mod primitive;
pub mod protocol;
pub mod qed;
pub mod qed_counts;
pub mod quartic;
pub mod quartic_counts;
pub mod sparse;
pub mod sparse_tensor_cover;
pub mod tensor;
pub mod transport;
pub mod vector;
pub mod wick;

use std::cmp::Ordering;
use std::collections::{HashSet, VecDeque};
use std::fmt;
use std::rc::Rc;

/// A signed generator of the action on words.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Generator {
    /// Whether applying this generator flips the state's sign.
    pub negative: bool,
    /// Position pullback. Entry `i` is the input position read at output position `i`.
    pub positions: Vec<usize>,
    /// Label pushforward. Entry `a` is the output label for input label `a`.
    pub labels: Vec<usize>,
}

/// The signs with which the chosen representative is reachable from the positive input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Sign {
    /// The representative is reachable with positive sign only.
    Positive,
    /// The representative is reachable with negative sign only.
    Negative,
    /// The representative is reachable with both signs.
    Zero,
}

/// One discovery edge, from an earlier state to a newly discovered state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DiscoveryEdge {
    /// Discovery index of the state to which the generator was applied.
    pub parent: usize,
    /// Index into the generator slice passed to [`canonicalise`].
    pub generator: usize,
}

/// The complete result of a bounded exact search.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Canonicalisation {
    word: Vec<usize>,
    sign: Sign,
    state: usize,
    opposite_state: Option<usize>,
    discovery_edges: Vec<DiscoveryEdge>,
}

impl Canonicalisation {
    /// Returns the lexicographically least word in the orbit, ignoring sign.
    pub fn word(&self) -> &[usize] {
        &self.word
    }

    /// Returns the sign outcome at the least word.
    pub fn sign(&self) -> Sign {
        self.sign
    }

    /// Returns generator indices in application order from the input to the least word.
    ///
    /// The path has positive sign for [`Sign::Zero`]. The discovery tree selects
    /// the first path found in generator input order.
    pub fn transporter(&self) -> Vec<usize> {
        self.path_to(self.state)
    }

    /// For [`Sign::Zero`], returns a negative path to the same least word.
    pub fn opposite_transporter(&self) -> Option<Vec<usize>> {
        self.opposite_state.map(|state| self.path_to(state))
    }

    /// Returns the number of distinct signed states, including the input.
    pub fn signed_orbit_len(&self) -> usize {
        self.discovery_edges.len() + 1
    }

    /// Returns the discovery edges in FIFO breadth-first discovery order.
    ///
    /// State `0` is implicitly the input with positive sign. For each `k > 0`,
    /// entry `k - 1` produces state `k` by applying its generator to its parent.
    /// To check the orbit, replay the edges, check that the resulting states
    /// are distinct, and check closure under every supplied generator.
    pub fn discovery_edges(&self) -> &[DiscoveryEdge] {
        &self.discovery_edges
    }

    fn path_to(&self, mut state: usize) -> Vec<usize> {
        let mut path = Vec::new();
        while state != 0 {
            let edge = self.discovery_edges[state - 1];
            path.push(edge.generator);
            state = edge.parent;
        }
        path.reverse();
        path
    }
}

/// Which permutation of a generator failed validation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PermutationDomain {
    /// The pullback permutation of positions.
    Positions,
    /// The pushforward permutation of labels.
    Labels,
}

impl fmt::Display for PermutationDomain {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Positions => f.write_str("positions"),
            Self::Labels => f.write_str("labels"),
        }
    }
}

/// An invalid action or an orbit that exceeds the supplied state budget.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CanonicalisationError {
    /// The input contains a label outside `0..label_count`.
    InputLabelOutOfBounds {
        /// Position of the invalid input label.
        position: usize,
        /// Invalid label value.
        label: usize,
        /// Size of the label alphabet.
        label_count: usize,
    },
    /// A generator permutation has the wrong length for its domain.
    InvalidPermutationLength {
        /// Index of the generator.
        generator: usize,
        /// Permutation that has the wrong length.
        domain: PermutationDomain,
        /// Required length.
        expected: usize,
        /// Supplied length.
        actual: usize,
    },
    /// A permutation entry is outside its domain.
    PermutationValueOutOfBounds {
        /// Index of the generator.
        generator: usize,
        /// Permutation containing the invalid entry.
        domain: PermutationDomain,
        /// Index of the invalid entry within the permutation.
        index: usize,
        /// Invalid entry value.
        value: usize,
        /// Exclusive upper bound of the permutation entries.
        bound: usize,
    },
    /// A permutation repeats a value and therefore is not bijective.
    DuplicatePermutationValue {
        /// Index of the generator.
        generator: usize,
        /// Permutation containing the duplicate entry.
        domain: PermutationDomain,
        /// Index where the value was encountered again.
        index: usize,
        /// Repeated entry value.
        value: usize,
    },
    /// Completion requires more distinct signed states than the caller permits.
    StateBudgetExceeded {
        /// Maximum number of distinct signed states allowed, including the input.
        state_budget: usize,
    },
}

impl fmt::Display for CanonicalisationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InputLabelOutOfBounds {
                position,
                label,
                label_count,
            } => write!(
                f,
                "input label {label} at position {position} is outside 0..{label_count}"
            ),
            Self::InvalidPermutationLength {
                generator,
                domain,
                expected,
                actual,
            } => write!(
                f,
                "generator {generator} {domain} has length {actual}, expected {expected}"
            ),
            Self::PermutationValueOutOfBounds {
                generator,
                domain,
                index,
                value,
                bound,
            } => write!(
                f,
                "generator {generator} {domain} entry {index} has value {value} outside 0..{bound}"
            ),
            Self::DuplicatePermutationValue {
                generator,
                domain,
                index,
                value,
            } => write!(
                f,
                "generator {generator} {domain} entry {index} repeats value {value}"
            ),
            Self::StateBudgetExceeded { state_budget } => {
                write!(f, "signed orbit exceeds the state budget of {state_budget}")
            }
        }
    }
}

impl std::error::Error for CanonicalisationError {}

/// Finds the lexicographically least word in the signed orbit of `input`.
///
/// `input` uses labels in `0..label_count`. Each generator maps a state `(x, p)`
/// to `(y, p ^ generator.negative)`, with
/// `y[i] = generator.labels[x[generator.positions[i]]]`. The input starts with
/// `p = false` (positive). Generators are applied in slice order to states in
/// FIFO discovery order, and a word reached with both signs counts twice.
///
/// # Errors
///
/// Returns an error if an input label is out of bounds, a generator's positions
/// or labels are not a bijection on their domain, or the complete signed orbit
/// does not fit in `state_budget`. The action is validated before checking the
/// budget. A budget of zero always fails for a valid action.
///
/// # Example
///
/// ```
/// use canonicalisation::{Generator, Sign, canonicalise};
///
/// let swap = Generator {
///     negative: true,
///     positions: vec![1, 0],
///     labels: vec![0, 1],
/// };
/// let result = canonicalise(&[1, 0], 2, &[swap], 2)?;
/// assert_eq!(result.word(), &[0, 1]);
/// assert_eq!(result.sign(), Sign::Negative);
/// assert_eq!(result.transporter(), vec![0]);
/// # Ok::<(), canonicalisation::CanonicalisationError>(())
/// ```
pub fn canonicalise(
    input: &[usize],
    label_count: usize,
    generators: &[Generator],
    state_budget: usize,
) -> Result<Canonicalisation, CanonicalisationError> {
    validate_action(input, label_count, generators)?;
    let limit = CanonicalisationError::StateBudgetExceeded { state_budget };
    if state_budget == 0 {
        return Err(limit);
    }

    // A word fixed by every generator has at most two signed states.
    let mut best = Best::new(input);
    let mut edges = Vec::new();
    if generators.iter().all(|g| g.fixes(input)) {
        if let Some(generator) = generators.iter().position(|g| g.negative) {
            if state_budget == 1 {
                return Err(limit);
            }
            edges.push(DiscoveryEdge {
                parent: 0,
                generator,
            });
            best.states[1] = Some(1);
        }
        return Ok(best.finish(edges));
    }

    let mut next = vec![0; input.len()];
    if let [generator] = generators {
        // Injectivity forces the first repetition to be the *signed* root.
        let mut current = input.to_vec();
        let mut negative = false;
        loop {
            generator.apply_into(&current, &mut next);
            negative ^= generator.negative;
            if !negative && next == input {
                break;
            }
            let index = edges.len() + 1;
            if index == state_budget {
                return Err(limit);
            }
            edges.push(DiscoveryEdge {
                parent: index - 1,
                generator: 0,
            });
            best.observe(&next, negative, index);
            std::mem::swap(&mut current, &mut next);
        }
        return Ok(best.finish(edges));
    }

    // Splitting the seen set by parity admits borrowed slice lookups.
    // Allocate one shared word only when a new state is discovered.
    let root: Rc<[usize]> = Rc::from(input);
    let mut seen = [HashSet::from([Rc::clone(&root)]), HashSet::new()];
    let mut queue = VecDeque::from([(0, root, false)]);
    while let Some((parent, word, phase)) = queue.pop_front() {
        for (i, generator) in generators.iter().enumerate() {
            generator.apply_into(&word, &mut next);
            let negative = phase ^ generator.negative;
            let states = &mut seen[usize::from(negative)];
            if states.contains(next.as_slice()) {
                continue;
            }
            let index = edges.len() + 1;
            if index == state_budget {
                return Err(limit);
            }
            let child: Rc<[usize]> = Rc::from(next.as_slice());
            states.insert(Rc::clone(&child));
            edges.push(DiscoveryEdge {
                parent,
                generator: i,
            });
            best.observe(&next, negative, index);
            queue.push_back((index, child, negative));
        }
    }
    Ok(best.finish(edges))
}

impl Generator {
    fn fixes(&self, input: &[usize]) -> bool {
        self.positions
            .iter()
            .zip(input)
            .all(|(&i, &v)| self.labels[input[i]] == v)
    }

    fn apply_into(&self, input: &[usize], output: &mut [usize]) {
        for (dst, &src) in output.iter_mut().zip(&self.positions) {
            *dst = self.labels[input[src]];
        }
    }
}

/// At least one of the two indices always witnesses the current least word.
struct Best {
    word: Vec<usize>,
    states: [Option<usize>; 2],
}

impl Best {
    fn new(input: &[usize]) -> Self {
        Self {
            word: input.to_vec(),
            states: [Some(0), None],
        }
    }

    fn observe(&mut self, word: &[usize], negative: bool, index: usize) {
        match word.cmp(&self.word) {
            Ordering::Less => {
                self.word.copy_from_slice(word);
                self.states = [None, None];
            }
            Ordering::Equal => {}
            Ordering::Greater => return,
        }
        self.states[usize::from(negative)] = Some(index);
    }

    fn finish(self, discovery_edges: Vec<DiscoveryEdge>) -> Canonicalisation {
        let (sign, state, opposite_state) = match self.states {
            [Some(positive), Some(negative)] => (Sign::Zero, positive, Some(negative)),
            [Some(positive), None] => (Sign::Positive, positive, None),
            [None, Some(negative)] => (Sign::Negative, negative, None),
            [None, None] => unreachable!("at least the input is reachable"),
        };
        Canonicalisation {
            word: self.word,
            sign,
            state,
            opposite_state,
            discovery_edges,
        }
    }
}

fn validate_action(
    input: &[usize],
    label_count: usize,
    generators: &[Generator],
) -> Result<(), CanonicalisationError> {
    for (position, &label) in input.iter().enumerate() {
        if label >= label_count {
            return Err(CanonicalisationError::InputLabelOutOfBounds {
                position,
                label,
                label_count,
            });
        }
    }

    for (index, generator) in generators.iter().enumerate() {
        validate_permutation(
            &generator.positions,
            input.len(),
            index,
            PermutationDomain::Positions,
        )?;
        validate_permutation(
            &generator.labels,
            label_count,
            index,
            PermutationDomain::Labels,
        )?;
    }
    Ok(())
}

fn validate_permutation(
    permutation: &[usize],
    size: usize,
    generator: usize,
    domain: PermutationDomain,
) -> Result<(), CanonicalisationError> {
    if permutation.len() != size {
        return Err(CanonicalisationError::InvalidPermutationLength {
            generator,
            domain,
            expected: size,
            actual: permutation.len(),
        });
    }

    let mut seen = vec![false; size];
    for (index, &value) in permutation.iter().enumerate() {
        let Some(visited) = seen.get_mut(value) else {
            return Err(CanonicalisationError::PermutationValueOutOfBounds {
                generator,
                domain,
                index,
                value,
                bound: size,
            });
        };
        if *visited {
            return Err(CanonicalisationError::DuplicatePermutationValue {
                generator,
                domain,
                index,
                value,
            });
        }
        *visited = true;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
