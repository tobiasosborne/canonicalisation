//! Exact canonicalisation of words under signed permutations of positions and labels.
//!
//! The search visits the signed orbit of the input in breadth-first order. The
//! caller supplies a bound on the number of distinct signed states, including
//! the input. A successful result includes discovery edges that replay the orbit.

use std::cmp::Ordering;
use std::collections::{HashMap, VecDeque, hash_map::Entry};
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

/// The signs with which the least word is reachable from the positive input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Sign {
    /// The least word is reachable with positive sign only.
    Positive,
    /// The least word is reachable with negative sign only.
    Negative,
    /// The least word is reachable with both signs.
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
    let budget_error = CanonicalisationError::StateBudgetExceeded { state_budget };
    if state_budget == 0 {
        return Err(budget_error);
    }

    let root = SignedState {
        word: Rc::from(input),
        negative: false,
    };
    let mut least_word = Rc::clone(&root.word);
    let mut least_states = [Some(0), None];
    let mut seen = HashMap::from([(root.clone(), ())]);
    let mut queue = VecDeque::from([(0, root)]);
    let mut discovery_edges = Vec::new();

    while let Some((parent, state)) = queue.pop_front() {
        for (generator_index, generator) in generators.iter().enumerate() {
            let next = state.apply(generator);
            let Entry::Vacant(entry) = seen.entry(next.clone()) else {
                continue;
            };
            let index = discovery_edges.len() + 1;
            if index == state_budget {
                return Err(budget_error);
            }
            entry.insert(());
            discovery_edges.push(DiscoveryEdge {
                parent,
                generator: generator_index,
            });

            let parity = usize::from(next.negative);
            match next.word.cmp(&least_word) {
                Ordering::Less => {
                    least_word = Rc::clone(&next.word);
                    least_states = [None, None];
                    least_states[parity] = Some(index);
                }
                Ordering::Equal => least_states[parity] = Some(index),
                Ordering::Greater => {}
            }
            queue.push_back((index, next));
        }
    }

    let (sign, state, opposite_state) = match least_states {
        [Some(positive), Some(negative)] => (Sign::Zero, positive, Some(negative)),
        [Some(positive), None] => (Sign::Positive, positive, None),
        [None, Some(negative)] => (Sign::Negative, negative, None),
        [None, None] => unreachable!("at least the input is reachable"),
    };
    Ok(Canonicalisation {
        word: least_word.to_vec(),
        sign,
        state,
        opposite_state,
        discovery_edges,
    })
}

#[derive(Clone, Eq, Hash, PartialEq)]
struct SignedState {
    word: Rc<[usize]>,
    negative: bool,
}

impl SignedState {
    fn apply(&self, generator: &Generator) -> Self {
        Self {
            word: generator
                .positions
                .iter()
                .map(|&position| generator.labels[self.word[position]])
                .collect(),
            negative: self.negative ^ generator.negative,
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
