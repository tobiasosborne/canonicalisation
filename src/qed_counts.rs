//! Exact numbers of QED diagrams at high loop order.
//!
//! The theory has one species of electron and the vertex with one incoming
//! electron, one outgoing electron and one photon. [`counts`] gives the number
//! of connected diagrams with fixed external legs, and of those that are
//! proper, for every loop order up to a maximum. It does not construct any
//! diagram.
//!
//! ```
//! use canonicalisation::qed_counts::{Boundary, LoopRule, counts};
//!
//! // Contributions to the anomalous magnetic moment, up to five loops.
//! let vertex = Boundary { fermion_lines: 1, photons: 1 };
//! let table = counts(vertex, LoopRule::Furry, 5)?;
//! let proper: Vec<String> = table.proper().iter().map(|n| n.total().to_string()).collect();
//! assert_eq!(proper, ["1", "1", "7", "72", "891", "12672"]);
//! # Ok::<(), canonicalisation::qed_counts::CountError>(())
//! ```
//!
//! # What is counted
//!
//! A diagram with [`Boundary`] `f, p` has `f` incoming electrons, `f` outgoing
//! electrons and `p` photons. All of these legs are distinguishable, so
//! electron lines can join them in `f!` ways. Vertices have no names. Fermion
//! edges are directed. A reversed loop represents the same diagram only
//! if a vertex relabelling transports every directed edge and preserves the
//! photon matching and external labels. Diagrams with a loop of one vertex,
//! parallel edges and self-energy insertions are included.
//!
//! A connected diagram with an external leg has no symmetry that fixes its
//! legs. Every diagram has weight one, and the counts are natural numbers.
//!
//! A diagram is proper, or one-particle irreducible, if it is connected and
//! stays connected when any single edge between two vertices is cut. This
//! applies to fermions and photons. External legs are never cut. A single
//! vertex is proper. Free propagators have no vertex and are not counted.
//!
//! [`LoopRule::Furry`] leaves out every diagram that contains a closed fermion
//! loop with an odd number of vertices, including a loop of one vertex.
//! External photons are attached to vertices of the loop and contribute to
//! this number.
//!
//! # Method
//!
//! Give each closed fermion loop one of `N` flavours. The contractions of
//! labelled vertices then have a product formula, or a recurrence of two terms
//! with [`LoopRule::Furry`]. Splitting off the component of one external leg
//! leaves the connected diagrams. Splitting off the largest proper piece at
//! that leg gives a triangular linear system for the proper ones. All of this
//! is arithmetic on power series with one term per loop order.
//!
//! [`counts`] uses `N = 1` and `N = -1`, which separates even and odd numbers
//! of closed loops. [`counts_by_closed_loops`] interpolates from `N = 0, 1, ...`
//! and gives each number of closed loops separately. The calculation is
//! repeated modulo enough primes to exceed a proved bound on the counts, plus
//! one further prime that must confirm the result.
//!
//! The proof is in `docs/proofs/qed-counts.md`.

mod field;
mod legs;

use std::fmt;
use std::num::NonZeroUsize;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The same exact natural number used for group orders and orbit sizes.
pub use crate::order::Order as Natural;

use field::{Field, PRIME_BITS, Reconstruction, Ring, primes};

/// The largest number of loops accepted by [`counts`] and
/// [`counts_by_closed_loops`].
pub const MAX_LOOPS: usize = 5_000;

/// The largest accepted value of `fermion_lines + photons`.
pub const MAX_LEGS: usize = 24;

/// The external legs of a diagram.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Boundary {
    /// The number of incoming electrons, which is also the number of outgoing
    /// electrons.
    pub fermion_lines: usize,
    /// The number of external photons.
    pub photons: usize,
}

impl Boundary {
    /// Returns the number of vertices of a connected diagram with this many
    /// loops, or `None` if there is no such diagram with a vertex.
    ///
    /// The number is `2 * (loops + fermion_lines - 1) + photons`.
    pub fn vertices(&self, loops: usize) -> Option<usize> {
        let pairs = (loops.checked_add(self.fermion_lines)?).checked_sub(1)?;
        let vertices = pairs.checked_mul(2)?.checked_add(self.photons)?;
        (vertices > 0).then_some(vertices)
    }
}

/// The closed fermion loops that a diagram may contain.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LoopRule {
    /// Closed loops with any number of vertices.
    All,
    /// Closed loops with an even number of vertices.
    ///
    /// By Furry's theorem the other diagrams cancel.
    Furry,
}

/// The reason why a table cannot be computed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CountError {
    /// A vacuum diagram can have symmetries, so its weight is not a count.
    NoExternalLegs,
    /// The boundary exceeds [`MAX_LEGS`].
    TooManyLegs,
    /// The loop order exceeds [`MAX_LOOPS`].
    TooManyLoops,
}

impl fmt::Display for CountError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoExternalLegs => write!(f, "a diagram needs an external leg"),
            Self::TooManyLegs => write!(f, "more than {MAX_LEGS} fermion lines and photons"),
            Self::TooManyLoops => write!(f, "more than {MAX_LOOPS} loops"),
        }
    }
}

impl std::error::Error for CountError {}

/// Numbers of diagrams with an even and an odd number of closed fermion loops.
///
/// Each closed loop contributes a factor `-1` to an amplitude.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Parity {
    /// Diagrams with an even number of closed fermion loops, including none.
    pub even: Natural,
    /// Diagrams with an odd number of closed fermion loops.
    pub odd: Natural,
}

impl Parity {
    /// Returns the number of all diagrams.
    pub fn total(&self) -> Natural {
        let mut total = self.even.clone();
        total += &self.odd;
        total
    }
}

/// Counts for every loop order up to a maximum.
///
/// `T` is [`Parity`], or a list indexed by the number of closed fermion loops.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Counts<T> {
    connected: Vec<T>,
    proper: Vec<T>,
    prime_count: usize,
}

impl<T> Counts<T> {
    /// Returns the counts of connected diagrams, indexed by the loop order.
    pub fn connected(&self) -> &[T] {
        &self.connected
    }

    /// Returns the counts of proper diagrams, indexed by the loop order.
    pub fn proper(&self) -> &[T] {
        &self.proper
    }

    /// Returns the number of primes used, including the one for confirmation.
    pub fn prime_count(&self) -> usize {
        self.prime_count
    }

    fn map<U>(self, convert: impl Fn(T) -> U) -> Counts<U> {
        Counts {
            connected: self.connected.into_iter().map(&convert).collect(),
            proper: self.proper.into_iter().map(&convert).collect(),
            prime_count: self.prime_count,
        }
    }
}

/// Counts diagrams with zero through `max_loops` loops on one thread.
///
/// # Errors
///
/// Rejects an empty boundary and arguments beyond [`MAX_LEGS`] and [`MAX_LOOPS`].
pub fn counts(
    boundary: Boundary,
    rule: LoopRule,
    max_loops: usize,
) -> Result<Counts<Parity>, CountError> {
    counts_with_threads(boundary, rule, max_loops, NonZeroUsize::MIN)
}

/// Counts diagrams with zero through `max_loops` loops.
///
/// Each thread works on one prime at a time. The result does not depend on the
/// number of threads.
///
/// # Errors
///
/// Rejects an empty boundary and arguments beyond [`MAX_LEGS`] and [`MAX_LOOPS`].
pub fn counts_with_threads(
    boundary: Boundary,
    rule: LoopRule,
    max_loops: usize,
    threads: NonZeroUsize,
) -> Result<Counts<Parity>, CountError> {
    let table = tabulate(boundary, rule, max_loops, threads, &Split::Parity)?;
    Ok(table.map(|parts| {
        let [even, odd] = parts.try_into().expect("two classes");
        Parity { even, odd }
    }))
}

/// Counts diagrams by their number of closed fermion loops on one thread.
///
/// Entry `c` of the list for a loop order counts the diagrams with exactly `c`
/// closed fermion loops. The list for order `l` has `l + 1` entries, since the
/// closed loops of a diagram are disjoint cycles.
///
/// # Errors
///
/// Rejects an empty boundary and arguments beyond [`MAX_LEGS`] and [`MAX_LOOPS`].
pub fn counts_by_closed_loops(
    boundary: Boundary,
    rule: LoopRule,
    max_loops: usize,
) -> Result<Counts<Vec<Natural>>, CountError> {
    counts_by_closed_loops_with_threads(boundary, rule, max_loops, NonZeroUsize::MIN)
}

/// Counts diagrams by their number of closed fermion loops.
///
/// See [`counts_by_closed_loops`]. Each thread works on one prime at a time.
///
/// # Errors
///
/// Rejects an empty boundary and arguments beyond [`MAX_LEGS`] and [`MAX_LOOPS`].
pub fn counts_by_closed_loops_with_threads(
    boundary: Boundary,
    rule: LoopRule,
    max_loops: usize,
    threads: NonZeroUsize,
) -> Result<Counts<Vec<Natural>>, CountError> {
    tabulate(boundary, rule, max_loops, threads, &Split::Number)
}

/// Bounds every count for at most `max_loops` loops.
///
/// Forget that the diagram is connected and count all contractions of `n`
/// labelled vertices, divided by `n!`. This is `(n + f)! / (2^k * k!)` with
/// `n = p + 2 * k`, which increases with `k`.
fn upper_bound(boundary: Boundary, max_loops: usize) -> Natural {
    let pairs = (max_loops + boundary.fermion_lines).saturating_sub(1);
    let matchings = (1..=pairs).map(|i| 2 * i - 1);
    let legs = 1..=boundary.photons + boundary.fermion_lines;
    matchings.chain(legs.map(|i| 2 * pairs + i)).product()
}

/// Returns the least number of primes above `2^PRIME_BITS` whose product must
/// exceed the bound.
fn primes_exceeding(bound: &Natural) -> usize {
    let mut remaining = bound.clone();
    let mut count = 0;
    while !remaining.is_zero() {
        remaining.div_rem_small(1 << PRIME_BITS);
        count += 1;
    }
    count
}

/// The classes of diagrams that are separated by evaluating at several
/// numbers of flavours.
enum Split {
    Parity,
    Number,
}

impl Split {
    fn flavours(&self, field: Field, max_loops: usize) -> Vec<u64> {
        match self {
            Self::Parity => vec![field.one(), field.neg(field.one())],
            Self::Number => (0..=max_loops as u64).map(|n| field.encode(n)).collect(),
        }
    }

    /// Recovers the classes from the values at every number of flavours.
    fn separate(&self, field: Field, loops: usize, values: &[u64]) -> Vec<u64> {
        match self {
            Self::Parity => {
                let half = field.inverse(field.encode(2));
                [
                    field.add(values[0], values[1]),
                    field.sub(values[0], values[1]),
                ]
                .map(|sum| field.mul(half, sum))
                .to_vec()
            }
            Self::Number => interpolate(field, &values[..=loops]),
        }
    }
}

/// Returns the coefficients of the polynomial of degree below `values.len()`
/// that takes these values at 0, 1, 2 and so on.
fn interpolate(field: Field, values: &[u64]) -> Vec<u64> {
    // Divided differences for nodes 0..n.
    let mut newton = values.to_vec();
    for step in 1..newton.len() {
        let inverse = field.inverse(field.encode(step as u64));
        for index in (step..newton.len()).rev() {
            let difference = field.sub(newton[index], newton[index - 1]);
            newton[index] = field.mul(difference, inverse);
        }
    }
    // Horner's rule in the factors x - node.
    let mut coefficients: Vec<u64> = Vec::with_capacity(newton.len());
    for (node, &digit) in newton.iter().enumerate().rev() {
        let node = field.encode(node as u64);
        coefficients.insert(0, 0);
        for index in 1..coefficients.len() {
            let term = field.mul(node, coefficients[index]);
            coefficients[index - 1] = field.sub(coefficients[index - 1], term);
        }
        coefficients[0] = field.add(coefficients[0], digit);
    }
    coefficients
}

/// Residues of both tables for one prime, by loop order and class.
///
/// They are ordinary integers below the prime.
struct Residues {
    connected: Vec<Vec<u64>>,
    proper: Vec<Vec<u64>>,
}

fn residues(
    prime: u64,
    boundary: Boundary,
    rule: LoopRule,
    max_loops: usize,
    split: &Split,
) -> Residues {
    let field = Field::new(prime);
    let flavours = split.flavours(field, max_loops);
    // Order `loops` has `photons + 2 * (loops + fermion_lines - 1)` vertices.
    let len = max_loops + boundary.fermion_lines;
    let runs: Vec<legs::Weights> = if len == 0 {
        Vec::new()
    } else {
        flavours
            .iter()
            .map(|&n| legs::weights(Ring { field, len }, boundary, rule, n))
            .collect()
    };
    let table = |series: fn(&legs::Weights) -> &[u64]| {
        (0..=max_loops)
            .map(|loops| {
                let values: Vec<u64> = match (loops + boundary.fermion_lines).checked_sub(1) {
                    Some(pairs) => runs.iter().map(|run| series(run)[pairs]).collect(),
                    None => vec![0; flavours.len()],
                };
                let classes = split.separate(field, loops, &values);
                classes.iter().map(|&x| field.decode(x)).collect()
            })
            .collect()
    };
    Residues {
        connected: table(|run| &run.connected),
        proper: table(|run| &run.proper),
    }
}

fn tabulate(
    boundary: Boundary,
    rule: LoopRule,
    max_loops: usize,
    threads: NonZeroUsize,
    split: &Split,
) -> Result<Counts<Vec<Natural>>, CountError> {
    let legs = boundary.fermion_lines.saturating_add(boundary.photons);
    if legs == 0 {
        return Err(CountError::NoExternalLegs);
    }
    if legs > MAX_LEGS {
        return Err(CountError::TooManyLegs);
    }
    if max_loops > MAX_LOOPS {
        return Err(CountError::TooManyLoops);
    }

    let primes = primes(primes_exceeding(&upper_bound(boundary, max_loops)) + 1);
    let next = AtomicUsize::new(0);
    let finished = Mutex::new(Vec::with_capacity(primes.len()));
    std::thread::scope(|scope| {
        for _ in 0..threads.get().min(primes.len()) {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&prime) = primes.get(index) else {
                        break;
                    };
                    let row = residues(prime, boundary, rule, max_loops, split);
                    finished
                        .lock()
                        .expect("no worker panicked")
                        .push((index, row));
                }
            });
        }
    });
    let mut finished = finished.into_inner().expect("no worker panicked");
    finished.sort_unstable_by_key(|&(index, _)| index);

    let reconstruction = Reconstruction::new(&primes);
    let table = |part: fn(&Residues) -> &[Vec<u64>]| -> Vec<Vec<Natural>> {
        (0..=max_loops)
            .map(|loops| {
                (0..part(&finished[0].1)[loops].len())
                    .map(|class| {
                        let row: Vec<u64> = finished
                            .iter()
                            .map(|(_, residues)| part(residues)[loops][class])
                            .collect();
                        reconstruction.confirmed(&row)
                    })
                    .collect()
            })
            .collect()
    };
    Ok(Counts {
        connected: table(|residues| &residues.connected),
        proper: table(|residues| &residues.proper),
        prime_count: primes.len(),
    })
}
