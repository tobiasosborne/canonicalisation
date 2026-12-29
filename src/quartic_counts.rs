//! Exact numbers of quartic vacuum diagrams and stable tensor invariants.
//!
//! Take `n` interchangeable vertices with four slots each and pair up all `4n`
//! slots. Two pairings are equivalent when permuting vertices, and slots
//! within each vertex, takes one to the other. Loops, parallel edges and
//! disconnected diagrams are included. [`Vertex::SCALAR`] counts the classes.
//!
//! More generally the slots of a vertex can carry a representation of their
//! permutations. The count is then the dimension of the space spanned by all
//! contractions, before any identity that depends on the dimension of
//! spacetime. [`Vertex::RIEMANN`] counts the invariants of degree `n` in an
//! algebraic curvature tensor. Its contractions use a metric.
//! [`Vertex::WEYL`] forbids traces inside a factor.
//!
//! ```
//! use canonicalisation::quartic_counts::{Vertex, counts};
//!
//! let curvature = counts(&Vertex::RIEMANN, 7).unwrap();
//! let all: Vec<String> = curvature.all().iter().map(|n| n.to_string()).collect();
//! assert_eq!(all, ["1", "1", "3", "8", "26", "90", "409", "2246"]);
//! ```
//!
//! # Method
//!
//! The average over the symmetry group is a product of formal Gaussian
//! integrals with one variable for each slot cycle length. A variable of index
//! `r` meets only those of index `2r` and `3r`, so few are open at once when
//! they are integrated in ascending order. For curvature the cost is
//! polynomial in the degree. For scalar vertices the number of open variables
//! grows with the logarithm of the degree. The engine repeats the calculation
//! modulo enough primes to exceed a proved bound on the answer, plus one
//! further prime that must confirm it. No floating point is involved.
//!
//! The guide in `docs/quartic-counts.md` gives tables, timings and limits. The
//! proofs are in `docs/proofs/quartic-counts.md`.
//!
//! [`count_by_classes`] sums over conjugacy classes directly. It is
//! exponentially slower and serves as an independent check.

mod classes;
mod elimination;
mod modular;
#[cfg(test)]
mod tests;
mod vertex;

use std::fmt;
use std::num::NonZeroUsize;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

/// The same exact natural number used for group orders and orbit sizes.
pub use crate::order::Order as Natural;
pub use classes::count_by_classes;
pub use vertex::Vertex;

use modular::{Field, PRIME_BITS, Reconstruction, primes};

/// The largest degree accepted by [`counts`].
///
/// Memory and time become prohibitive for scalar vertices well before this.
pub const MAX_DEGREE: usize = 10_000;

/// The requested degree exceeds [`MAX_DEGREE`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DegreeTooLarge {
    /// The requested degree.
    pub degree: usize,
}

impl fmt::Display for DegreeTooLarge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "degree {} exceeds {MAX_DEGREE}", self.degree)
    }
}

impl std::error::Error for DegreeTooLarge {}

/// Exact counts for every number of vertices up to a maximum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Counts {
    all: Vec<Natural>,
    connected: Vec<Natural>,
    prime_count: usize,
}

impl Counts {
    /// Returns the counts of all diagrams, indexed by the number of vertices.
    ///
    /// Entry zero is one, for the empty diagram.
    pub fn all(&self) -> &[Natural] {
        &self.all
    }

    /// Returns the counts of nonempty connected diagrams, with the same index.
    ///
    /// Entry zero is zero.
    pub fn connected(&self) -> &[Natural] {
        &self.connected
    }

    /// Returns the number of primes used, including the one for confirmation.
    pub fn prime_count(&self) -> usize {
        self.prime_count
    }
}

/// Counts diagrams with zero through `max_degree` vertices on one thread.
///
/// # Errors
///
/// Rejects a degree greater than [`MAX_DEGREE`].
pub fn counts(vertex: &Vertex, max_degree: usize) -> Result<Counts, DegreeTooLarge> {
    counts_with_threads(vertex, max_degree, NonZeroUsize::MIN)
}

/// Counts diagrams with zero through `max_degree` vertices.
///
/// Each thread works on one prime at a time and holds its own tables. The
/// result does not depend on the number of threads.
///
/// # Errors
///
/// Rejects a degree greater than [`MAX_DEGREE`].
pub fn counts_with_threads(
    vertex: &Vertex,
    max_degree: usize,
    threads: NonZeroUsize,
) -> Result<Counts, DegreeTooLarge> {
    if max_degree > MAX_DEGREE {
        return Err(DegreeTooLarge { degree: max_degree });
    }
    let monomials = vertex.monomials();
    let bound = upper_bound(vertex, max_degree);
    let primes = primes(primes_exceeding(&bound) + 1);

    let next = AtomicUsize::new(0);
    let residues = Mutex::new(vec![Vec::new(); primes.len()]);
    std::thread::scope(|scope| {
        for _ in 0..threads.get().min(primes.len()) {
            scope.spawn(|| {
                while let Some(&prime) = primes.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let field = Field::new(prime);
                    let row = elimination::generating_function(&field, &monomials, max_degree);
                    let index = primes.iter().position(|&p| p == prime).expect("own prime");
                    residues.lock().expect("no worker panicked")[index] = row;
                }
            });
        }
    });
    let residues = residues.into_inner().expect("no worker panicked");

    let reconstruction = Reconstruction::new(&primes);
    let all: Vec<Natural> = (0..=max_degree)
        .map(|n| {
            let row: Vec<u64> = residues.iter().map(|row| row[n]).collect();
            let digits = reconstruction.digits(&row);
            // The value is below the product of the other primes, so its
            // leading mixed radix digit vanishes.
            assert_eq!(digits.last(), Some(&0), "the confirming prime disagrees");
            reconstruction.value(&digits)
        })
        .collect();
    let connected = connected_counts(&all);
    Ok(Counts {
        all,
        connected,
        prime_count: primes.len(),
    })
}

/// Bounds the count for every degree up to `max_degree`.
///
/// Explore a diagram from any vertex. Always take the earliest vertex that has
/// a free slot and join that slot either to a new vertex or to a vertex already
/// seen. If `open` slots remain on `seen` vertices, there are at most
/// `min(open - 1, seen)` choices of the latter kind. When no slot is free,
/// start again at a new vertex. The recorded choices determine the diagram up
/// to equivalence. The dimension of the local representation, raised to the
/// number of vertices, bounds the contribution of each class.
fn upper_bound(vertex: &Vertex, max_degree: usize) -> Natural {
    // `codes[open]` bounds the completions for the current number still unseen.
    let mut codes = vec![Natural::zero(); 2 * max_degree + 5];
    for seen in (0..=max_degree).rev() {
        let mut current = vec![Natural::zero(); codes.len()];
        for open in (0..=2 * seen + 2).step_by(2) {
            let mut value = if open == 0 {
                if seen == max_degree {
                    Natural::one()
                } else {
                    codes[4].clone()
                }
            } else {
                let mut closed = current[open - 2].clone();
                closed.mul_add_small((open - 1).min(seen) as u64, 0);
                closed
            };
            if open > 0 && seen < max_degree {
                value += &codes[open + 2];
            }
            current[open] = value;
        }
        codes = current;
    }
    let mut bound = codes.swap_remove(0);
    for _ in 0..max_degree {
        bound.mul_add_small(vertex.local_dimension().max(1), 0);
    }
    bound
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

/// Inverts the relation between multisets of connected diagrams and all diagrams.
///
/// If `b_k` is the sum of `d c_d` over the divisors `d` of `k`, then
/// `n a_n = b_1 a_{n-1} + ... + b_n a_0`.
fn connected_counts(all: &[Natural]) -> Vec<Natural> {
    let mut divisor_sums = vec![Natural::zero()];
    let mut connected = vec![Natural::zero()];
    for n in 1..all.len() {
        let mut earlier = Natural::zero();
        for k in 1..n {
            earlier += &(&divisor_sums[k] * &all[n - k]);
        }
        let mut sum = all[n].clone();
        sum.mul_add_small(n as u64, 0);
        let sum = sum.checked_sub(&earlier).expect("counts are nonnegative");

        let mut smaller = Natural::zero();
        for d in (1..=n / 2).filter(|d| n % d == 0) {
            let mut term = connected[d].clone();
            term.mul_add_small(d as u64, 0);
            smaller += &term;
        }
        let mut count = sum.checked_sub(&smaller).expect("counts are nonnegative");
        assert_eq!(count.div_rem_small(n as u64), 0, "inexact connected count");
        divisor_sums.push(sum);
        connected.push(count);
    }
    connected
}
