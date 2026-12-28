//! Classifies bijections between two distinguished sides of unordered pairs.
//!
//! The wiring lists right ports in left port order. Consecutive ports `2i`
//! and `2i + 1` form pair `i` on each side. Each side can permute its
//! pairs and exchange the two ports in any pair. Contracting the pairs gives
//! a bipartite graph of degree two, so each component is an alternating cycle
//! (including a double edge). Its half-length is its number of pairs per side.
//!
//! With antisymmetry inside every left pair, the sign character equals edge
//! parity. Exchanging whole left pairs is even on the left ports, which index
//! the edges, and permutations on the right always carry positive sign.
//! A stabiliser can rotate a cycle by an even number of edges,
//! reflect it, or exchange equal components. The rotations and component
//! exchanges are even. A side-preserving reflection exchanges the edges in
//! pairs, so its parity is the parity of the half-length.
//! Each cycle of half-length `k` has `k` rotations and `k` reflections that
//! preserve the sides. The stabiliser also permutes all cycles of equal size.

use std::cmp::Reverse;
use std::fmt;
use std::iter::FusedIterator;

use crate::order::Order;
use crate::{Generator, Sign};

/// A malformed wiring or partition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PairedError {
    /// There must be an even number of ports.
    OddPortCount { port_count: usize },
    /// A right port is outside the domain of the wiring.
    PortOutOfBounds {
        left_port: usize,
        right_port: usize,
        port_count: usize,
    },
    /// Two left ports map to the same right port.
    DuplicateRightPort { left_port: usize, right_port: usize },
    /// Cycle half-lengths must be positive and nonincreasing.
    InvalidPart { index: usize, part: usize },
    /// Twice the number of pairs on one side exceeds `usize`.
    PortCountOverflow,
}

impl fmt::Display for PairedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::OddPortCount { port_count } => {
                write!(f, "expected an even port count, got {port_count}")
            }
            Self::PortOutOfBounds {
                left_port,
                right_port,
                port_count,
            } => write!(
                f,
                "left port {left_port} maps to right port {right_port} outside 0..{port_count}"
            ),
            Self::DuplicateRightPort {
                left_port,
                right_port,
            } => write!(
                f,
                "left port {left_port} maps to already used right port {right_port}"
            ),
            Self::InvalidPart { index, part } => write!(
                f,
                "part {index} has value {part}, expected positive nonincreasing parts"
            ),
            Self::PortCountOverflow => f.write_str("port count exceeds usize"),
        }
    }
}

impl std::error::Error for PairedError {}

/// The nonincreasing partition of cycle half-lengths that identifies a class.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Signature {
    parts: Vec<usize>,
    port_count: usize,
}

impl Signature {
    /// Constructs a signature from its cycle half-lengths.
    ///
    /// The empty partition represents the wiring on zero pairs per side.
    ///
    /// # Errors
    ///
    /// The parts must be positive and nonincreasing, and twice their sum must
    /// fit in `usize`.
    pub fn new(parts: Vec<usize>) -> Result<Self, PairedError> {
        let mut port_count = 0_usize;
        let mut previous = usize::MAX;
        for (index, &part) in parts.iter().enumerate() {
            if part == 0 || part > previous {
                return Err(PairedError::InvalidPart { index, part });
            }
            let ports = part.checked_mul(2).ok_or(PairedError::PortCountOverflow)?;
            port_count = port_count
                .checked_add(ports)
                .ok_or(PairedError::PortCountOverflow)?;
            previous = part;
        }
        Ok(Self { parts, port_count })
    }

    /// Returns the cycle half-lengths in nonincreasing order.
    pub fn parts(&self) -> &[usize] {
        &self.parts
    }

    /// Returns the number of pairs on each side.
    pub fn pair_count(&self) -> usize {
        self.port_count / 2
    }

    /// Returns whether the class survives antisymmetry in every left pair.
    pub fn survives(&self) -> bool {
        self.parts.iter().all(|part| part % 2 == 0)
    }

    /// Constructs the canonical wiring in time linear in the number of ports.
    ///
    /// Each cycle occupies a consecutive interval of pairs on both sides, in
    /// signature order. Within a cycle, the even port of left pair `j` maps
    /// to the even port of right pair `j`. The odd port maps to the odd port
    /// of the preceding right pair, with wraparound within the cycle.
    pub fn representative(&self) -> Vec<usize> {
        let mut wiring = Vec::with_capacity(self.port_count);
        for &half_length in &self.parts {
            let start = wiring.len();
            let mut previous_odd = start + 2 * half_length - 1;
            for even in (start..start + 2 * half_length).step_by(2) {
                wiring.extend([even, previous_odd]);
                previous_odd = even + 1;
            }
        }
        wiring
    }

    /// Yields `(k, m)` for each distinct half-length `k` of multiplicity
    /// `m`. Its contribution to the stabiliser order is `(2k)^m m!`.
    pub fn stabiliser_factors(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.parts
            .chunk_by(|a, b| a == b)
            .map(|parts| (parts[0], parts.len()))
    }

    /// Returns the unsigned stabiliser order, or `None` if it exceeds `u128`.
    pub fn stabiliser_order(&self) -> Option<u128> {
        self.stabiliser_order_factors()
            .try_fold(1_u128, |order, factor| order.checked_mul(factor as u128))
    }

    /// Returns the exact unsigned stabiliser order.
    pub fn exact_stabiliser_order(&self) -> Order {
        self.stabiliser_order_factors().product()
    }

    /// Returns the number of labelled wirings in this unsigned class, or
    /// `None` if it exceeds `u128`.
    ///
    /// Both sides have order `2^n n!` for `n` pairs. A stabilising
    /// permutation on the right is fixed by the permutation on the left,
    /// so the stabiliser order divides the order on one side.
    pub fn orbit_size(&self) -> Option<u128> {
        let side_order = self
            .side_order_factors()
            .try_fold(1_u128, |order, factor| order.checked_mul(factor as u128))?;
        side_order.checked_mul(side_order / self.stabiliser_order()?)
    }

    /// Returns the exact number of labelled wirings in this unsigned class.
    pub fn exact_orbit_size(&self) -> Order {
        // The entire stabiliser order divides one side's order, so each
        // factor divides the quotient left by all preceding factors.
        let mut orbit: Order = self.side_order_factors().product();
        for factor in self.stabiliser_order_factors() {
            orbit.div_exact_assign(factor);
        }
        for factor in self.side_order_factors() {
            orbit *= factor;
        }
        orbit
    }

    fn stabiliser_order_factors(&self) -> impl Iterator<Item = usize> + '_ {
        self.stabiliser_factors()
            .flat_map(|(half_length, multiplicity)| {
                (1..=multiplicity).flat_map(move |occurrence| [2 * half_length, occurrence])
            })
    }

    fn side_order_factors(&self) -> impl Iterator<Item = usize> {
        (1..=self.pair_count()).map(|pair| 2 * pair)
    }
}

/// A canonical wiring together with its signed transport from the input.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalWiring {
    signature: Signature,
    wiring: Vec<usize>,
    transporter: Generator,
    sign: Sign,
}

impl CanonicalWiring {
    /// Returns the signature of the unsigned class.
    pub fn signature(&self) -> &Signature {
        &self.signature
    }

    /// Returns the canonical representative described by
    /// [`Signature::representative`].
    pub fn wiring(&self) -> &[usize] {
        &self.wiring
    }

    /// Returns a pair-preserving position pullback `p` and label pushforward
    /// `q` with `wiring[i] = q[input[p[i]]]`.
    ///
    /// The witness's `negative` flag records the parity of its left port
    /// swaps. Either parity is possible when the class has sign [`Sign::Zero`].
    pub fn transporter(&self) -> &Generator {
        &self.transporter
    }

    /// Returns the sign with which the representative is reached, or
    /// [`Sign::Zero`] when both signs reach it.
    pub fn sign(&self) -> Sign {
        self.sign
    }

    /// Returns a negative stabiliser of the canonical wiring whenever
    /// [`Self::sign`] is [`Sign::Zero`].
    ///
    /// Applying it after [`Self::transporter`] witnesses transport with the
    /// opposite sign. The reflection acts on the first odd cycle.
    pub fn odd_stabiliser(&self) -> Option<Generator> {
        let mut start = 0;
        for &half_length in self.signature.parts() {
            if half_length % 2 == 0 {
                start += 2 * half_length;
                continue;
            }

            let mut positions: Vec<_> = (0..self.wiring.len()).collect();
            let mut labels = positions.clone();
            // Reflect around left pair 0. Left pair j maps to -j and
            // right pair j maps to -j-1, with both indices modulo k.
            for pair in 0..half_length {
                let port = start + 2 * pair;
                let left = start + 2 * ((half_length - pair) % half_length);
                let right = start + 2 * (half_length - 1 - pair);
                positions[port..port + 2].copy_from_slice(&[left + 1, left]);
                labels[port..port + 2].copy_from_slice(&[right + 1, right]);
            }
            return Some(Generator {
                negative: true,
                positions,
                labels,
            });
        }
        None
    }
}

/// Classifies a wiring and constructs a transport to its representative.
///
/// The cycle walks take linear time. Sorting the cycles by half-length gives
/// an `O(n log n)` time bound and `O(n)` space for `n` pairs on each side.
///
/// # Errors
///
/// The input must be a bijection on an even number of ports.
pub fn canonicalise(input: &[usize]) -> Result<CanonicalWiring, PairedError> {
    let port_count = input.len();
    if port_count % 2 != 0 {
        return Err(PairedError::OddPortCount { port_count });
    }
    let mut inverse = vec![port_count; port_count];
    for (left_port, &right_port) in input.iter().enumerate() {
        let entry = inverse
            .get_mut(right_port)
            .ok_or(PairedError::PortOutOfBounds {
                left_port,
                right_port,
                port_count,
            })?;
        if *entry != port_count {
            return Err(PairedError::DuplicateRightPort {
                left_port,
                right_port,
            });
        }
        *entry = left_port;
    }

    let pair_count = port_count / 2;
    let mut visited = vec![false; pair_count];
    // Store the departing left port of each pair, in cycle order.
    let mut outgoing = Vec::with_capacity(pair_count);
    let mut cycles = Vec::new();
    for pair in 0..pair_count {
        if visited[pair] {
            continue;
        }
        let start = outgoing.len();
        let first = 2 * pair;
        let mut left = first;
        loop {
            visited[left / 2] = true;
            outgoing.push(left);
            // Cross the wiring, cross the right pair, cross back, then
            // advance to the other port of the next left pair.
            left = inverse[input[left] ^ 1] ^ 1;
            if left == first {
                break;
            }
        }
        cycles.push((outgoing.len() - start, start));
    }
    cycles.sort_unstable_by_key(|&(length, start)| (Reverse(length), start));

    let mut positions = Vec::with_capacity(port_count);
    let mut labels = vec![0; port_count];
    let mut negative = false;
    for &(length, start) in &cycles {
        for &left in &outgoing[start..start + length] {
            let even = positions.len();
            let right = input[left];
            positions.extend([left, left ^ 1]);
            labels[right] = even;
            labels[right ^ 1] = even + 1;
            negative ^= left % 2 != 0;
        }
    }
    let signature = Signature {
        parts: cycles.into_iter().map(|(length, _)| length).collect(),
        port_count,
    };
    let sign = if !signature.survives() {
        Sign::Zero
    } else if negative {
        Sign::Negative
    } else {
        Sign::Positive
    };
    Ok(CanonicalWiring {
        wiring: signature.representative(),
        signature,
        transporter: Generator {
            negative,
            positions,
            labels,
        },
        sign,
    })
}

/// Returns one signature per class in descending lexicographic order.
///
/// The iterator stores a single pending partition and walks the partitions
/// directly. It also yields one signature for `pair_count == 0`.
///
/// # Errors
///
/// Twice the number of pairs must fit in `usize`.
pub fn signatures(pair_count: usize) -> Result<Signatures, PairedError> {
    let port_count = pair_count
        .checked_mul(2)
        .ok_or(PairedError::PortCountOverflow)?;
    let parts = if pair_count == 0 {
        Vec::new()
    } else {
        vec![pair_count]
    };
    Ok(Signatures {
        next: Some(Signature { parts, port_count }),
    })
}

/// A lazy iterator over signatures for a fixed number of pairs per side.
#[derive(Clone, Debug)]
pub struct Signatures {
    next: Option<Signature>,
}

impl Iterator for Signatures {
    type Item = Signature;

    fn next(&mut self) -> Option<Self::Item> {
        let signature = self.next.take()?;
        if let Some(pivot) = signature.parts.iter().rposition(|&part| part > 1) {
            // Reduce the last part greater than one, then place the
            // surplus in the largest possible parts after it.
            let part = signature.parts[pivot] - 1;
            let surplus = signature.parts.len() - pivot;
            let mut parts = signature.parts[..pivot].to_vec();
            parts.resize(pivot + 1 + surplus / part, part);
            if surplus % part != 0 {
                parts.push(surplus % part);
            }
            self.next = Some(Signature {
                parts,
                port_count: signature.port_count,
            });
        }
        Some(signature)
    }
}

impl FusedIterator for Signatures {}

#[cfg(test)]
mod tests;
