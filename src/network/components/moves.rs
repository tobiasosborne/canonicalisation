//! Moves listed by the points that they move.

use super::kinds::Kind;
use super::{Assembly, ComponentError};
use crate::group::Permutation;
use crate::network::moves::{Move, Shape};

/// A signed relabelling that lists only the moved points.
///
/// Every list contains pairs of a point and its image, by increasing point.
/// Factors and legs are those of the [`Assembly`], and ports are numbered
/// consecutively by factor. The meaning agrees with [`Move`].
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SparseMove {
    pub(super) occurrences: Vec<(usize, usize)>,
    pub(super) ports: Vec<(usize, usize)>,
    pub(super) legs: Vec<(usize, usize)>,
    pub(super) negative: bool,
}

impl SparseMove {
    /// Returns the moved factors with their images.
    pub fn occurrences(&self) -> &[(usize, usize)] {
        &self.occurrences
    }

    /// Returns the moved ports with their images.
    pub fn ports(&self) -> &[(usize, usize)] {
        &self.ports
    }

    /// Returns the names of the moved legs with their images.
    pub fn legs(&self) -> &[(usize, usize)] {
        &self.legs
    }

    /// Returns whether the move reverses the sign.
    pub fn negative(&self) -> bool {
        self.negative
    }

    /// Returns whether every leg is fixed.
    pub fn fixes_boundary(&self) -> bool {
        self.legs.is_empty()
    }

    /// Writes out all images. The leg names must be `0..shape.legs`, as they
    /// are in an assembly made from a network without later edits.
    ///
    /// # Errors
    /// Returns an error if a point lies outside the shape.
    pub fn to_move(&self, shape: Shape) -> Result<Move, ComponentError> {
        let dense = |pairs: &[(usize, usize)], len: usize| {
            let mut images: Vec<_> = (0..len).collect();
            for &(point, image) in pairs {
                *images.get_mut(point).ok_or(ComponentError::TooLarge)? = image;
            }
            Permutation::new(images).map_err(|_| ComponentError::TooLarge)
        };
        Ok(Move {
            occurrences: dense(&self.occurrences, shape.occurrences)?,
            ports: dense(&self.ports, shape.ports)?,
            legs: dense(&self.legs, shape.legs)?,
            negative: self.negative,
        })
    }
}

/// The image of a point under a list of moved points.
fn image(pairs: &[(usize, usize)], point: usize) -> usize {
    match pairs.binary_search_by_key(&point, |pair| pair.0) {
        Ok(index) => pairs[index].1,
        Err(_) => point,
    }
}

/// Whether a sorted list describes a permutation.
fn is_permutation(pairs: &[(usize, usize)]) -> bool {
    let mut images: Vec<_> = pairs.iter().map(|pair| pair.1).collect();
    images.sort_unstable();
    pairs.windows(2).all(|pair| pair[0].0 < pair[1].0)
        && images.iter().eq(pairs.iter().map(|(point, _)| point))
        && pairs.iter().all(|(point, image)| point != image)
}

impl Assembly {
    /// Checks directly that a move is permitted and preserves the network and
    /// its marks. This uses no result of a search.
    ///
    /// The work is proportional to the number of moved points and the slots of
    /// moved factors. A move that fixes every point is accepted with negative
    /// sign if a slot group contains the bare sign.
    pub fn is_symmetry(&self, element: &SparseMove) -> bool {
        let lists = [&element.occurrences, &element.ports, &element.legs];
        if !lists.into_iter().all(|list| is_permutation(list))
            || element
                .occurrences
                .last()
                .is_some_and(|p| p.0 >= self.factor_count())
            || element
                .ports
                .last()
                .is_some_and(|p| p.0 >= self.port_count())
            || element
                .legs
                .iter()
                .any(|&(leg, _)| self.leg_port(leg).is_none())
        {
            return false;
        }
        let mut negative = false;
        let mut bare = false;

        // Factors keep their kind and marks, and their slots move together.
        let owner = |port: usize| self.owners[port] as usize;
        let mut factors: Vec<_> = element.ports.iter().map(|pair| owner(pair.0)).collect();
        factors.extend(element.occurrences.iter().map(|pair| pair.0));
        factors.sort_unstable();
        factors.dedup();
        for &factor in &factors {
            let target = image(&element.occurrences, factor);
            let kind: &Kind = &self.kinds[self.factor_kinds[factor] as usize].kind;
            if self.factor_kinds[factor] != self.factor_kinds[target]
                || self.factor_mark(factor) != self.factor_mark(target)
                || (kind.is_distinct() && factor != target)
            {
                return false;
            }
            let start = self.starts[factor] as usize;
            let first = self.starts[target] as usize;
            let mut slots = Vec::with_capacity(kind.slots.arity());
            for slot in 0..kind.slots.arity() {
                let port = image(&element.ports, start + slot);
                if owner(port) != target {
                    return false;
                }
                slots.push((port - first) as u32);
            }
            let Some(sign) = kind.slots.sign_of(&slots) else {
                return false;
            };
            negative ^= sign;
        }
        // Each transposition of two odd factors gives a sign.
        let mut open: Vec<_> = element
            .occurrences
            .iter()
            .map(|pair| (pair.0, true))
            .collect();
        for index in 0..open.len() {
            let start = open[index].0;
            let odd = self.kinds[self.factor_kinds[start] as usize].kind.is_odd();
            let mut place = index;
            while std::mem::take(&mut open[place].1) {
                let next = element.occurrences[place].1;
                negative ^= odd && next != start;
                place = open
                    .binary_search_by_key(&next, |entry| entry.0)
                    .expect("a permutation");
            }
        }
        for entry in &self.kinds {
            bare |= entry.count > 0 && entry.kind.slots.bare();
        }

        // Wires, legs and marks move along with the ports.
        let wires = element.ports.iter().all(|&(port, target)| {
            let end = |port: usize| self.end_mark(port as u32);
            let mate = |port: usize| {
                let mate = self.mate(self.port_at(port as u32)).expect("a valid port");
                mate.map(|mate| self.starts[mate.factor] as usize + mate.slot)
            };
            end(port) == end(target)
                && mate(target) == mate(port).map(|mate| image(&element.ports, mate))
        });
        let legs = |(leg, port): (usize, u32)| {
            let target = image(&element.ports, port as usize);
            self.leg_at(target as u32) == Some(image(&element.legs, leg))
        };
        // A leg can only move with its port.
        let moved = element
            .ports
            .iter()
            .filter_map(|&(port, _)| Some((self.leg_at(port as u32)?, port as u32)));
        let named = element.legs.iter().map(|&(leg, _)| {
            let port = self.leg_port(leg).expect("a valid leg");
            (leg, self.starts[port.factor] + port.slot as u32)
        });
        let pinned = self.boundary() == crate::network::open::Boundary::Pinned;
        wires
            && moved.chain(named).all(legs)
            && !(pinned && !element.legs.is_empty())
            && (bare || negative == element.negative)
    }
}
