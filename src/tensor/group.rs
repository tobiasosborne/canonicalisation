//! Slot groups with all their elements listed.

use std::collections::HashMap;

use super::{MAX_LISTED, TensorKind};

/// A set of elements of one slot group, as bits.
pub(super) type Elements = u128;

/// The distinct slot permutations of a tensor, starting with the identity.
#[derive(Clone, Debug)]
pub(super) struct SlotGroup {
    rank: usize,
    /// The old slot at each new slot, for one element after the other.
    sources: Vec<u32>,
    /// The new slot of each old slot.
    targets: Vec<u32>,
    /// One sign for each permutation. The others differ by `odd_identity`.
    negative: Elements,
    /// Whether some product of moves changes just the sign.
    pub(super) odd_identity: bool,
    pub(super) order: usize,
}

impl SlotGroup {
    /// Lists the group unless it has more than [`MAX_LISTED`] permutations.
    pub(super) fn new(kind: &TensorKind) -> Option<Self> {
        let rank = kind.slots.len();
        let identity: Vec<u32> = (0..rank as u32).collect();
        let mut group = Self {
            rank,
            sources: identity.clone(),
            targets: Vec::new(),
            negative: 0,
            odd_identity: false,
            order: 1,
        };
        let mut known = HashMap::from([(identity, 0)]);
        let mut element = 0;
        while element < group.order {
            for slot_move in &kind.moves {
                let old = &group.sources[element * rank..(element + 1) * rank];
                let new: Vec<_> = slot_move.positions.iter().map(|&slot| old[slot]).collect();
                let negative = group.is_odd(element) ^ slot_move.negative;
                if let Some(&index) = known.get(&new) {
                    group.odd_identity |= group.is_odd(index) != negative;
                } else if group.order == MAX_LISTED {
                    return None;
                } else {
                    group.negative |= Elements::from(negative) << group.order;
                    group.sources.extend(&new);
                    known.insert(new, group.order);
                    group.order += 1;
                }
            }
            element += 1;
        }
        group.targets = vec![0; group.sources.len()];
        for element in 0..group.order {
            for slot in 0..rank {
                let source = group.source(element, slot);
                group.targets[element * rank + source] = slot as u32;
            }
        }
        Some(group)
    }

    pub(super) fn rank(&self) -> usize {
        self.rank
    }

    pub(super) fn is_odd(&self, element: usize) -> bool {
        self.negative >> element & 1 == 1
    }

    /// The old slot whose index an element puts into a new slot.
    pub(super) fn source(&self, element: usize, slot: usize) -> usize {
        self.sources[element * self.rank + slot] as usize
    }

    /// The new slot of an old slot.
    pub(super) fn target(&self, element: usize, slot: usize) -> usize {
        self.targets[element * self.rank + slot] as usize
    }

    /// Finds the least new slot that these elements give an old slot, and
    /// the elements that do so.
    pub(super) fn least_target(&self, elements: Elements, slot: usize) -> (usize, Elements) {
        let mut best = (self.rank, 0);
        for element in members(elements) {
            let target = self.target(element, slot);
            if target < best.0 {
                best = (target, 0);
            }
            if target == best.0 {
                best.1 |= 1 << element;
            }
        }
        best
    }

    /// All elements.
    pub(super) fn all(&self) -> Elements {
        Elements::MAX >> (MAX_LISTED - self.order)
    }

    /// Picks elements of a coset so that their quotients with the first one
    /// generate the subgroup behind the coset.
    pub(super) fn coset_generators(&self, coset: Elements) -> Vec<usize> {
        let mut rest = members(coset);
        let Some(first) = rest.next() else {
            return Vec::new();
        };
        let mut picked: Vec<usize> = Vec::new();
        let mut reached: Elements = 1 << first;
        for element in rest {
            if reached >> element & 1 == 1 {
                continue;
            }
            picked.push(element);
            // Close the reached part of the coset under all quotients.
            let mut open = reached;
            while open != 0 {
                let from = open.trailing_zeros() as usize;
                open &= open - 1;
                for &by in &picked {
                    let next = self.divide_multiply(from, first, by);
                    if reached >> next & 1 == 0 {
                        reached |= 1 << next;
                        open |= 1 << next;
                    }
                }
            }
        }
        picked
    }

    /// The element that sends each old slot where `by` sends the old slot
    /// that `first` puts at the place where `from` sends it.
    fn divide_multiply(&self, from: usize, first: usize, by: usize) -> usize {
        (0..self.order)
            .find(|&element| {
                (0..self.rank).all(|slot| {
                    let source = self.source(first, self.target(from, slot));
                    self.target(element, slot) == self.target(by, source)
                })
            })
            .expect("the product of slot permutations is listed")
    }
}

/// Iterates over a set of elements in increasing order.
pub(super) fn members(mut elements: Elements) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        (elements != 0).then(|| {
            let element = elements.trailing_zeros() as usize;
            elements &= elements - 1;
            element
        })
    })
}
