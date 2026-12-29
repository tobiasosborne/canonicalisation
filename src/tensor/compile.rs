//! The fixed layout of a monomial, and the signed word action on it.
//!
//! Positions are the slots in layout order. Labels are the names, the ends
//! of all pairs, and one hidden label for each factor. A hidden label never
//! occurs in the word. It moves with its factor, so that exchanging two
//! factors without slots is still a visible element of the group.

use std::ops::Range;

use super::{Declarations, MAX_ACTION_ENTRIES, Monomial, Space, TensorError, TensorKind};
use crate::Generator;

/// The normal order of the factors of a monomial.
///
/// Ordered factors come first, as they are written. The others are sorted by
/// kind and otherwise stay as they are written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Layout {
    /// The written place of each factor in the normal order.
    pub factors: Vec<usize>,
    /// The first position of each factor, and the total number of slots.
    pub starts: Vec<usize>,
    /// Whether this reordering changes the sign.
    pub negative: bool,
}

impl Layout {
    /// Returns the positions of the factor at a place of the normal order.
    pub fn slots(&self, place: usize) -> Range<usize> {
        self.starts[place]..self.starts[place + 1]
    }

    /// Returns the total number of slots.
    pub fn width(&self) -> usize {
        self.starts[self.factors.len()]
    }
}

/// A monomial as a word with a signed action, ready for the other solvers.
///
/// The least word in this orbit describes the canonical monomial. Its sign
/// does not include [`Layout::negative`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Compiled {
    /// The order of the factors behind the positions of the word.
    pub layout: Layout,
    /// The label in each slot.
    pub word: Vec<usize>,
    /// The number of labels, including one hidden label for each factor.
    pub label_count: usize,
    /// Slot moves, factor exchanges, exchanges of the ends of a pair, and
    /// exchanges of neighbouring pairs, in this order.
    pub generators: Vec<Generator>,
}

/// A checked monomial in normal order, without its generators.
#[derive(Debug)]
pub(super) struct Arranged {
    pub(super) layout: Layout,
    /// The kind at each place of the normal order.
    pub(super) frame: Vec<usize>,
    pub(super) word: Vec<usize>,
    /// The number of pairs of each type.
    pub(super) pairs: Vec<usize>,
    /// The number of names.
    pub(super) names: usize,
}

impl Arranged {
    pub(super) fn pair_count(&self) -> usize {
        self.pairs.iter().sum()
    }

    /// The number of labels that can occur in the word.
    pub(super) fn visible(&self) -> usize {
        self.names + 2 * self.pair_count()
    }

    /// Whether the factor at the next place can be exchanged with this one.
    pub(super) fn exchangeable(&self, space: &Space, place: usize) -> bool {
        self.frame.get(place + 1) == Some(&self.frame[place])
            && !space.declarations.kinds[self.frame[place]].ordered
    }
}

impl Space {
    /// Checks a monomial and brings its factors into normal order.
    pub(super) fn arrange(&self, monomial: &Monomial) -> Result<Arranged, TensorError> {
        let Self { declarations, .. } = self;
        if monomial.pairs.len() != declarations.types.len() {
            return Err(TensorError::PairCounts {
                expected: declarations.types.len(),
                actual: monomial.pairs.len(),
            });
        }
        let kinds: Vec<&TensorKind> = monomial
            .factors
            .iter()
            .enumerate()
            .map(|(index, factor)| {
                let kind = declarations
                    .kinds
                    .get(factor.kind)
                    .ok_or(TensorError::UnknownKind {
                        factor: index,
                        kind: factor.kind,
                    })?;
                if factor.labels.len() == kind.slots.len() {
                    Ok(kind)
                } else {
                    Err(TensorError::Rank {
                        factor: index,
                        expected: kind.slots.len(),
                        actual: factor.labels.len(),
                    })
                }
            })
            .collect::<Result<_, _>>()?;

        // Each end of a pair needs its own slot, which bounds the tables.
        let width: usize = kinds.iter().map(|kind| kind.slots.len()).sum();
        let names = declarations.names.len();
        let mut visible = names;
        for &count in &monomial.pairs {
            visible = count
                .checked_mul(2)
                .and_then(|ends| ends.checked_add(visible))
                .filter(|&visible| visible - names <= width)
                .ok_or(TensorError::Occurrences {
                    label: visible,
                    count: 0,
                })?;
        }
        let mut types: Vec<_> = declarations
            .names
            .iter()
            .map(|name| name.index_type)
            .collect();
        for (index_type, &count) in monomial.pairs.iter().enumerate() {
            types.resize(types.len() + 2 * count, index_type);
        }
        let mut occurrences = vec![0; visible];
        for (index, (factor, kind)) in monomial.factors.iter().zip(&kinds).enumerate() {
            for (slot, (&label, index_type)) in factor.labels.iter().zip(&kind.slots).enumerate() {
                if types.get(label) != Some(index_type) {
                    return Err(TensorError::Label {
                        factor: index,
                        slot,
                    });
                }
                occurrences[label] += 1;
            }
        }
        for (label, &count) in occurrences.iter().enumerate() {
            let component = label < names && declarations.names[label].component;
            if count != 1 && !component {
                return Err(TensorError::Occurrences { label, count });
            }
        }

        let mut factors: Vec<_> = (0..kinds.len()).collect();
        factors.sort_by_key(|&index| {
            let kind = kinds[index];
            (!kind.ordered).then_some(monomial.factors[index].kind)
        });
        let mut starts = vec![0];
        let mut word = Vec::with_capacity(width);
        for &index in &factors {
            word.extend(&monomial.factors[index].labels);
            starts.push(word.len());
        }
        let odd: Vec<_> = factors
            .iter()
            .copied()
            .filter(|&index| kinds[index].is_odd())
            .collect();
        Ok(Arranged {
            frame: factors
                .iter()
                .map(|&index| monomial.factors[index].kind)
                .collect(),
            layout: Layout {
                factors,
                starts,
                negative: sorts_oddly(&odd),
            },
            word,
            pairs: monomial.pairs.clone(),
            names,
        })
    }

    /// Returns the normal order of the factors of a monomial.
    ///
    /// # Errors
    ///
    /// Rejects a monomial that does not fit the declarations.
    pub fn layout(&self, monomial: &Monomial) -> Result<Layout, TensorError> {
        Ok(self.arrange(monomial)?.layout)
    }

    /// Returns a monomial as a word with a signed action.
    ///
    /// # Errors
    ///
    /// Rejects a monomial that does not fit the declarations, and actions
    /// with more than [`MAX_ACTION_ENTRIES`] entries.
    pub fn compile(&self, monomial: &Monomial) -> Result<Compiled, TensorError> {
        self.compile_arranged(&self.arrange(monomial)?)
    }

    pub(super) fn compile_arranged(&self, arranged: &Arranged) -> Result<Compiled, TensorError> {
        Ok(Compiled {
            layout: arranged.layout.clone(),
            word: arranged.word.clone(),
            label_count: arranged.visible() + arranged.frame.len(),
            generators: self.generators(arranged)?,
        })
    }

    fn generators(&self, arranged: &Arranged) -> Result<Vec<Generator>, TensorError> {
        let Declarations { types, kinds, .. } = &self.declarations;
        let Arranged { layout, frame, .. } = arranged;
        let width = layout.width();
        let visible = arranged.visible();
        let label_count = visible + frame.len();

        // This over-estimates the exchanges, by at most a factor of two.
        let count = frame
            .iter()
            .map(|&kind| kinds[kind].moves.len() + 1)
            .sum::<usize>()
            + 2 * arranged.pair_count();
        if count
            .checked_mul(width + label_count)
            .is_none_or(|entries| entries > MAX_ACTION_ENTRIES)
        {
            return Err(TensorError::TooLarge);
        }

        let identity = |negative| Generator {
            negative,
            positions: (0..width).collect(),
            labels: (0..label_count).collect(),
        };
        let mut generators = Vec::with_capacity(count);
        for (place, &kind) in frame.iter().enumerate() {
            let start = layout.starts[place];
            for slot_move in &kinds[kind].moves {
                let mut generator = identity(slot_move.negative);
                for (slot, source) in slot_move.positions.iter().enumerate() {
                    generator.positions[start + slot] = start + source;
                }
                generators.push(generator);
            }
        }
        for (place, &kind) in frame.iter().enumerate() {
            if arranged.exchangeable(self, place) {
                let mut generator = identity(kinds[kind].is_odd());
                let rank = kinds[kind].slots.len();
                for slot in layout.slots(place) {
                    generator.positions.swap(slot, slot + rank);
                }
                generator.labels.swap(visible + place, visible + place + 1);
                generators.push(generator);
            }
        }
        let blocks = || {
            let mut start = arranged.names;
            types
                .iter()
                .zip(&arranged.pairs)
                .map(move |(metric, count)| {
                    let first = start;
                    start += 2 * count;
                    (metric, (first..start).step_by(2))
                })
        };
        for (metric, block) in blocks() {
            if let Some(negative) = metric.exchange() {
                for end in block {
                    let mut generator = identity(negative);
                    generator.labels.swap(end, end + 1);
                    generators.push(generator);
                }
            }
        }
        for (_, block) in blocks() {
            for end in block.skip(1) {
                let mut generator = identity(false);
                generator.labels.swap(end - 2, end);
                generator.labels.swap(end - 1, end + 1);
                generators.push(generator);
            }
        }
        Ok(generators)
    }
}

/// Returns whether sorting these distinct numbers is an odd permutation.
pub(super) fn sorts_oddly(numbers: &[usize]) -> bool {
    let mut order: Vec<_> = (0..numbers.len()).collect();
    order.sort_unstable_by_key(|&index| numbers[index]);
    let mut odd = false;
    for start in 0..order.len() {
        // Undo the permutation one exchange at a time.
        while order[start] != start {
            let next = order[start];
            order.swap(start, next);
            odd = !odd;
        }
    }
    odd
}
