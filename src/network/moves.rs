//! Signed moves on a network layout, including moves of factors with no slots.
//!
//! A move acts from the right and is stored by its pushforwards. The
//! occurrence permutation is part of the data because a block exchange of
//! nullary factors moves no port. Without it, three identical nullary factors
//! would appear to have no symmetry.

use super::{CompiledNetwork, Exchange, Network};
use crate::Generator;
use crate::group::{Permutation, PermutationError};

/// Sizes of the three point sets moved by a [`Move`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Shape {
    /// Number of factor occurrences, including those without slots.
    pub occurrences: usize,
    /// Number of factor ports.
    pub ports: usize,
    /// Number of boundary legs.
    pub legs: usize,
}

/// A signed relabelling of occurrences, ports and boundary legs.
///
/// Each component is a pushforward in compiled numbering. Two moves are equal
/// only if all three permutations and the sign agree, whatever their effect on
/// a particular wiring.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Move {
    pub(super) occurrences: Permutation,
    pub(super) ports: Permutation,
    pub(super) legs: Permutation,
    pub(super) negative: bool,
}

impl Move {
    /// Returns the positive move fixing every point.
    pub fn identity(shape: Shape) -> Self {
        Self {
            occurrences: Permutation::identity(shape.occurrences),
            ports: Permutation::identity(shape.ports),
            legs: Permutation::identity(shape.legs),
            negative: false,
        }
    }

    /// Returns the sizes of the moved point sets.
    pub fn shape(&self) -> Shape {
        Shape {
            occurrences: self.occurrences.degree(),
            ports: self.ports.degree(),
            legs: self.legs.degree(),
        }
    }

    /// Returns the pushforward of factor occurrences.
    pub fn occurrences(&self) -> &Permutation {
        &self.occurrences
    }

    /// Returns the pushforward of compiled ports.
    pub fn ports(&self) -> &Permutation {
        &self.ports
    }

    /// Returns the pushforward of boundary legs.
    pub fn legs(&self) -> &Permutation {
        &self.legs
    }

    /// Returns whether the move reverses the sign.
    pub fn negative(&self) -> bool {
        self.negative
    }

    /// Returns whether every boundary leg is fixed.
    pub fn fixes_boundary(&self) -> bool {
        is_identity(&self.legs)
    }

    /// Applies `self` first and `next` second.
    ///
    /// # Errors
    /// Returns an error if the shapes differ.
    pub fn then(&self, next: &Self) -> Result<Self, PermutationError> {
        Ok(Self {
            occurrences: self.occurrences.then(&next.occurrences)?,
            ports: self.ports.then(&next.ports)?,
            legs: self.legs.then(&next.legs)?,
            negative: self.negative ^ next.negative,
        })
    }

    /// Returns the inverse move, which has the same sign.
    pub fn inverse(&self) -> Self {
        Self {
            occurrences: self.occurrences.inverse(),
            ports: self.ports.inverse(),
            legs: self.legs.inverse(),
            negative: self.negative,
        }
    }

    /// Writes the move as a word generator. Positions are ports. Labels are
    /// ports, then legs, then occurrences. No mate word contains an occurrence
    /// label, so the final block records invisible exchanges and nothing else.
    pub(super) fn generator(&self) -> Generator {
        let shape = self.shape();
        let mut labels = Vec::with_capacity(shape.ports + shape.legs + shape.occurrences);
        labels.extend_from_slice(self.ports.images());
        let offset = labels.len();
        labels.extend(self.legs.images().iter().map(|&leg| offset + leg));
        let offset = labels.len();
        labels.extend(self.occurrences.images().iter().map(|&i| offset + i));
        Generator {
            negative: self.negative,
            positions: self.ports.inverse().images().to_vec(),
            labels,
        }
    }

    /// Reads back a product of generators written by [`Self::generator`].
    /// The three label blocks are invariant under every such product.
    pub(super) fn from_generator(
        generator: &Generator,
        shape: Shape,
    ) -> Result<Self, PermutationError> {
        let (ports, rest) = generator.labels.split_at(shape.ports);
        let (legs, occurrences) = rest.split_at(shape.legs);
        let block = |images: &[usize], offset: usize| {
            Permutation::new(
                images
                    .iter()
                    .map(|&image| image.wrapping_sub(offset))
                    .collect(),
            )
        };
        Ok(Self {
            occurrences: block(occurrences, shape.ports + shape.legs)?,
            ports: block(ports, 0)?,
            legs: block(legs, shape.ports)?,
            negative: generator.negative,
        })
    }
}

pub(super) fn is_identity(permutation: &Permutation) -> bool {
    permutation
        .images()
        .iter()
        .copied()
        .eq(0..permutation.degree())
}

/// Exchanges two points. Both must be below `degree`.
pub(super) fn transposition(degree: usize, a: usize, b: usize) -> Permutation {
    let mut images: Vec<_> = (0..degree).collect();
    images.swap(a, b);
    Permutation::new(images).expect("a swap of the identity is a permutation")
}

impl Network {
    /// Returns the sizes of the occurrence, port and external label sets.
    pub fn shape(&self) -> Shape {
        Shape {
            occurrences: self.layout.factors.len(),
            ports: self.word.len(),
            legs: self.label_count - self.word.len(),
        }
    }

    /// Maps an input factor to its occurrence number in compiled order.
    pub fn occurrence_index(&self, factor: usize) -> Option<usize> {
        self.layout.by_input.get(factor).copied()
    }

    /// Maps an occurrence number back to the input factor.
    pub fn factor_at(&self, occurrence: usize) -> Option<usize> {
        Some(self.layout.factors.get(occurrence)?.input)
    }

    /// Returns the declared generators with their occurrence permutations, in
    /// the order used by [`Self::compile`]. External labels stay fixed.
    pub fn moves(&self) -> Vec<Move> {
        let shape = self.shape();
        let mut moves = Vec::new();
        for factor in &self.layout.factors {
            for slot_generator in &self.layout.kinds[factor.kind].slot_generators {
                let mut ports: Vec<_> = (0..shape.ports).collect();
                for (slot, &image) in slot_generator.pushforward.iter().enumerate() {
                    ports[factor.start + slot] = factor.start + image;
                }
                moves.push(Move {
                    ports: Permutation::new(ports).expect("slot generators were validated"),
                    negative: slot_generator.negative,
                    ..Move::identity(shape)
                });
            }
        }
        for (index, pair) in self.layout.factors.windows(2).enumerate() {
            let (left, right) = (&pair[0], &pair[1]);
            let kind = &self.layout.kinds[left.kind];
            let Exchange::Exchangeable { negative } = kind.exchange else {
                continue;
            };
            if left.kind != right.kind {
                continue;
            }
            let mut ports: Vec<_> = (0..shape.ports).collect();
            for slot in 0..kind.arity {
                ports.swap(left.start + slot, right.start + slot);
            }
            moves.push(Move {
                occurrences: transposition(shape.occurrences, index, index + 1),
                ports: Permutation::new(ports).expect("a block exchange is a permutation"),
                negative,
                ..Move::identity(shape)
            });
        }
        moves
    }

    /// Compiles to the same mate word as [`Self::compile`], with one further
    /// label for each factor occurrence.
    ///
    /// The word never contains the occurrence labels. The group returned by
    /// [`crate::analysis::analyse`] or [`crate::coset::canonicalise`] then
    /// distinguishes every occurrence permutation, including exchanges of
    /// factors without slots. The least word and its signs are unchanged.
    pub fn compile_faithful(&self) -> CompiledNetwork {
        let shape = self.shape();
        CompiledNetwork {
            word: self.word.clone(),
            label_count: self.label_count + shape.occurrences,
            generators: self.moves().iter().map(Move::generator).collect(),
        }
    }
}
