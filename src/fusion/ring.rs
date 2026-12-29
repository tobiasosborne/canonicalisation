//! Finite multiplicity-free fusion rules.

use std::sync::Arc;

use super::FusionError;

/// An admissible vertex `a b → c`, stored as `[a, b, c]`.
pub type Vertex = [usize; 3];

/// Coordinates of one F-symbol `F^{abc}_d[e, f]`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Move {
    /// First object.
    pub a: usize,
    /// Second object.
    pub b: usize,
    /// Third object.
    pub c: usize,
    /// Total channel.
    pub d: usize,
    /// Channel of `a b`.
    pub e: usize,
    /// Channel of `b c`.
    pub f: usize,
}

impl Move {
    /// Returns the vertices `a b → e` and `e c → d` of the source tree, then
    /// `b c → f` and `a f → d` of the target tree.
    pub const fn vertices(&self) -> [Vertex; 4] {
        let Self { a, b, c, d, e, f } = *self;
        [[a, b, e], [e, c, d], [b, c, f], [a, f, d]]
    }

    /// Returns the image under a map of labels.
    pub(crate) fn map(&self, image: impl Fn(usize) -> usize) -> Self {
        Self {
            a: image(self.a),
            b: image(self.b),
            c: image(self.c),
            d: image(self.d),
            e: image(self.e),
            f: image(self.f),
        }
    }
}

/// The channels of one matrix `F^{abc}_d`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Block {
    /// The labels `[a, b, c, d]`.
    pub legs: [usize; 4],
    /// Row channels `e` in increasing order.
    pub left: Vec<usize>,
    /// Column channels `f` in increasing order.
    pub right: Vec<usize>,
    offset: usize,
}

impl Block {
    /// Returns the index of the row-major entry `(row, column)` among all moves.
    pub(crate) fn entry(&self, row: usize, column: usize) -> usize {
        self.offset + row * self.right.len() + column
    }

    /// Returns the size of the square matrix.
    pub fn dimension(&self) -> usize {
        self.left.len()
    }
}

/// A finite fusion ring with every multiplicity zero or one.
///
/// Construction checks the unit, associativity and unique two-sided duals.
/// Label `0` is the unit. The product need not commute.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FusionRing {
    names: Vec<String>,
    products: Vec<Vec<usize>>,
    duals: Vec<usize>,
    vertices: Vec<Vertex>,
    vertex_offsets: Vec<usize>,
    blocks: Vec<Block>,
    // Blocks with legs `[a, b, c, _]` start at entry `(a * rank + b) * rank + c`.
    block_offsets: Vec<usize>,
    moves: Vec<Move>,
}

impl FusionRing {
    /// Constructs a ring from names and the channels of each product.
    ///
    /// # Errors
    ///
    /// Returns the first violated fusion-ring law, or an error when a channel
    /// repeats.
    pub fn new<N: Into<String>>(
        names: impl IntoIterator<Item = N>,
        fuse: impl Fn(usize, usize) -> Vec<usize>,
    ) -> Result<Self, FusionError> {
        let names: Vec<String> = names.into_iter().map(Into::into).collect();
        let rank = names.len();
        if rank == 0 {
            return Err(FusionError::EmptyRing);
        }

        let mut products = Vec::with_capacity(rank * rank);
        let mut vertices = Vec::new();
        let mut vertex_offsets = Vec::with_capacity(rank * rank);
        for a in 0..rank {
            for b in 0..rank {
                let mut channels = fuse(a, b);
                channels.sort_unstable();
                if channels.is_empty() {
                    return Err(FusionError::EmptyProduct { factors: [a, b] });
                }
                if let Some(&label) = channels.iter().find(|&&c| c >= rank) {
                    return Err(FusionError::LabelOutOfBounds { label, rank });
                }
                if let Some(pair) = channels.windows(2).find(|pair| pair[0] == pair[1]) {
                    return Err(FusionError::Multiplicity {
                        vertex: [a, b, pair[0]],
                    });
                }
                vertex_offsets.push(vertices.len());
                vertices.extend(channels.iter().map(|&c| [a, b, c]));
                products.push(channels);
            }
        }

        let mut ring = Self {
            names,
            products,
            duals: Vec::with_capacity(rank),
            vertices,
            vertex_offsets,
            blocks: Vec::new(),
            block_offsets: Vec::with_capacity(rank * rank * rank + 1),
            moves: Vec::new(),
        };
        ring.check_unit()?;
        ring.build_blocks()?;
        ring.find_duals()?;
        Ok(ring)
    }

    fn check_unit(&self) -> Result<(), FusionError> {
        match (0..self.rank()).find(|&a| self.fuse(0, a) != [a] || self.fuse(a, 0) != [a]) {
            Some(label) => Err(FusionError::UnitLaw { label }),
            None => Ok(()),
        }
    }

    /// Lists every F-matrix. Equal row and column counts for all totals are
    /// exactly associativity of the ring.
    fn build_blocks(&mut self) -> Result<(), FusionError> {
        let rank = self.rank();
        for a in 0..rank {
            for b in 0..rank {
                for c in 0..rank {
                    self.block_offsets.push(self.blocks.len());
                    for d in 0..rank {
                        let left: Vec<usize> = self
                            .fuse(a, b)
                            .iter()
                            .copied()
                            .filter(|&e| self.admits([e, c, d]))
                            .collect();
                        let right: Vec<usize> = self
                            .fuse(b, c)
                            .iter()
                            .copied()
                            .filter(|&f| self.admits([a, f, d]))
                            .collect();
                        if left.len() != right.len() {
                            return Err(FusionError::NonAssociative { factors: [a, b, c] });
                        }
                        if left.is_empty() {
                            continue;
                        }
                        let offset = self.moves.len();
                        for &e in &left {
                            self.moves
                                .extend(right.iter().map(|&f| Move { a, b, c, d, e, f }));
                        }
                        self.blocks.push(Block {
                            legs: [a, b, c, d],
                            left,
                            right,
                            offset,
                        });
                    }
                }
            }
        }
        self.block_offsets.push(self.blocks.len());
        Ok(())
    }

    fn find_duals(&mut self) -> Result<(), FusionError> {
        for a in 0..self.rank() {
            let mut duals = (0..self.rank()).filter(|&b| self.admits([a, b, 0]));
            let dual = match (duals.next(), duals.next()) {
                (Some(b), None) if self.admits([b, a, 0]) => b,
                _ => return Err(FusionError::NoDual { label: a }),
            };
            self.duals.push(dual);
        }
        Ok(())
    }

    /// Returns the number of simple objects.
    pub fn rank(&self) -> usize {
        self.names.len()
    }

    /// Returns the display name of a label.
    ///
    /// # Panics
    ///
    /// Panics if the label is out of bounds.
    pub fn name(&self, label: usize) -> &str {
        &self.names[label]
    }

    /// Returns the channels of `a b` in increasing order.
    ///
    /// # Panics
    ///
    /// Panics if either label is out of bounds.
    pub fn fuse(&self, a: usize, b: usize) -> &[usize] {
        assert!(b < self.rank(), "label {b} is outside 0..{}", self.rank());
        &self.products[a * self.rank() + b]
    }

    /// Returns whether `a b → c` is a vertex. Unknown labels admit none.
    pub fn admits(&self, vertex: Vertex) -> bool {
        self.vertex_index(vertex).is_some()
    }

    /// Returns the dual of a label.
    ///
    /// # Panics
    ///
    /// Panics if the label is out of bounds.
    pub fn dual(&self, label: usize) -> usize {
        self.duals[label]
    }

    /// Returns whether a label has an inverse, so that `a ā` is the unit alone.
    ///
    /// # Panics
    ///
    /// Panics if the label is out of bounds.
    pub fn is_invertible(&self, label: usize) -> bool {
        self.fuse(label, self.dual(label)) == [0]
    }

    /// Returns every vertex in lexicographic order. Gauge factors use this order.
    pub fn vertices(&self) -> &[Vertex] {
        &self.vertices
    }

    /// Returns the position of a vertex in [`Self::vertices`].
    pub fn vertex_index(&self, [a, b, c]: Vertex) -> Option<usize> {
        if a >= self.rank() || b >= self.rank() {
            return None;
        }
        let pair = a * self.rank() + b;
        let position = self.products[pair].binary_search(&c).ok()?;
        Some(self.vertex_offsets[pair] + position)
    }

    /// Returns every F-matrix in lexicographic order of `[a, b, c, d]`.
    pub fn blocks(&self) -> &[Block] {
        &self.blocks
    }

    /// Returns the matrix with the given legs, if it is nonempty.
    pub fn block(&self, legs: [usize; 4]) -> Option<&Block> {
        let [a, b, c, d] = legs;
        let rank = self.rank();
        if a >= rank || b >= rank || c >= rank {
            return None;
        }
        let index = (a * rank + b) * rank + c;
        let range = self.block_offsets[index]..self.block_offsets[index + 1];
        self.blocks[range].iter().find(|block| block.legs[3] == d)
    }

    /// Returns every F-symbol coordinate in lexicographic order.
    pub fn moves(&self) -> &[Move] {
        &self.moves
    }

    /// Returns the position of an F-symbol in [`Self::moves`].
    pub fn move_index(&self, index: Move) -> Option<usize> {
        let Move { a, b, c, d, e, f } = index;
        let block = self.block([a, b, c, d])?;
        let row = block.left.binary_search(&e).ok()?;
        let column = block.right.binary_search(&f).ok()?;
        Some(block.entry(row, column))
    }

    /// Validates a Z₂ grading from the parity of each label.
    ///
    /// # Errors
    ///
    /// Requires one parity per label and additivity at every vertex.
    pub fn grading(&self, odd: &[bool]) -> Result<Grading, FusionError> {
        self.check_length(odd.len())?;
        match self
            .vertices
            .iter()
            .find(|&&[a, b, c]| odd[a] ^ odd[b] != odd[c])
        {
            Some(&vertex) => Err(FusionError::NotAGrading { vertex }),
            None => Ok(Grading { odd: odd.to_vec() }),
        }
    }

    /// Validates a permutation of labels preserving the fusion rules.
    ///
    /// # Errors
    ///
    /// Requires a bijection carrying each product to the product of the images.
    pub fn relabelling(&self, image: &[usize]) -> Result<Relabelling, FusionError> {
        self.check_length(image.len())?;
        let mut hit = vec![false; self.rank()];
        for &label in image {
            match hit.get_mut(label) {
                Some(hit) if !*hit => *hit = true,
                Some(_) => return Err(FusionError::NotAnAutomorphism),
                None => {
                    return Err(FusionError::LabelOutOfBounds {
                        label,
                        rank: self.rank(),
                    });
                }
            }
        }
        // An injective map preserving admissible triples preserves their
        // finite complement, and the unit is unique.
        if self
            .vertices
            .iter()
            .all(|vertex| self.admits(vertex.map(|label| image[label])))
        {
            Ok(Relabelling {
                image: image.to_vec(),
            })
        } else {
            Err(FusionError::NotAnAutomorphism)
        }
    }

    /// Lists every fusion-ring automorphism in lexicographic order of images.
    ///
    /// The search discards a partial map once two assigned labels fuse to an
    /// assigned channel differently from their images. Its worst case is
    /// factorial in the rank.
    pub fn automorphisms(&self) -> Vec<Relabelling> {
        let mut found = Vec::new();
        self.extend_automorphism(&mut vec![0], &mut found);
        found
    }

    fn extend_automorphism(&self, image: &mut Vec<usize>, found: &mut Vec<Relabelling>) {
        let next = image.len();
        if next == self.rank() {
            found.push(Relabelling {
                image: image.clone(),
            });
            return;
        }
        for label in 0..self.rank() {
            if image.contains(&label) {
                continue;
            }
            image.push(label);
            let consistent = (0..=next).all(|x| {
                (0..=next).all(|y| {
                    [[x, y, next], [x, next, y], [next, x, y]]
                        .iter()
                        .all(|&v| self.admits(v) == self.admits(v.map(|l| image[l])))
                })
            });
            if consistent {
                self.extend_automorphism(image, found);
            }
            image.pop();
        }
    }

    /// Forms the product ring. The pair `(i, j)` has label `i * other.rank() + j`.
    ///
    /// # Errors
    ///
    /// Requires one name for each pair.
    pub fn product<N: Into<String>>(
        &self,
        other: &Self,
        names: impl IntoIterator<Item = N>,
    ) -> Result<Self, FusionError> {
        let width = other.rank();
        let names: Vec<String> = names.into_iter().map(Into::into).collect();
        if names.len() != self.rank() * width {
            return Err(FusionError::WrongLength {
                expected: self.rank() * width,
                actual: names.len(),
            });
        }
        Self::new(names, |x, y| {
            let right = other.fuse(x % width, y % width);
            self.fuse(x / width, y / width)
                .iter()
                .flat_map(|&i| right.iter().map(move |&j| i * width + j))
                .collect()
        })
    }

    /// Restricts to labels closed under fusion. Entry `i` becomes label `i`.
    ///
    /// # Errors
    ///
    /// The list must start with the unit, avoid repetitions and be closed.
    pub fn subring(&self, labels: &[usize]) -> Result<Self, FusionError> {
        for &label in labels {
            self.check_label(label)?;
        }
        let position = |label| labels.iter().position(|&other| other == label);
        let closed = labels.first() == Some(&0)
            && labels.iter().enumerate().all(|(i, &a)| {
                position(a) == Some(i)
                    && labels
                        .iter()
                        .all(|&b| self.fuse(a, b).iter().all(|&c| position(c).is_some()))
            });
        if !closed {
            return Err(FusionError::NotASubring);
        }
        Self::new(labels.iter().map(|&label| self.name(label)), |i, j| {
            self.fuse(labels[i], labels[j])
                .iter()
                .filter_map(|&c| position(c))
                .collect()
        })
    }

    pub(crate) fn check_label(&self, label: usize) -> Result<(), FusionError> {
        if label < self.rank() {
            Ok(())
        } else {
            Err(FusionError::LabelOutOfBounds {
                label,
                rank: self.rank(),
            })
        }
    }

    fn check_length(&self, actual: usize) -> Result<(), FusionError> {
        if actual == self.rank() {
            Ok(())
        } else {
            Err(FusionError::WrongLength {
                expected: self.rank(),
                actual,
            })
        }
    }
}

/// Returns whether two shared rings carry the same fusion rules, ignoring names.
///
/// The products determine every other table.
pub(crate) fn same_ring(left: &Arc<FusionRing>, right: &Arc<FusionRing>) -> bool {
    Arc::ptr_eq(left, right) || left.products == right.products
}

/// A validated homomorphism from the fusion rules to Z₂.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Grading {
    odd: Vec<bool>,
}

impl Grading {
    /// Returns the parity of each label.
    pub fn odd(&self) -> &[bool] {
        &self.odd
    }
}

/// A validated automorphism of the fusion rules.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Relabelling {
    image: Vec<usize>,
}

impl Relabelling {
    /// Returns the image of each label.
    pub fn image(&self) -> &[usize] {
        &self.image
    }
}
