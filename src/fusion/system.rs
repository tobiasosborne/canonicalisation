//! F-symbols and exact pentagon verification.

use std::fmt;
use std::sync::Arc;

use super::FusionError;
use super::ring::{FusionRing, Grading, Move, Relabelling, same_ring};
use super::scalar::{Scalar, Surd};

/// Coordinates of one scalar pentagon.
///
/// Both routes start at the tree `(((a b)→e c)→f d)→t` and end at
/// `(a (b (c d)→g)→h)→t`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Pentagon {
    /// First object.
    pub a: usize,
    /// Second object.
    pub b: usize,
    /// Third object.
    pub c: usize,
    /// Fourth object.
    pub d: usize,
    /// Channel of `a b` in the starting tree.
    pub e: usize,
    /// Channel of `e c` in the starting tree.
    pub f: usize,
    /// Channel of `c d` in the final tree.
    pub g: usize,
    /// Channel of `b g` in the final tree.
    pub h: usize,
    /// Total channel.
    pub t: usize,
}

/// The outcome of evaluating every coherence condition on the F-symbols.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Verification {
    equations: usize,
    failures: Vec<Pentagon>,
    singular: Vec<[usize; 4]>,
    strict_unit: bool,
    unitary: bool,
}

impl Verification {
    /// Returns the number of scalar pentagons evaluated.
    pub fn equations(&self) -> usize {
        self.equations
    }

    /// Returns every violated pentagon in lexicographic order.
    pub fn failures(&self) -> &[Pentagon] {
        &self.failures
    }

    /// Returns the legs `[a, b, c, d]` of every singular F-matrix.
    pub fn singular(&self) -> &[[usize; 4]] {
        &self.singular
    }

    /// Returns whether every pentagon holds and every F-matrix is invertible.
    pub fn is_consistent(&self) -> bool {
        self.failures.is_empty() && self.singular.is_empty()
    }

    /// Returns whether F is one whenever `a`, `b` or `c` is the unit.
    pub fn has_strict_unit(&self) -> bool {
        self.strict_unit
    }

    /// Returns whether every F-matrix is unitary.
    pub fn is_unitary(&self) -> bool {
        self.unitary
    }
}

/// Exact F-symbols on a fusion ring.
///
/// The values may violate the pentagon. Call [`Self::verify`] before treating
/// them as a fusion category.
#[derive(Clone, Debug)]
pub struct FusionSystem<S> {
    ring: Arc<FusionRing>,
    symbols: Vec<S>,
}

impl<S: Scalar> PartialEq for FusionSystem<S> {
    /// Compares fusion rules and all F-symbols in the given gauge. Names are ignored.
    fn eq(&self, other: &Self) -> bool {
        same_ring(&self.ring, &other.ring) && self.symbols == other.symbols
    }
}

impl<S: Scalar> Eq for FusionSystem<S> {}

impl<S: Scalar> FusionSystem<S> {
    /// Evaluates `symbol` at every admissible coordinate.
    pub fn new(ring: Arc<FusionRing>, symbol: impl FnMut(Move) -> S) -> Self {
        let symbols = ring.moves().iter().copied().map(symbol).collect();
        Self { ring, symbols }
    }

    pub(crate) fn from_symbols(ring: Arc<FusionRing>, symbols: Vec<S>) -> Self {
        debug_assert_eq!(ring.moves().len(), symbols.len());
        Self { ring, symbols }
    }

    /// Returns the fusion rules.
    pub fn ring(&self) -> &Arc<FusionRing> {
        &self.ring
    }

    /// Returns all F-symbols in the order of [`FusionRing::moves`].
    pub fn symbols(&self) -> &[S] {
        &self.symbols
    }

    /// Returns one F-symbol, or `None` where the fusion rules forbid it.
    pub fn symbol(&self, index: Move) -> Option<&S> {
        self.ring.move_index(index).map(|i| &self.symbols[i])
    }

    /// Returns a copy with one F-symbol replaced.
    ///
    /// # Errors
    ///
    /// The coordinate must be admissible.
    pub fn with_symbol(&self, index: Move, value: S) -> Result<Self, FusionError> {
        let position = self
            .ring
            .move_index(index)
            .ok_or(FusionError::Inadmissible)?;
        let mut changed = self.clone();
        changed.symbols[position] = value;
        Ok(changed)
    }

    /// Applies a map to every F-symbol, for example a field embedding.
    ///
    /// A ring homomorphism preserves every pentagon.
    pub fn map_symbols<T: Scalar>(&self, map: impl FnMut(&S) -> T) -> FusionSystem<T> {
        FusionSystem {
            ring: Arc::clone(&self.ring),
            symbols: self.symbols.iter().map(map).collect(),
        }
    }

    /// Returns the matrix `F^{abc}_d` with rows `e` and columns `f`.
    pub fn matrix(&self, legs: [usize; 4]) -> Option<Vec<Vec<S>>> {
        let block = self.ring.block(legs)?;
        Some(
            (0..block.dimension())
                .map(|row| {
                    (0..block.dimension())
                        .map(|column| self.symbols[block.entry(row, column)].clone())
                        .collect()
                })
                .collect(),
        )
    }

    /// Returns the matrix of `(F^{abc}_d)⁻¹` with rows `f` and columns `e`.
    ///
    /// `None` means that the legs are inadmissible or the matrix is singular.
    ///
    /// # Errors
    ///
    /// Reports overflow during exact elimination.
    pub fn inverse_matrix(&self, legs: [usize; 4]) -> Result<Option<Vec<Vec<S>>>, FusionError> {
        match self.matrix(legs) {
            Some(matrix) => invert(matrix),
            None => Ok(None),
        }
    }

    /// Evaluates every pentagon, matrix inverse and unit condition.
    ///
    /// There is one scalar pentagon for each pair of a left-nested and a
    /// right-nested basis tree with the same four objects and total. The
    /// complete set is therefore the matrix form of the pentagon. An equation
    /// without an admissible term on one side equates the other side to zero.
    ///
    /// # Errors
    ///
    /// Overflow makes the verification inconclusive.
    pub fn verify(&self) -> Result<Verification, FusionError> {
        let ring = &*self.ring;
        let labels = 0..ring.rank();
        let mut equations = 0;
        let mut failures = Vec::new();
        for [a, b, e] in ring.vertices().iter().copied() {
            for c in labels.clone() {
                for &f in ring.fuse(e, c) {
                    for d in labels.clone() {
                        for &g in ring.fuse(c, d) {
                            for &h in ring.fuse(b, g) {
                                for &t in ring.fuse(f, d) {
                                    if !ring.admits([a, h, t]) {
                                        continue;
                                    }
                                    #[rustfmt::skip]
                                    let cell = Pentagon { a, b, c, d, e, f, g, h, t };
                                    equations += 1;
                                    if !self.pentagon_holds(cell)? {
                                        failures.push(cell);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        failures.sort_unstable();

        let mut singular = Vec::new();
        let mut unitary = true;
        for block in ring.blocks() {
            let matrix = self.matrix(block.legs).unwrap_or_default();
            match invert(matrix.clone())? {
                Some(inverse) => {
                    unitary &= matrix.iter().enumerate().all(|(row, entries)| {
                        entries
                            .iter()
                            .enumerate()
                            .all(|(column, value)| value.conjugate() == inverse[column][row])
                    });
                }
                None => {
                    singular.push(block.legs);
                    unitary = false;
                }
            }
        }
        let strict_unit = ring
            .moves()
            .iter()
            .zip(&self.symbols)
            .all(|(m, value)| (m.a != 0 && m.b != 0 && m.c != 0) || value.is_one());
        Ok(Verification {
            equations,
            failures,
            singular,
            strict_unit,
            unitary,
        })
    }

    /// Compares `F^{ecd}_t[f,g] F^{abg}_t[e,h]` with
    /// `Σ_j F^{abc}_f[e,j] F^{ajd}_t[f,h] F^{bcd}_h[j,g]`.
    #[rustfmt::skip]
    fn pentagon_holds(&self, cell: Pentagon) -> Result<bool, FusionError> {
        let Pentagon { a, b, c, d, e, f, g, h, t } = cell;
        let short = match (
            self.symbol(Move { a: e, b: c, c: d, d: t, e: f, f: g }),
            self.symbol(Move { a, b, c: g, d: t, e, f: h }),
        ) {
            (Some(x), Some(y)) => x.try_mul(y)?,
            _ => S::zero(),
        };
        let mut long = S::zero();
        for &j in self.ring.fuse(b, c) {
            if let (Some(x), Some(y), Some(z)) = (
                self.symbol(Move { a, b, c, d: f, e, f: j }),
                self.symbol(Move { a, b: j, c: d, d: t, e: f, f: h }),
                self.symbol(Move { a: b, b: c, c: d, d: h, e: j, f: g }),
            ) {
                long = long.try_add(&x.try_mul(y)?.try_mul(z)?)?;
            }
        }
        Ok(short == long)
    }

    /// Multiplies `F^{abc}` by `(-1)^{x(a) y(b) z(c)}` for gradings `[x, y, z]`.
    ///
    /// The sign is a cup product of homomorphisms to Z₂ and hence a 3-cocycle.
    /// Every pentagon therefore survives.
    ///
    /// # Errors
    ///
    /// The gradings must be additive for these fusion rules.
    pub fn twist_by_cup(&self, gradings: [&Grading; 3]) -> Result<Self, FusionError> {
        for grading in gradings {
            self.ring.grading(grading.odd())?;
        }
        let [x, y, z] = gradings.map(Grading::odd);
        let symbols = self.ring.moves().iter().zip(&self.symbols);
        let symbols = symbols
            .map(|(m, value)| {
                if x[m.a] && y[m.b] && z[m.c] {
                    value.negated()
                } else {
                    value.clone()
                }
            })
            .collect();
        Ok(Self::from_symbols(Arc::clone(&self.ring), symbols))
    }

    /// Multiplies `F^{abc}` by minus one when `a`, `b` and `c` are all odd.
    ///
    /// The sign is the 3-cocycle generating `H³(Z₂, U(1))`, pulled back along
    /// the grading. This is the F-symbol part of stacking the nontrivial
    /// bosonic Z₂ SPT. Applying it twice restores the input.
    ///
    /// # Errors
    ///
    /// The grading must be additive for these fusion rules.
    pub fn stack_spt(&self, grading: &Grading) -> Result<Self, FusionError> {
        self.twist_by_cup([grading; 3])
    }

    /// Pulls the F-symbols back along an automorphism of the fusion rules.
    ///
    /// The new symbol at `(a, b, …)` is the old one at the images.
    ///
    /// # Errors
    ///
    /// The relabelling must preserve these fusion rules.
    pub fn relabel(&self, relabelling: &Relabelling) -> Result<Self, FusionError> {
        let relabelling = self.ring.relabelling(relabelling.image())?;
        let image = relabelling.image();
        self.pull_back(Arc::clone(&self.ring), |label| image[label])
    }

    /// Restricts to labels closed under fusion. Entry `i` becomes label `i`.
    ///
    /// # Errors
    ///
    /// Returns an error unless the labels form a fusion subring.
    pub fn restrict(&self, labels: &[usize]) -> Result<Self, FusionError> {
        let ring = Arc::new(self.ring.subring(labels)?);
        self.pull_back(ring, |label| labels[label])
    }

    fn pull_back(
        &self,
        ring: Arc<FusionRing>,
        image: impl Fn(usize) -> usize,
    ) -> Result<Self, FusionError> {
        let symbols = ring
            .moves()
            .iter()
            .map(|m| self.symbol(m.map(&image)).cloned())
            .collect::<Option<Vec<S>>>()
            .ok_or(FusionError::Inadmissible)?;
        Ok(Self::from_symbols(ring, symbols))
    }

    /// Forms the product of two systems, multiplying F-symbols componentwise.
    ///
    /// The pair `(i, j)` has label `i * other.ring().rank() + j`.
    ///
    /// # Errors
    ///
    /// Requires one name for each pair and representable products.
    pub fn product<N: Into<String>>(
        &self,
        other: &Self,
        names: impl IntoIterator<Item = N>,
    ) -> Result<Self, FusionError> {
        let ring = Arc::new(self.ring.product(&other.ring, names)?);
        let width = other.ring.rank();
        let symbols = ring
            .moves()
            .iter()
            .map(|m| {
                let left = self.symbol(m.map(|label| label / width));
                let right = other.symbol(m.map(|label| label % width));
                let (left, right) = left.zip(right).ok_or(FusionError::Inadmissible)?;
                Ok(left.try_mul(right)?)
            })
            .collect::<Result<_, FusionError>>()?;
        Ok(Self::from_symbols(ring, symbols))
    }

    /// Returns `F^{aaa}_a[0,0] F^{a0a}_0[a,a]` for a self-dual label `a`.
    ///
    /// This product is invariant under every gauge change. Its second factor
    /// is one for a strict unit. For a system gauge equivalent to a unitary
    /// one, it is the Frobenius–Schur indicator divided by the quantum
    /// dimension. `None` means that the label is not self-dual.
    ///
    /// # Errors
    ///
    /// The label must exist and the product must be representable.
    pub fn indicator_scalar(&self, label: usize) -> Result<Option<S>, FusionError> {
        self.ring.check_label(label)?;
        let a = label;
        if self.ring.dual(a) != a {
            return Ok(None);
        }
        #[rustfmt::skip]
        let zigzag = [
            Move { a, b: a, c: a, d: a, e: 0, f: 0 },
            Move { a, b: 0, c: a, d: 0, e: a, f: a },
        ];
        let [Some(cup), Some(unit)] = zigzag.map(|m| self.symbol(m)) else {
            return Err(FusionError::Inadmissible);
        };
        Ok(Some(cup.try_mul(unit)?))
    }
}

impl FusionSystem<Surd> {
    /// Returns the sign of [`Self::indicator_scalar`] in the real embedding.
    ///
    /// For a system gauge equivalent to a unitary one, this is the
    /// Frobenius–Schur indicator of a self-dual simple object. `None` means that the label is not self-dual
    /// or its scalar vanishes.
    ///
    /// # Errors
    ///
    /// The label must exist and the exact comparison must fit in 128 bits.
    pub fn indicator(&self, label: usize) -> Result<Option<Indicator>, FusionError> {
        let Some(value) = self.indicator_scalar(label)? else {
            return Ok(None);
        };
        Ok(match value.signum()? {
            1 => Some(Indicator::Positive),
            -1 => Some(Indicator::Negative),
            _ => None,
        })
    }
}

/// The Frobenius–Schur indicator of a self-dual simple object.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Indicator {
    /// The value `+1`.
    Positive,
    /// The value `-1`.
    Negative,
}

impl fmt::Display for Indicator {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Positive => "+1",
            Self::Negative => "-1",
        })
    }
}

/// Inverts a square matrix by exact Gauss–Jordan elimination.
///
/// Returns `None` exactly when the matrix is singular.
fn invert<S: Scalar>(mut matrix: Vec<Vec<S>>) -> Result<Option<Vec<Vec<S>>>, FusionError> {
    let size = matrix.len();
    let mut inverse: Vec<Vec<S>> = (0..size)
        .map(|row| {
            (0..size)
                .map(|column| if row == column { S::one() } else { S::zero() })
                .collect()
        })
        .collect();
    for pivot in 0..size {
        let Some(row) = (pivot..size).find(|&row| !matrix[row][pivot].is_zero()) else {
            return Ok(None);
        };
        matrix.swap(pivot, row);
        inverse.swap(pivot, row);
        let scale = matrix[pivot][pivot].try_inverse()?;
        for side in [&mut matrix, &mut inverse] {
            for value in &mut side[pivot] {
                *value = value.try_mul(&scale)?;
            }
        }
        for row in (0..size).filter(|&row| row != pivot) {
            let factor = matrix[row][pivot].negated();
            if factor.is_zero() {
                continue;
            }
            for side in [&mut matrix, &mut inverse] {
                let source = side[pivot].clone();
                for (value, source) in side[row].iter_mut().zip(&source) {
                    *value = value.try_add(&factor.try_mul(source)?)?;
                }
            }
        }
    }
    Ok(Some(inverse))
}
