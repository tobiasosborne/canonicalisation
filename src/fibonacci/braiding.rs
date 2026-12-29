//! R-symbols, exact hexagon verification and the braided Fibonacci classes.
//!
//! The symbol `R^{ab}_c` exchanges the factors of the vertex `a b → c`. The two
//! hexagons compare the ways to move `c` past `a` and `b`:
//!
//! ```text
//! R^{ac}_x F^{acb}_{d;xy} R^{bc}_y       = Σ_f F^{cab}_{d;xf} R^{fc}_d F^{abc}_{d;fy}
//! F^{acb}_{d;xy} / (R^{ca}_x R^{cb}_y)   = Σ_f F^{cab}_{d;xf} F^{abc}_{d;fy} / R^{cf}_d
//! ```
//!
//! A gauge change multiplies `R^{ab}_c` by `Γ^{ba}_c / Γ^{ab}_c`. The verifier
//! accepts any commutative multiplicity-free fusion system. For the Fibonacci
//! fusion rules the consistent braidings are classified by a primitive fifth
//! root of unity.

use crate::fusion::ring::{Move, Vertex};
use crate::fusion::{FusionError, FusionSystem, Gauge, Scalar};

use super::{Classification, FibonacciError, Pentagonal, TAU, classify, family};

/// Coordinates of one scalar hexagon, in the notation of the module header.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Hexagon {
    /// Whether the crossings are inverted.
    pub inverse: bool,
    /// First object.
    pub a: usize,
    /// Second object.
    pub b: usize,
    /// The object that moves past the other two.
    pub c: usize,
    /// Total channel.
    pub d: usize,
    /// Channel of `a c`.
    pub x: usize,
    /// Channel of `b c`.
    pub y: usize,
}

/// The outcome of evaluating both families of hexagons.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HexagonReport {
    equations: usize,
    failures: Vec<Hexagon>,
    vanishing: Vec<Vertex>,
    unitary: bool,
}

impl HexagonReport {
    /// Returns the number of scalar equations in both families.
    pub fn equations(&self) -> usize {
        self.equations
    }

    /// Returns every violated equation in lexicographic order.
    ///
    /// Inverse hexagons are omitted when some R-symbol vanishes.
    pub fn failures(&self) -> &[Hexagon] {
        &self.failures
    }

    /// Returns the vertices with zero R-symbol.
    pub fn vanishing(&self) -> &[Vertex] {
        &self.vanishing
    }

    /// Returns whether all hexagons hold and all R-symbols are invertible.
    ///
    /// The pentagons are checked separately by [`FusionSystem::verify`].
    pub fn is_consistent(&self) -> bool {
        self.failures.is_empty() && self.vanishing.is_empty()
    }

    /// Returns whether every R-symbol has modulus one.
    pub fn is_unitary(&self) -> bool {
        self.unitary
    }
}

/// F-symbols together with one R-symbol for each vertex.
///
/// The values may violate the hexagons. Call [`Self::verify`] first.
#[derive(Clone, Debug)]
pub struct BraidedSystem<S> {
    fusion: FusionSystem<S>,
    symbols: Vec<S>,
}

impl<S: Scalar> PartialEq for BraidedSystem<S> {
    fn eq(&self, other: &Self) -> bool {
        self.fusion == other.fusion && self.symbols == other.symbols
    }
}

impl<S: Scalar> Eq for BraidedSystem<S> {}

impl<S: Scalar> BraidedSystem<S> {
    /// Evaluates `symbol` at every vertex `[a, b, c]` to define `R^{ab}_c`.
    ///
    /// # Errors
    ///
    /// The products `a b` and `b a` must have the same channels.
    pub fn new(
        fusion: FusionSystem<S>,
        symbol: impl FnMut(Vertex) -> S,
    ) -> Result<Self, FibonacciError> {
        let ring = fusion.ring();
        for a in 0..ring.rank() {
            for b in 0..a {
                if ring.fuse(a, b) != ring.fuse(b, a) {
                    return Err(FibonacciError::Noncommutative { factors: [b, a] });
                }
            }
        }
        let symbols = ring.vertices().iter().copied().map(symbol).collect();
        Ok(Self { fusion, symbols })
    }

    /// Returns the fusion system.
    pub fn fusion(&self) -> &FusionSystem<S> {
        &self.fusion
    }

    /// Returns all R-symbols in the order of the vertices of the ring.
    pub fn symbols(&self) -> &[S] {
        &self.symbols
    }

    /// Returns `R^{ab}_c`, or `None` for an inadmissible vertex.
    pub fn symbol(&self, vertex: Vertex) -> Option<&S> {
        let index = self.fusion.ring().vertex_index(vertex)?;
        Some(&self.symbols[index])
    }

    /// Returns a copy with one R-symbol replaced.
    ///
    /// # Errors
    ///
    /// The vertex must be admissible.
    pub fn with_symbol(&self, vertex: Vertex, value: S) -> Result<Self, FibonacciError> {
        let ring = self.fusion.ring();
        let index = ring.vertex_index(vertex).ok_or(FusionError::Inadmissible)?;
        let mut changed = self.clone();
        changed.symbols[index] = value;
        Ok(changed)
    }

    /// Applies a gauge change to the F- and R-symbols.
    ///
    /// # Errors
    ///
    /// The gauge must belong to the same ring. Reports overflow.
    pub fn transform(&self, gauge: &Gauge<S>) -> Result<Self, FibonacciError> {
        let fusion = self.fusion.transform(gauge)?;
        let mut symbols = Vec::with_capacity(self.symbols.len());
        for (&[a, b, c], value) in fusion.ring().vertices().iter().zip(&self.symbols) {
            let (Some(old), Some(new)) = (gauge.factor([a, b, c]), gauge.factor([b, a, c])) else {
                return Err(FusionError::Inadmissible.into());
            };
            symbols.push(value.try_mul(&new.try_div(old)?)?);
        }
        Ok(Self { fusion, symbols })
    }

    /// Replaces every crossing by the opposite one, `R^{ab}_c ↦ 1 / R^{ba}_c`.
    ///
    /// # Errors
    ///
    /// The R-symbols must be nonzero. Reports overflow.
    pub fn reversed(&self) -> Result<Self, FibonacciError> {
        let mut symbols = Vec::with_capacity(self.symbols.len());
        for &[a, b, c] in self.fusion.ring().vertices() {
            let value = self.symbol([b, a, c]).ok_or(FusionError::Inadmissible)?;
            symbols.push(value.try_inverse()?);
        }
        Ok(Self {
            fusion: self.fusion.clone(),
            symbols,
        })
    }

    /// Returns whether `R^{ab}_c R^{ba}_c = 1` at every vertex.
    ///
    /// # Errors
    ///
    /// Reports overflow.
    pub fn is_symmetric(&self) -> Result<bool, FibonacciError> {
        for &[a, b, c] in self.fusion.ring().vertices() {
            let (Some(x), Some(y)) = (self.symbol([a, b, c]), self.symbol([b, a, c])) else {
                return Err(FusionError::Inadmissible.into());
            };
            if !x.try_mul(y)?.is_one() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Evaluates every scalar hexagon.
    ///
    /// # Errors
    ///
    /// Overflow makes the verification inconclusive.
    #[rustfmt::skip]
    pub fn verify(&self) -> Result<HexagonReport, FibonacciError> {
        let ring = self.fusion.ring();
        let vertices = ring.vertices().iter().zip(&self.symbols);
        let vanishing: Vec<Vertex> = vertices
            .filter(|(_, value)| value.is_zero())
            .map(|(&vertex, _)| vertex)
            .collect();
        let mut unitary = true;
        for value in &self.symbols {
            unitary &= value.try_mul(&value.try_conjugate()?)?.is_one();
        }
        // R^{ab}_c for the first family and 1 / R^{ba}_c for the second.
        let mut crossings = vec![(false, self.clone())];
        if vanishing.is_empty() {
            crossings.push((true, self.reversed()?));
        }

        let mut per_family = 0;
        let mut failures = Vec::new();
        for (inverse, braid) in &crossings {
            per_family = 0;
            for &[a, c, x] in ring.vertices() {
                for b in 0..ring.rank() {
                    for &d in ring.fuse(x, b) {
                        for &y in ring.fuse(b, c) {
                            if ring.admits([a, y, d]) {
                                per_family += 1;
                                let cell = Hexagon { inverse: *inverse, a, b, c, d, x, y };
                                if !braid.hexagon_holds(cell)? {
                                    failures.push(cell);
                                }
                            }
                        }
                    }
                }
            }
        }
        failures.sort_unstable();
        Ok(HexagonReport { equations: 2 * per_family, failures, vanishing, unitary })
    }

    #[rustfmt::skip]
    fn hexagon_holds(&self, cell: Hexagon) -> Result<bool, FibonacciError> {
        let Hexagon { a, b, c, d, x, y, .. } = cell;
        let f_symbol = |m| self.fusion.symbol(m).ok_or(FusionError::Inadmissible);
        let r_symbol = |v| self.symbol(v).ok_or(FusionError::Inadmissible);
        let steps = r_symbol([a, c, x])?
            .try_mul(f_symbol(Move { a, b: c, c: b, d, e: x, f: y })?)?
            .try_mul(r_symbol([b, c, y])?)?;
        let mut product = S::zero();
        for &f in self.fusion.ring().fuse(a, b) {
            if !self.fusion.ring().admits([f, c, d]) {
                continue;
            }
            let term = f_symbol(Move { a: c, b: a, c: b, d, e: x, f })?
                .try_mul(r_symbol([f, c, d])?)?
                .try_mul(f_symbol(Move { a, b, c, d, e: f, f: y })?)?;
            product = product.try_add(&term)?;
        }
        Ok(steps == product)
    }
}

/// Returns the braided normal form with fifth root `z`.
///
/// The F-table is [`family`]`(z + 1/z)`. The braiding is `R^{ττ}_1 = z²` and
/// `R^{ττ}_τ = -z`, with every other R-symbol equal to one. Returns `None`
/// unless `1 + z + z² + z³ + z⁴ = 0`.
///
/// # Errors
///
/// Reports overflow.
pub fn braided_family<S: Scalar>(z: &S) -> Result<Option<BraidedSystem<S>>, FibonacciError> {
    let mut sum = S::one();
    for _ in 0..4 {
        sum = sum.try_mul(z)?.try_add(&S::one())?;
    }
    if !sum.is_zero() {
        return Ok(None);
    }
    let a = z.try_add(&z.try_pow(4)?)?;
    let fusion = family(&a)?.ok_or(FibonacciError::InconsistentFusion)?;
    let square = z.try_mul(z)?;
    BraidedSystem::new(fusion, |vertex| match vertex {
        [TAU, TAU, 0] => square.clone(),
        [TAU, TAU, _] => z.negated(),
        _ => S::one(),
    })
    .map(Some)
}

/// Returns the braided system with `z = ζ^k`, or `None` if five divides `k`.
///
/// Residues 1 and 4 have Fibonacci fusion. Residues 2 and 3 have Yang–Lee
/// fusion. Residues `k` and `-k` are mirror images.
pub fn braided(k: i64) -> Option<BraidedSystem<Pentagonal>> {
    braided_family(&Pentagonal::root(k)).expect("roots of unity have small coordinates")
}

/// The gauge class of a consistent braiding, with a gauge to its normal form.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BraidedClassification<S: Scalar> {
    /// The primitive fifth root of unity `z = -R^{ττ}_τ`.
    pub root: S,
    /// A gauge taking the input to [`braided_family`]`(root)`.
    pub gauge: Gauge<S>,
}

impl<S: Scalar> BraidedClassification<S> {
    /// Checks the root and the gauge against the original F- and R-symbols.
    ///
    /// # Errors
    ///
    /// Reports overflow or data on another fusion ring.
    pub fn verify(&self, system: &BraidedSystem<S>) -> Result<bool, FibonacciError> {
        let Some(normal) = braided_family(&self.root)? else {
            return Ok(false);
        };
        Ok(system.transform(&self.gauge)? == normal)
    }
}

/// Verifies a braiding on the Fibonacci fusion rules and finds its gauge class.
///
/// Two consistent braided systems over a field are gauge equivalent if and
/// only if their values of `R^{ττ}_τ` agree.
///
/// # Errors
///
/// Requires the Fibonacci fusion rules, every pentagon and every hexagon.
/// Overflow makes the answer inconclusive.
pub fn classify_braided<S: Scalar>(
    system: &BraidedSystem<S>,
) -> Result<BraidedClassification<S>, FibonacciError> {
    let Classification { gauge, .. } = classify(system.fusion())?;
    if !system.verify()?.is_consistent() {
        return Err(FibonacciError::InconsistentBraiding);
    }
    let crossing = system.symbol([TAU, TAU, TAU]);
    let answer = BraidedClassification {
        root: crossing.ok_or(FusionError::Inadmissible)?.negated(),
        gauge,
    };
    assert!(
        answer.verify(system)?,
        "the hexagons determine the braiding in the normal form"
    );
    Ok(answer)
}
