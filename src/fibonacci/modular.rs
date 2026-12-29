//! Twists, link numbers and the torus relations of a braided system.
//!
//! Given quantum dimensions `d`, the twist of `a` is `θ_a = Σ_c d_c R^{aa}_c / d_a`
//! and the unnormalised link matrix is `S_{ab} = Σ_c d_c R^{ab}_c R^{ba}_c`. With
//! `D² = Σ d_a²` and `p± = Σ d_a² θ_a^{±1}`, a modular system satisfies
//!
//! ```text
//! S² = D² C,    (S T)³ = p₊ S²,    p₊ p₋ = D²,    Σ_x S_{ax} S_{bx} S_{c̄x} / S_{1x} = D² N_{ab}^c
//! ```
//!
//! where `T` is the diagonal matrix of twists and `C` exchanges duals. No root
//! of `D²` is taken. This leaves the central charge determined modulo four.

use std::sync::Arc;

use crate::fusion::{FusionError, FusionRing, Rational, Scalar};

use super::{BraidedSystem, FibonacciError, Pentagonal, TAU};

/// Quantum dimensions, twists and link numbers.
#[derive(Clone, Debug)]
pub struct ModularData<S> {
    ring: Arc<FusionRing>,
    dimensions: Vec<S>,
    twists: Vec<S>,
    links: Vec<Vec<S>>,
}

/// Which torus relations hold.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModularReport {
    /// `R^{ab}_c R^{ba}_c θ_a θ_b = θ_c` at every vertex.
    pub balanced: bool,
    /// `S² = D² C` with `D²` nonzero.
    pub nondegenerate: bool,
    /// `(S T)³ = p₊ S²` and `p₊ p₋ = D²`.
    pub torus: bool,
    /// The Verlinde sum returns every fusion multiplicity.
    pub verlinde: bool,
}

impl ModularReport {
    /// Returns whether every relation holds.
    pub fn is_modular(&self) -> bool {
        self.balanced && self.nondegenerate && self.torus && self.verlinde
    }
}

impl<S: Scalar> ModularData<S> {
    /// Computes twists and link numbers for the chosen quantum dimensions.
    ///
    /// # Errors
    ///
    /// Requires one nonzero dimension for each label, multiplicative under
    /// fusion. Reports overflow. The braiding itself is not verified here.
    pub fn new(system: &BraidedSystem<S>, dimensions: Vec<S>) -> Result<Self, FibonacciError> {
        let ring = Arc::clone(system.fusion().ring());
        let rank = ring.rank();
        if dimensions.len() != rank {
            return Err(FusionError::WrongLength {
                expected: rank,
                actual: dimensions.len(),
            }
            .into());
        }
        let r_symbol = |v| system.symbol(v).ok_or(FusionError::Inadmissible);
        let mut twists = Vec::with_capacity(rank);
        let mut links = Vec::with_capacity(rank);
        for a in 0..rank {
            let mut row = Vec::with_capacity(rank);
            for b in 0..rank {
                let (mut size, mut link) = (S::zero(), S::zero());
                for &c in ring.fuse(a, b) {
                    size = size.try_add(&dimensions[c])?;
                    let passage = r_symbol([a, b, c])?.try_mul(r_symbol([b, a, c])?)?;
                    link = link.try_add(&passage.try_mul(&dimensions[c])?)?;
                }
                if dimensions[a].is_zero() || size != dimensions[a].try_mul(&dimensions[b])? {
                    return Err(FibonacciError::InvalidDimension { label: a });
                }
                row.push(link);
            }
            links.push(row);
            let mut curl = S::zero();
            for &c in ring.fuse(a, a) {
                curl = curl.try_add(&r_symbol([a, a, c])?.try_mul(&dimensions[c])?)?;
            }
            twists.push(curl.try_div(&dimensions[a])?);
        }
        Ok(Self {
            ring,
            dimensions,
            twists,
            links,
        })
    }

    /// Uses `d_τ = 1/a` for a braided system on the Fibonacci fusion rules.
    ///
    /// # Errors
    ///
    /// As for [`Self::new`]. The invariant `a` must be a root of `a² + a = 1`.
    pub fn fibonacci(system: &BraidedSystem<S>) -> Result<Self, FibonacciError> {
        if !crate::fusion::ring::same_ring(system.fusion().ring(), &super::ring()) {
            return Err(FusionError::RingMismatch.into());
        }
        let entry = system.fusion().indicator_scalar(TAU)?;
        let entry = entry.ok_or(FusionError::NoDual { label: TAU })?;
        Self::new(system, vec![S::one(), entry.try_inverse()?])
    }

    /// Returns the quantum dimensions.
    pub fn dimensions(&self) -> &[S] {
        &self.dimensions
    }

    /// Returns the twists.
    pub fn twists(&self) -> &[S] {
        &self.twists
    }

    /// Returns the unnormalised link matrix.
    pub fn links(&self) -> &[Vec<S>] {
        &self.links
    }

    /// Returns `D² = Σ d_a²`.
    ///
    /// # Errors
    ///
    /// Reports overflow.
    pub fn total(&self) -> Result<S, FibonacciError> {
        let mut total = S::zero();
        for d in &self.dimensions {
            total = total.try_add(&d.try_mul(d)?)?;
        }
        Ok(total)
    }

    /// Returns the Gauss sums `[p₊, p₋]`.
    ///
    /// # Errors
    ///
    /// Reports overflow or a zero twist.
    pub fn gauss_sums(&self) -> Result<[S; 2], FibonacciError> {
        let mut sums = [S::zero(), S::zero()];
        for (d, twist) in self.dimensions.iter().zip(&self.twists) {
            let square = d.try_mul(d)?;
            for (sum, twist) in sums.iter_mut().zip([twist.clone(), twist.try_inverse()?]) {
                *sum = sum.try_add(&square.try_mul(&twist)?)?;
            }
        }
        Ok(sums)
    }

    /// Returns `Σ_x S_{ax} S_{bx} S_{c̄x} / S_{1x}`.
    ///
    /// For a modular system this is `D²` times the multiplicity of `c` in `a b`.
    ///
    /// # Errors
    ///
    /// Every link number with the unit must be nonzero. Reports overflow.
    ///
    /// # Panics
    ///
    /// Panics if a label is out of bounds.
    pub fn verlinde_sum(&self, a: usize, b: usize, c: usize) -> Result<S, FibonacciError> {
        let mut sum = S::zero();
        let conjugate = self.ring.dual(c);
        for x in 0..self.ring.rank() {
            if self.links[0][x].is_zero() {
                return Err(FibonacciError::SingularLink { label: x });
            }
            let term = self.links[a][x]
                .try_mul(&self.links[b][x])?
                .try_mul(&self.links[conjugate][x])?
                .try_div(&self.links[0][x])?;
            sum = sum.try_add(&term)?;
        }
        Ok(sum)
    }

    /// Check the quantities used for framing and closure, including all links.
    /// Comparing derived data allows changes of vertex basis.
    pub(super) fn check_source(&self, system: &BraidedSystem<S>) -> Result<(), FibonacciError> {
        if !crate::fusion::ring::same_ring(system.fusion().ring(), &self.ring) {
            return Err(FusionError::RingMismatch.into());
        }
        let derived = Self::new(system, self.dimensions.clone())?;
        if self.twists != derived.twists || self.links != derived.links {
            return Err(FibonacciError::ModularMismatch);
        }
        Ok(())
    }

    /// Evaluates every relation in the module header.
    ///
    /// # Errors
    ///
    /// The R-symbols must belong to the system that produced this data, as is
    /// always the case for the argument of [`Self::new`]. Reports overflow.
    pub fn verify(&self, system: &BraidedSystem<S>) -> Result<ModularReport, FibonacciError> {
        let rank = self.ring.rank();
        self.check_source(system)?;
        let mut balanced = true;
        for &[a, b, c] in self.ring.vertices() {
            let r_symbol = |v| system.symbol(v).ok_or(FusionError::Inadmissible);
            let passage = r_symbol([a, b, c])?.try_mul(r_symbol([b, a, c])?)?;
            let both = self.twists[a].try_mul(&self.twists[b])?;
            balanced &= passage.try_mul(&both)? == self.twists[c];
        }

        let total = self.total()?;
        let square = multiply(&self.links, &self.links)?;
        let mut nondegenerate = !total.is_zero();
        for (a, row) in square.iter().enumerate() {
            for (b, value) in row.iter().enumerate() {
                let expected = b == self.ring.dual(a);
                nondegenerate &= *value == if expected { total.clone() } else { S::zero() };
            }
        }

        let mut turn = self.links.clone();
        for row in &mut turn {
            for (value, twist) in row.iter_mut().zip(&self.twists) {
                *value = value.try_mul(twist)?;
            }
        }
        let cube = multiply(&multiply(&turn, &turn)?, &turn)?;
        let [plus, minus] = self.gauss_sums()?;
        let mut torus = plus.try_mul(&minus)? == total;
        for (left, right) in cube.iter().flatten().zip(square.iter().flatten()) {
            torus &= *left == plus.try_mul(right)?;
        }

        let mut verlinde = !total.is_zero() && self.links[0].iter().all(|x| !x.is_zero());
        for code in 0..if verlinde { rank.pow(3) } else { 0 } {
            let [a, b, c] = [code / rank / rank, code / rank % rank, code % rank];
            let expected = if self.ring.admits([a, b, c]) {
                total.clone()
            } else {
                S::zero()
            };
            verlinde &= self.verlinde_sum(a, b, c)? == expected;
        }
        Ok(ModularReport {
            balanced,
            nondegenerate,
            torus,
            verlinde,
        })
    }
}

impl ModularData<Pentagonal> {
    /// Returns `h` in `0..1` with twist `exp(2πih)`, if it is a multiple of 1/5.
    ///
    /// # Panics
    ///
    /// Panics if the label is out of bounds.
    pub fn spin(&self, label: usize) -> Option<Rational> {
        let numerator = self.twists[label].exponent()?;
        Rational::new(numerator.into(), 5).ok()
    }

    /// Returns `c` in `0..4` with `p₊ / p₋ = exp(2πic/4)`, if it is a tenth root.
    ///
    /// This is the chiral central charge modulo four. Its value modulo eight
    /// also depends on the sign chosen for the root of `D²`.
    ///
    /// # Errors
    ///
    /// Both Gauss sums must be nonzero. Reports overflow.
    pub fn central_charge(&self) -> Result<Option<Rational>, FibonacciError> {
        let [plus, minus] = self.gauss_sums()?;
        let phase = plus.try_div(&minus)?;
        let tenths = match (phase.exponent(), phase.negated().exponent()) {
            (Some(k), _) => 2 * i128::from(k),
            (None, Some(k)) => (2 * i128::from(k) + 5) % 10,
            (None, None) => return Ok(None),
        };
        Ok(Some(Rational::new(4 * tenths, 10)?))
    }
}

fn multiply<S: Scalar>(left: &[Vec<S>], right: &[Vec<S>]) -> Result<Vec<Vec<S>>, FibonacciError> {
    let mut product = vec![vec![S::zero(); right.len()]; left.len()];
    for (target, row) in product.iter_mut().zip(left) {
        for (factor, source) in row.iter().zip(right) {
            for (value, other) in target.iter_mut().zip(source) {
                *value = value.try_add(&factor.try_mul(other)?)?;
            }
        }
    }
    Ok(product)
}
