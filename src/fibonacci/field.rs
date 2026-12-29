//! The three exact fields used by the Fibonacci systems.
//!
//! Each is a quadratic extension of a smaller field. One implementation of
//! `K[x] / (x² - trace·x + norm)` provides all of them.
//!
//! | Type | Adjoins | To | Contains |
//! |---|---|---|---|
//! | [`Golden`] | `φ = (1 + √5)/2` | the rationals | both F-tables |
//! | [`Pentagonal`] | `ζ = exp(2πi/5)` | [`Golden`] | all four braidings |
//! | [`Radical`] | `√(1/φ)` | [`Golden`] | the unitary F-table |
//!
//! Coordinates are 128-bit rationals. Checked operations return the exact
//! value or an error. For a nonreal extension use [`Scalar::try_conjugate`]
//! when the conjugate might exceed 128-bit coordinates.

use std::fmt;
use std::hash::Hash;

use crate::fusion::scalar::{Rational, Scalar, ScalarError};

/// An irreducible polynomial `x² - TRACE·x + NORM` with a chosen complex root.
pub trait Quadratic: Copy + fmt::Debug + Eq + Hash {
    /// The field of coefficients. It must be a subfield of the reals.
    type Base: Scalar + Copy + Hash;
    /// The sum of the two roots.
    const TRACE: Self::Base;
    /// The product of the two roots.
    const NORM: Self::Base;
    /// Whether the chosen root is real. Otherwise conjugation exchanges the roots.
    const REAL: bool;
    /// The printed name of the root.
    const NAME: &'static str;
}

/// The number `constant + coefficient·x` with `x` the root chosen by `M`.
///
/// The polynomial is irreducible, so the two coordinates are unique and
/// derived equality is equality of numbers.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Extension<M: Quadratic> {
    constant: M::Base,
    coefficient: M::Base,
}

impl<M: Quadratic> Extension<M> {
    /// Constructs `constant + coefficient·x`.
    pub const fn new(constant: M::Base, coefficient: M::Base) -> Self {
        Self {
            constant,
            coefficient,
        }
    }

    /// Embeds an element of the smaller field.
    pub fn embed(value: M::Base) -> Self {
        Self::new(value, M::Base::zero())
    }

    /// Returns `(c, d)` for the value `c + d·x`.
    pub const fn coordinates(&self) -> (M::Base, M::Base) {
        (self.constant, self.coefficient)
    }

    /// Exchanges the two roots of the defining polynomial.
    ///
    /// This is the nontrivial field automorphism that fixes the smaller field.
    ///
    /// # Errors
    ///
    /// Reports overflow.
    pub fn exchange(&self) -> Result<Self, ScalarError> {
        let shift = self.coefficient.try_mul(&M::TRACE)?;
        Ok(Self::new(
            self.constant.try_add(&shift)?,
            self.coefficient.negated(),
        ))
    }

    /// The product of the value and its image under [`Self::exchange`].
    ///
    /// # Errors
    ///
    /// Reports overflow.
    pub fn relative_norm(&self) -> Result<M::Base, ScalarError> {
        let (c, d) = self.coordinates();
        let cross = c.try_mul(&d)?.try_mul(&M::TRACE)?;
        let square = d.try_mul(&d)?.try_mul(&M::NORM)?;
        c.try_mul(&c)?.try_add(&cross)?.try_add(&square)
    }

    /// Returns `2c + TRACE·d`, the sum of the value and its other image.
    fn relative_trace(&self) -> Result<M::Base, ScalarError> {
        let twice = self.constant.try_add(&self.constant)?;
        twice.try_add(&self.coefficient.try_mul(&M::TRACE)?)
    }
}

impl<M: Quadratic> Scalar for Extension<M> {
    fn zero() -> Self {
        Self::embed(M::Base::zero())
    }

    fn one() -> Self {
        Self::embed(M::Base::one())
    }

    fn try_add(&self, rhs: &Self) -> Result<Self, ScalarError> {
        Ok(Self {
            constant: self.constant.try_add(&rhs.constant)?,
            coefficient: self.coefficient.try_add(&rhs.coefficient)?,
        })
    }

    fn try_mul(&self, rhs: &Self) -> Result<Self, ScalarError> {
        let (a, b) = self.coordinates();
        let (c, d) = rhs.coordinates();
        if b.is_zero() && d.is_zero() {
            return Ok(Self::embed(a.try_mul(&c)?));
        }
        // x² = TRACE·x - NORM.
        let square = b.try_mul(&d)?;
        let cross = a.try_mul(&d)?.try_add(&b.try_mul(&c)?)?;
        Ok(Self {
            constant: a
                .try_mul(&c)?
                .try_add(&square.try_mul(&M::NORM)?.negated())?,
            coefficient: cross.try_add(&square.try_mul(&M::TRACE)?)?,
        })
    }

    fn negated(&self) -> Self {
        Self::new(self.constant.negated(), self.coefficient.negated())
    }

    fn try_inverse(&self) -> Result<Self, ScalarError> {
        // The norm of a nonzero element is nonzero, so zero alone is refused.
        let scale = self.relative_norm()?.try_inverse()?;
        let other = self.exchange()?;
        Ok(Self {
            constant: other.constant.try_mul(&scale)?,
            coefficient: other.coefficient.try_mul(&scale)?,
        })
    }

    /// Complex conjugation.
    ///
    /// # Panics
    ///
    /// Panics if the conjugate of a nonreal number exceeds 128-bit coordinates.
    fn conjugate(&self) -> Self {
        self.try_conjugate()
            .expect("the conjugate is representable")
    }

    fn try_conjugate(&self) -> Result<Self, ScalarError> {
        if M::REAL { Ok(*self) } else { self.exchange() }
    }

    /// Finds a root exactly when one exists in this field.
    ///
    /// Write the value as `(A + B√δ)/2` and a root as `(C + D√δ)/2`, with
    /// `δ = TRACE² - 4·NORM`. Then `CD = B` and `C² = A + 2m`, where `m` is a
    /// square root of the relative norm. Both signs of `m` are tried.
    fn square_root(&self) -> Result<Option<Self>, ScalarError> {
        if self.is_zero() {
            return Ok(Some(*self));
        }
        let Some(norm_root) = self.relative_norm()?.square_root()? else {
            return Ok(None);
        };
        let two = M::Base::one().try_add(&M::Base::one())?;
        let half = two.try_inverse()?;
        let trace = self.relative_trace()?;
        for m in [norm_root, norm_root.negated()] {
            let Some(c) = trace.try_add(&m.try_mul(&two)?)?.square_root()? else {
                continue;
            };
            let d = if c.is_zero() {
                let minus_four = two.try_mul(&two)?.negated();
                let discriminant = M::TRACE
                    .try_mul(&M::TRACE)?
                    .try_add(&M::NORM.try_mul(&minus_four)?)?;
                trace.try_mul(&two)?.try_div(&discriminant)?.square_root()?
            } else {
                Some(self.coefficient.try_div(&c)?)
            };
            if let Some(d) = d {
                let shift = d.try_mul(&M::TRACE)?.negated();
                let root = Self::new(c.try_add(&shift)?.try_mul(&half)?, d);
                if root.try_mul(&root)? == *self {
                    return Ok(Some(root));
                }
            }
        }
        Ok(None)
    }
}

impl<M: Quadratic> fmt::Display for Extension<M> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.coefficient.is_zero() {
            return self.constant.fmt(f);
        }
        let mut factor = self.coefficient.to_string();
        let minus = !factor.contains(' ') && factor.starts_with('-');
        if minus {
            factor.remove(0);
        }
        if factor.contains(' ') {
            factor = format!("({factor})");
        }
        match (self.constant.is_zero(), minus) {
            (true, false) => {}
            (true, true) => f.write_str("-")?,
            (false, false) => write!(f, "{} + ", self.constant)?,
            (false, true) => write!(f, "{} - ", self.constant)?,
        }
        if factor != "1" {
            write!(f, "{factor}·")?;
        }
        f.write_str(M::NAME)
    }
}

/// The polynomial `x² - x - 1` with root `φ = (1 + √5)/2`.
///
/// It is irreducible because √5 is irrational.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GoldenRatio;

impl Quadratic for GoldenRatio {
    type Base = Rational;
    const TRACE: Rational = Rational::ONE;
    const NORM: Rational = Rational::integer(-1);
    const REAL: bool = true;
    const NAME: &'static str = "φ";
}

/// The polynomial `x² - x/φ + 1` with root `ζ = exp(2πi/5)`.
///
/// Its discriminant `1/φ² - 4` is negative, so it has no real root.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FifthRoot;

impl Quadratic for FifthRoot {
    type Base = Golden;
    const TRACE: Golden = Golden::INVERSE_PHI;
    const NORM: Golden = Golden::integer(1);
    const REAL: bool = false;
    const NAME: &'static str = "ζ";
}

/// The polynomial `x² - 1/φ` with its positive root.
///
/// The norm of `1/φ` is `-1`, which is not a square of a rational, so `1/φ`
/// has no square root in Q(√5).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GoldenRoot;

impl Quadratic for GoldenRoot {
    type Base = Golden;
    const TRACE: Golden = Golden::integer(0);
    const NORM: Golden = Golden::new(Rational::ONE, Rational::integer(-1));
    const REAL: bool = true;
    const NAME: &'static str = "√(1/φ)";
}

/// The real field Q(√5), with elements `c + dφ`.
pub type Golden = Extension<GoldenRatio>;
/// The cyclotomic field Q(ζ), with elements `c + dζ` over [`Golden`].
pub type Pentagonal = Extension<FifthRoot>;
/// The real field Q(√5, √(1/φ)), with elements `c + d√(1/φ)` over [`Golden`].
pub type Radical = Extension<GoldenRoot>;

impl Golden {
    /// The golden ratio `φ = (1 + √5)/2`.
    pub const PHI: Self = Self::new(Rational::ZERO, Rational::ONE);
    /// The number `1/φ = φ - 1`.
    pub const INVERSE_PHI: Self = Self::new(Rational::integer(-1), Rational::ONE);

    /// Constructs an integer.
    pub const fn integer(value: i64) -> Self {
        Self::new(Rational::integer(value), Rational::ZERO)
    }

    /// Returns the sign of the real value as `-1`, `0` or `1`.
    ///
    /// # Errors
    ///
    /// The relative norm must be representable.
    pub fn signum(&self) -> Result<i32, ScalarError> {
        // Twice the value is A + B√5. Its square dominates when A² > 5B²,
        // and A² - 5B² is four times the norm.
        let (a, b) = (self.relative_trace()?.signum(), self.coefficient.signum());
        if a * b >= 0 {
            return Ok(if a == 0 { b } else { a });
        }
        Ok(a * self.relative_norm()?.signum())
    }
}

impl Pentagonal {
    /// The root of unity `ζ = exp(2πi/5)`.
    pub const ZETA: Self = Self::new(Golden::integer(0), Golden::integer(1));

    /// Returns `ζ^k`.
    pub fn root(k: i64) -> Self {
        Self::ZETA
            .try_pow(k.rem_euclid(5))
            .expect("a root of unity has small coordinates")
    }

    /// Applies the field automorphism `ζ ↦ ζ^k`. Returns `None` if five divides `k`.
    ///
    /// Residues 2 and 3 also exchange `φ` and `1 - φ`.
    ///
    /// # Errors
    ///
    /// Reports overflow.
    pub fn automorphism(&self, k: i64) -> Result<Option<Self>, ScalarError> {
        let (mut c, mut d) = self.coordinates();
        match k.rem_euclid(5) {
            0 => return Ok(None),
            1 | 4 => {}
            _ => (c, d) = (c.exchange()?, d.exchange()?),
        }
        let moved = Self::embed(d).try_mul(&Self::root(k))?;
        Ok(Some(Self::embed(c).try_add(&moved)?))
    }

    /// Returns the `k` in `0..5` with `self = ζ^k`, if there is one.
    pub fn exponent(&self) -> Option<u8> {
        (0..5).find(|&k| *self == Self::root(k.into()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn golden(a: i64, b: i64, denominator: i128) -> Golden {
        let ratio = |x: i64| Rational::new(x.into(), denominator).unwrap();
        Golden::new(ratio(a), ratio(b))
    }

    fn small() -> impl Iterator<Item = Golden> + Clone {
        (-3..=3).flat_map(|a| (-3..=3).flat_map(move |b| [1, 2].map(|d| golden(a, b, d))))
    }

    /// Elements `c + d·x` with four small integer coordinates.
    fn tower<M: Quadratic<Base = Golden>>() -> Vec<Extension<M>> {
        let base: Vec<Golden> = (-1..=1)
            .flat_map(|a| (-1..=1).map(move |b| golden(a, b, 1)))
            .collect();
        base.iter()
            .flat_map(|&c| base.iter().map(move |&d| Extension::new(c, d)))
            .collect()
    }

    fn check_field<M: Quadratic>(sample: &[Extension<M>], nonsquare: Extension<M>) {
        assert_eq!(nonsquare.square_root(), Ok(None));
        let z = sample[sample.len() / 3];
        for x in sample {
            assert!(x.try_add(&x.negated()).unwrap().is_zero());
            assert_eq!(x.exchange().unwrap().exchange().unwrap(), *x);
            let square = x.try_mul(x).unwrap();
            let root = square.square_root().unwrap().expect("a square has a root");
            assert!(root == *x || root == x.negated(), "{square} gave {root}");
            let other = square.try_mul(&nonsquare).unwrap();
            assert_eq!(other.square_root().unwrap().is_some(), x.is_zero());
            if x.is_zero() {
                assert_eq!(x.try_inverse(), Err(ScalarError::DivisionByZero));
            } else {
                assert!(x.try_div(x).unwrap().is_one());
            }
            for y in sample {
                let product = x.try_mul(y).unwrap();
                assert_eq!(Ok(product), y.try_mul(x));
                assert_eq!(
                    product.exchange().unwrap(),
                    x.exchange()
                        .unwrap()
                        .try_mul(&y.exchange().unwrap())
                        .unwrap()
                );
                assert_eq!(
                    x.try_add(y).unwrap().try_mul(&z).unwrap(),
                    x.try_mul(&z)
                        .unwrap()
                        .try_add(&y.try_mul(&z).unwrap())
                        .unwrap()
                );
            }
        }
    }

    #[test]
    fn fields_satisfy_their_laws_and_find_every_square_root() {
        // Norm -1 forbids a root of φ. A root of 3 would generate another
        // quadratic field. The square class of 2 is absent from the towers.
        check_field(&small().collect::<Vec<_>>(), Golden::PHI);
        check_field(&small().collect::<Vec<_>>(), Golden::integer(3));
        check_field(&tower(), Pentagonal::embed(Golden::integer(2)));
        check_field(&tower(), Radical::embed(Golden::integer(2)));
        check_field(&tower(), Radical::embed(Golden::integer(-1)));
        let five = Golden::integer(5).square_root().unwrap().unwrap();
        assert_eq!(five, golden(-1, 2, 1));
    }

    #[test]
    fn defining_relations_hold() {
        let phi = Golden::PHI;
        assert_eq!(phi.try_mul(&phi), phi.try_add(&Golden::one()));
        assert_eq!(phi.try_inverse(), Ok(Golden::INVERSE_PHI));
        assert_eq!(phi.exchange(), Golden::one().try_add(&phi.negated()));

        let powers: Vec<Pentagonal> = (0..5).map(Pentagonal::root).collect();
        let sum = powers
            .iter()
            .try_fold(Pentagonal::zero(), |sum, x| sum.try_add(x));
        assert_eq!(sum, Ok(Pentagonal::zero()));
        assert_eq!(powers[4].try_mul(&Pentagonal::ZETA), Ok(Pentagonal::one()));
        assert_eq!(powers[2].conjugate(), powers[3]);
        for (k, power) in powers.iter().enumerate() {
            assert_eq!(power.exponent(), Some(k as u8));
        }
        assert_eq!(Pentagonal::one().negated().exponent(), None);

        let x = Radical::new(Golden::zero(), Golden::one());
        assert_eq!(x.try_mul(&x), Ok(Radical::embed(Golden::INVERSE_PHI)));
        assert_eq!(x.conjugate(), x);
        assert_eq!(Golden::INVERSE_PHI.square_root(), Ok(None));
    }

    #[test]
    fn automorphisms_compose_as_residues() {
        for x in tower::<FifthRoot>() {
            assert_eq!(x.automorphism(5), Ok(None));
            assert_eq!(x.automorphism(-1), Ok(Some(x.conjugate())));
            for j in 1..5 {
                let moved = x.automorphism(j).unwrap().unwrap();
                for k in 1..5 {
                    assert_eq!(moved.automorphism(k), x.automorphism(j * k));
                }
                let square = x.try_mul(&x).unwrap().automorphism(j).unwrap().unwrap();
                assert_eq!(moved.try_mul(&moved), Ok(square));
            }
        }
    }

    #[test]
    fn signs_agree_with_well_separated_real_values() {
        for x in small() {
            let (a, b) = x.coordinates();
            let real = |q: Rational| q.numerator() as f64 / q.denominator() as f64;
            let value = real(a) + real(b) * (1.0 + 5_f64.sqrt()) / 2.0;
            let expected = if value.abs() < 1e-9 {
                0
            } else {
                value.signum() as i32
            };
            assert_eq!(x.signum(), Ok(expected), "{x}");
        }
        // Consecutive Fibonacci ratios bracket φ closely.
        assert_eq!(golden(-514_229, 317_811, 1).signum(), Ok(-1));
        assert_eq!(golden(-317_811, 196_418, 1).signum(), Ok(1));
    }

    #[test]
    fn overflow_and_display() {
        let huge = Golden::new(Rational::new(i128::MAX, 1).unwrap(), Rational::ONE);
        assert_eq!(huge.try_mul(&huge), Err(ScalarError::Overflow));
        assert_eq!(huge.signum(), Err(ScalarError::Overflow));
        for (value, text) in [
            (golden(0, 0, 1), "0"),
            (golden(0, 1, 1), "φ"),
            (golden(1, -1, 1), "1 - φ"),
            (golden(-1, 3, 2), "-1/2 + 3/2·φ"),
        ] {
            assert_eq!(value.to_string(), text);
        }
        assert_eq!(Pentagonal::root(2).to_string(), "-1 + (-1 + φ)·ζ");
        assert_eq!(Pentagonal::ZETA.negated().to_string(), "-ζ");
    }
}
