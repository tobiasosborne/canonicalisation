//! Exact scalars in the rationals, in Q(√2) and in their extensions by `i`.
//!
//! Numerators and denominators are machine integers. Every operation either
//! returns the exact reduced result or reports [`ScalarError::Overflow`].
//! Nothing is rounded. An overflow is inconclusive and never a mathematical
//! verdict.

use std::fmt;

/// An exact scalar operation without a representable result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarError {
    /// An intermediate value exceeds the machine integers. The result is unknown.
    Overflow,
    /// Zero has no inverse.
    DivisionByZero,
}

impl fmt::Display for ScalarError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overflow => f.write_str("exact scalar exceeds 128-bit integers"),
            Self::DivisionByZero => f.write_str("division by zero"),
        }
    }
}

impl std::error::Error for ScalarError {}

/// Exact arithmetic in a field with a fixed embedding into the complex numbers.
///
/// Equality must be equality of field elements. The fusion and gauge code is
/// generic over this trait, so a larger field needs only an implementation.
pub trait Scalar: Clone + fmt::Debug + fmt::Display + Eq {
    /// The additive identity.
    fn zero() -> Self;
    /// The multiplicative identity.
    fn one() -> Self;
    /// The exact sum.
    fn try_add(&self, rhs: &Self) -> Result<Self, ScalarError>;
    /// The exact product.
    fn try_mul(&self, rhs: &Self) -> Result<Self, ScalarError>;
    /// The exact negative.
    fn negated(&self) -> Self;
    /// The multiplicative inverse, or an error at zero.
    fn try_inverse(&self) -> Result<Self, ScalarError>;
    /// Complex conjugation in the fixed embedding. This low-level convenience
    /// method may panic in extensions whose coordinates can grow on conjugation.
    /// Use [`Self::try_conjugate`] in checked calculations.
    fn conjugate(&self) -> Self;
    /// Checked complex conjugation. Override for extensions where coordinates
    /// may grow, including a non-real root with a nonzero trace.
    fn try_conjugate(&self) -> Result<Self, ScalarError> {
        Ok(self.conjugate())
    }
    /// A square root in this field, or `None` when the field contains none.
    ///
    /// The choice between the two roots must be deterministic.
    fn square_root(&self) -> Result<Option<Self>, ScalarError>;

    /// Returns whether this is the additive identity.
    fn is_zero(&self) -> bool {
        *self == Self::zero()
    }

    /// Returns whether this is the multiplicative identity.
    fn is_one(&self) -> bool {
        *self == Self::one()
    }

    /// The exact quotient, or an error when `rhs` is zero.
    fn try_div(&self, rhs: &Self) -> Result<Self, ScalarError> {
        self.try_mul(&rhs.try_inverse()?)
    }

    /// An integral power. Negative powers require a nonzero base.
    fn try_pow(&self, exponent: i64) -> Result<Self, ScalarError> {
        let mut base = if exponent < 0 {
            self.try_inverse()?
        } else {
            self.clone()
        };
        let mut remaining = exponent.unsigned_abs();
        let mut power = Self::one();
        while remaining != 0 {
            if remaining & 1 == 1 {
                power = power.try_mul(&base)?;
            }
            remaining >>= 1;
            if remaining != 0 {
                base = base.try_mul(&base)?;
            }
        }
        Ok(power)
    }
}

/// A reduced rational number.
///
/// The denominator is positive and coprime to the numerator. `i128::MIN` is
/// excluded so that negation is total.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Rational {
    numerator: i128,
    denominator: i128,
}

impl Rational {
    /// Zero.
    pub const ZERO: Self = Self::integer(0);
    /// One.
    pub const ONE: Self = Self::integer(1);

    /// Constructs an integer.
    pub const fn integer(value: i64) -> Self {
        Self {
            numerator: value as i128,
            denominator: 1,
        }
    }

    /// Constructs and reduces a quotient of integers.
    ///
    /// # Errors
    ///
    /// The denominator must be nonzero. The reduced form must exclude `i128::MIN`.
    pub fn new(numerator: i128, denominator: i128) -> Result<Self, ScalarError> {
        if denominator == 0 {
            return Err(ScalarError::DivisionByZero);
        }
        let divisor = gcd(numerator.unsigned_abs(), denominator.unsigned_abs());
        let magnitude = |value: i128| {
            i128::try_from(value.unsigned_abs() / divisor).map_err(|_| ScalarError::Overflow)
        };
        let reduced = magnitude(numerator)?;
        Ok(Self {
            numerator: if (numerator < 0) == (denominator < 0) {
                reduced
            } else {
                -reduced
            },
            denominator: magnitude(denominator)?,
        })
    }

    /// Returns the numerator of the reduced form.
    pub const fn numerator(&self) -> i128 {
        self.numerator
    }

    /// Returns the positive denominator of the reduced form.
    pub const fn denominator(&self) -> i128 {
        self.denominator
    }

    /// Returns `-1`, `0` or `1`.
    pub const fn signum(&self) -> i32 {
        self.numerator.signum() as i32
    }
}

/// Euclid's algorithm. The result is zero only when both inputs are zero.
fn gcd(mut a: u128, mut b: u128) -> u128 {
    if a == 1 || b == 1 {
        return 1;
    }
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn product(a: i128, b: i128) -> Result<i128, ScalarError> {
    a.checked_mul(b)
        .filter(|&value| value != i128::MIN)
        .ok_or(ScalarError::Overflow)
}

impl Scalar for Rational {
    fn zero() -> Self {
        Self::ZERO
    }

    fn one() -> Self {
        Self::ONE
    }

    fn try_add(&self, rhs: &Self) -> Result<Self, ScalarError> {
        if self.numerator == 0 {
            return Ok(*rhs);
        }
        if rhs.numerator == 0 {
            return Ok(*self);
        }
        // Divide out the common denominator first to keep the terms small.
        let common = gcd(
            self.denominator.unsigned_abs(),
            rhs.denominator.unsigned_abs(),
        ) as i128;
        let left = product(self.numerator, rhs.denominator / common)?;
        let right = product(rhs.numerator, self.denominator / common)?;
        let numerator = left.checked_add(right).ok_or(ScalarError::Overflow)?;
        if numerator == 0 {
            return Ok(Self::ZERO);
        }
        let shared = gcd(numerator.unsigned_abs(), common.unsigned_abs()) as i128;
        let numerator = numerator / shared;
        if numerator == i128::MIN {
            return Err(ScalarError::Overflow);
        }
        Ok(Self {
            numerator,
            denominator: product(self.denominator / common, rhs.denominator / shared)?,
        })
    }

    fn try_mul(&self, rhs: &Self) -> Result<Self, ScalarError> {
        if self.numerator == 0 || rhs.numerator == 0 {
            return Ok(Self::ZERO);
        }
        // Cross-cancelling leaves two coprime products, so this fails only
        // when the reduced answer itself is too large.
        let p = gcd(
            self.numerator.unsigned_abs(),
            rhs.denominator.unsigned_abs(),
        ) as i128;
        let q = gcd(
            rhs.numerator.unsigned_abs(),
            self.denominator.unsigned_abs(),
        ) as i128;
        Ok(Self {
            numerator: product(self.numerator / p, rhs.numerator / q)?,
            denominator: product(self.denominator / q, rhs.denominator / p)?,
        })
    }

    fn negated(&self) -> Self {
        Self {
            numerator: -self.numerator,
            denominator: self.denominator,
        }
    }

    fn try_inverse(&self) -> Result<Self, ScalarError> {
        if self.numerator == 0 {
            return Err(ScalarError::DivisionByZero);
        }
        Ok(Self {
            numerator: self.numerator.signum() * self.denominator,
            denominator: self.numerator.abs(),
        })
    }

    fn conjugate(&self) -> Self {
        *self
    }

    /// Returns the nonnegative root.
    fn square_root(&self) -> Result<Option<Self>, ScalarError> {
        // A reduced fraction is a square exactly when both of its parts are.
        if self.numerator < 0 {
            return Ok(None);
        }
        let numerator = self.numerator.isqrt();
        let denominator = self.denominator.isqrt();
        let exact = numerator * numerator == self.numerator
            && denominator * denominator == self.denominator;
        Ok(exact.then_some(Self {
            numerator,
            denominator,
        }))
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.numerator)?;
        if self.denominator != 1 {
            write!(f, "/{}", self.denominator)?;
        }
        Ok(())
    }
}

/// The number `rational + radical * √2`, with √2 the positive real root.
///
/// The two coordinates are unique because √2 is irrational, so derived
/// equality is equality of real numbers.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Surd {
    rational: Rational,
    radical: Rational,
}

impl Surd {
    /// The positive square root of two.
    pub const SQRT_2: Self = Self::new(Rational::ZERO, Rational::ONE);

    /// Constructs `rational + radical * √2`.
    pub const fn new(rational: Rational, radical: Rational) -> Self {
        Self { rational, radical }
    }

    /// Constructs an integer.
    pub const fn integer(value: i64) -> Self {
        Self::new(Rational::integer(value), Rational::ZERO)
    }

    /// Returns `(a, b)` for the value `a + b√2`.
    pub const fn coordinates(&self) -> (Rational, Rational) {
        (self.rational, self.radical)
    }

    /// Returns the sign of the real value as `-1`, `0` or `1`.
    ///
    /// # Errors
    ///
    /// Comparing the squares of opposite-sign coordinates can overflow.
    pub fn signum(&self) -> Result<i32, ScalarError> {
        let (a, b) = (self.rational.signum(), self.radical.signum());
        if a * b >= 0 {
            return Ok(if a == 0 { b } else { a });
        }
        // The norm a² - 2b² is positive exactly when the rational part dominates.
        Ok(a * self.norm()?.signum())
    }

    /// The field norm `a² - 2b²`.
    fn norm(&self) -> Result<Rational, ScalarError> {
        let square = self.rational.try_mul(&self.rational)?;
        let radical = self.radical.try_mul(&self.radical)?;
        square.try_add(&radical.try_mul(&Rational::integer(-2))?)
    }
}

impl From<Rational> for Surd {
    fn from(value: Rational) -> Self {
        Self::new(value, Rational::ZERO)
    }
}

impl Scalar for Surd {
    fn zero() -> Self {
        Self::integer(0)
    }

    fn one() -> Self {
        Self::integer(1)
    }

    fn try_add(&self, rhs: &Self) -> Result<Self, ScalarError> {
        Ok(Self {
            rational: self.rational.try_add(&rhs.rational)?,
            radical: self.radical.try_add(&rhs.radical)?,
        })
    }

    fn try_mul(&self, rhs: &Self) -> Result<Self, ScalarError> {
        // Most F-symbols are signs, so rational products are the common case.
        if self.radical.numerator == 0 && rhs.radical.numerator == 0 {
            return Ok(self.rational.try_mul(&rhs.rational)?.into());
        }
        let radicals = self
            .radical
            .try_mul(&rhs.radical)?
            .try_mul(&Rational::integer(2))?;
        Ok(Self {
            rational: self.rational.try_mul(&rhs.rational)?.try_add(&radicals)?,
            radical: self
                .rational
                .try_mul(&rhs.radical)?
                .try_add(&self.radical.try_mul(&rhs.rational)?)?,
        })
    }

    fn negated(&self) -> Self {
        Self::new(self.rational.negated(), self.radical.negated())
    }

    fn try_inverse(&self) -> Result<Self, ScalarError> {
        let scale = self.norm()?.try_inverse()?;
        Ok(Self {
            rational: self.rational.try_mul(&scale)?,
            radical: self.radical.negated().try_mul(&scale)?,
        })
    }

    fn conjugate(&self) -> Self {
        *self
    }

    /// Returns the root with a positive leading coordinate.
    fn square_root(&self) -> Result<Option<Self>, ScalarError> {
        if self.is_zero() {
            return Ok(Some(*self));
        }
        // If (x + y√2)² = a + b√2 then a² - 2b² = (x² - 2y²)², and x² is one
        // of the two values (a ± n)/2 for a rational square root n of the norm.
        let Some(norm_root) = self.norm()?.square_root()? else {
            return Ok(None);
        };
        let half = Rational::new(1, 2)?;
        for n in [norm_root, norm_root.negated()] {
            let Some(x) = self.rational.try_add(&n)?.try_mul(&half)?.square_root()? else {
                continue;
            };
            let y = if x.is_zero() {
                self.rational.try_mul(&half)?.square_root()?
            } else {
                Some(self.radical.try_mul(&half)?.try_div(&x)?)
            };
            let root = y.map(|y| Self::new(x, y));
            if let Some(root) = root {
                if root.try_mul(&root)? == *self {
                    return Ok(Some(root));
                }
            }
        }
        Ok(None)
    }
}

impl fmt::Display for Surd {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.radical.signum() == 0 {
            return write!(f, "{}", self.rational);
        }
        if self.rational.signum() != 0 {
            let sign = if self.radical.signum() < 0 { '-' } else { '+' };
            write!(f, "{} {sign} ", self.rational)?;
        } else if self.radical.signum() < 0 {
            f.write_str("-")?;
        }
        let magnitude = if self.radical.signum() < 0 {
            self.radical.negated()
        } else {
            self.radical
        };
        if magnitude != Rational::ONE {
            write!(f, "{magnitude}·")?;
        }
        f.write_str("√2")
    }
}

/// The number `re + im * i` over a real field.
///
/// The base must be a subfield of the reals, so that minus one has no root in
/// it. Adjoining `i` enlarges the declared gauge group.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Complex<S> {
    /// The real part.
    pub re: S,
    /// The imaginary part.
    pub im: S,
}

impl<S: Scalar> Complex<S> {
    /// Returns the imaginary unit.
    pub fn i() -> Self {
        Self {
            re: S::zero(),
            im: S::one(),
        }
    }

    /// The squared modulus.
    fn norm(&self) -> Result<S, ScalarError> {
        self.re
            .try_mul(&self.re)?
            .try_add(&self.im.try_mul(&self.im)?)
    }
}

impl<S: Scalar> From<S> for Complex<S> {
    fn from(re: S) -> Self {
        Self { re, im: S::zero() }
    }
}

impl<S: Scalar> Scalar for Complex<S> {
    fn zero() -> Self {
        S::zero().into()
    }

    fn one() -> Self {
        S::one().into()
    }

    fn try_add(&self, rhs: &Self) -> Result<Self, ScalarError> {
        Ok(Self {
            re: self.re.try_add(&rhs.re)?,
            im: self.im.try_add(&rhs.im)?,
        })
    }

    fn try_mul(&self, rhs: &Self) -> Result<Self, ScalarError> {
        let imaginary = self.im.try_mul(&rhs.im)?.negated();
        Ok(Self {
            re: self.re.try_mul(&rhs.re)?.try_add(&imaginary)?,
            im: self
                .re
                .try_mul(&rhs.im)?
                .try_add(&self.im.try_mul(&rhs.re)?)?,
        })
    }

    fn negated(&self) -> Self {
        Self {
            re: self.re.negated(),
            im: self.im.negated(),
        }
    }

    fn try_inverse(&self) -> Result<Self, ScalarError> {
        let scale = self.norm()?.try_inverse()?;
        Ok(Self {
            re: self.re.try_mul(&scale)?,
            im: self.im.negated().try_mul(&scale)?,
        })
    }

    fn conjugate(&self) -> Self {
        Self {
            re: self.re.clone(),
            im: self.im.negated(),
        }
    }

    fn square_root(&self) -> Result<Option<Self>, ScalarError> {
        if self.is_zero() {
            return Ok(Some(self.clone()));
        }
        // As for surds. If (x + iy)² = u + iv then u² + v² = (x² + y²)² and
        // x² = (u ± n)/2. A vanishing x leaves y² = -u.
        let Some(modulus) = self.norm()?.square_root()? else {
            return Ok(None);
        };
        let half = S::one().try_add(&S::one())?.try_inverse()?;
        for n in [modulus.clone(), modulus.negated()] {
            let Some(re) = self.re.try_add(&n)?.try_mul(&half)?.square_root()? else {
                continue;
            };
            let im = if re.is_zero() {
                self.re.negated().square_root()?
            } else {
                Some(self.im.try_mul(&half)?.try_div(&re)?)
            };
            if let Some(im) = im {
                let root = Self { re, im };
                if root.try_mul(&root)? == *self {
                    return Ok(Some(root));
                }
            }
        }
        Ok(None)
    }
}

impl<S: Scalar> fmt::Display for Complex<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.im.is_zero() {
            return fmt::Display::fmt(&self.re, f);
        }
        if !self.re.is_zero() {
            write!(f, "{} + ", self.re)?;
        }
        write!(f, "({})i", self.im)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ratio(numerator: i128, denominator: i128) -> Rational {
        Rational::new(numerator, denominator).unwrap()
    }

    fn surd(a: i64, b: i64, denominator: i128) -> Surd {
        Surd::new(ratio(a.into(), denominator), ratio(b.into(), denominator))
    }

    fn small() -> impl Iterator<Item = Surd> + Clone {
        (-3..=3).flat_map(|a| (-3..=3).flat_map(move |b| [1, 2].map(|d| surd(a, b, d))))
    }

    #[test]
    fn rationals_reduce_and_report_overflow() {
        assert_eq!(ratio(6, -4), ratio(-3, 2));
        assert_eq!(ratio(0, -7), Rational::ZERO);
        assert_eq!(Rational::new(1, 0), Err(ScalarError::DivisionByZero));
        assert_eq!(Rational::new(i128::MIN, 1), Err(ScalarError::Overflow));
        assert_eq!(ratio(i128::MIN, 2).to_string(), (i128::MIN / 2).to_string());

        let huge = ratio(i128::MAX, 1);
        assert_eq!(huge.try_add(&Rational::ONE), Err(ScalarError::Overflow));
        assert_eq!(huge.try_mul(&huge), Err(ScalarError::Overflow));
        assert_eq!(
            huge.try_mul(&huge.try_inverse().unwrap()),
            Ok(Rational::ONE)
        );
        assert_eq!(
            ratio(1, 6).try_add(&ratio(1, 10)).unwrap(),
            ratio(4, 15),
            "the shared factor must cancel"
        );
    }

    #[test]
    fn surds_satisfy_the_field_laws_on_a_box() {
        for x in small() {
            assert!(x.try_add(&x.negated()).unwrap().is_zero());
            if x.is_zero() {
                assert_eq!(x.try_inverse(), Err(ScalarError::DivisionByZero));
            } else {
                assert!(x.try_div(&x).unwrap().is_one());
                assert_eq!(
                    x.try_pow(-3).unwrap().try_mul(&x.try_pow(3).unwrap()),
                    Ok(Surd::one())
                );
            }
            for y in small() {
                assert_eq!(x.try_mul(&y), y.try_mul(&x));
                let z = surd(2, -1, 3);
                let distributed = x.try_mul(&z).unwrap().try_add(&y.try_mul(&z).unwrap());
                assert_eq!(x.try_add(&y).unwrap().try_mul(&z), distributed);
            }
        }
    }

    #[test]
    fn signs_agree_with_well_separated_real_values() {
        for x in small() {
            let (a, b) = x.coordinates();
            let real = |q: Rational| q.numerator() as f64 / q.denominator() as f64;
            let value = real(a) + real(b) * std::f64::consts::SQRT_2;
            let expected = if value.abs() < 1e-9 {
                0
            } else {
                value.signum() as i32
            };
            assert_eq!(x.signum(), Ok(expected), "{x}");
        }
    }

    #[test]
    fn square_roots_are_sound_and_complete_on_a_box() {
        for x in small() {
            let square = x.try_mul(&x).unwrap();
            let root = square.square_root().unwrap().expect("a square has a root");
            assert!(root == x || root == x.negated(), "{square} gave {root}");
            for twist in [-1, 3] {
                let other = square.try_mul(&Surd::integer(twist)).unwrap();
                assert_eq!(other.square_root().unwrap().is_some(), square.is_zero());
            }
        }
        assert_eq!(Surd::integer(2).square_root(), Ok(Some(Surd::SQRT_2)));
        assert_eq!(Surd::SQRT_2.square_root(), Ok(None));
    }

    #[test]
    fn complex_square_roots_are_sound_and_complete_on_a_box() {
        let box_of = || (-2..=2).flat_map(|a| (-2..=2).map(move |b| surd(a, b, 1)));
        for re in box_of() {
            for im in box_of() {
                let z = Complex { re, im };
                let square = z.try_mul(&z).unwrap();
                let root = square.square_root().unwrap().expect("a square has a root");
                assert!(root == z || root == z.negated(), "{square} gave {root}");
                let three = Complex::from(Surd::integer(3));
                let other = square.try_mul(&three).unwrap().square_root().unwrap();
                assert_eq!(other.is_some(), z.is_zero());
                if !z.is_zero() {
                    assert!(z.try_div(&z).unwrap().is_one());
                }
            }
        }
        let i = Complex::<Surd>::i();
        assert_eq!(i.try_mul(&i).unwrap().square_root(), Ok(Some(i)));
        assert_eq!(i.try_mul(&i.conjugate()), Ok(Complex::one()));
        assert_eq!(i.to_string(), "(1)i");
    }

    #[test]
    fn display_is_compact() {
        for (value, text) in [
            (Surd::zero(), "0"),
            (Surd::integer(-3), "-3"),
            (Surd::SQRT_2, "√2"),
            (surd(0, -1, 2), "-1/2·√2"),
            (surd(1, 1, 2), "1/2 + 1/2·√2"),
            (surd(-1, -1, 1), "-1 - √2"),
        ] {
            assert_eq!(value.to_string(), text);
        }
    }
}
