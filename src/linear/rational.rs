//! Reduced fractions of unbounded integers.

use super::integer::{Integer, ParseError};
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Div, Mul, Neg, Sub, SubAssign};
use std::str::FromStr;

/// An exact rational number in lowest terms with a positive denominator.
///
/// ```
/// use canonicalisation::linear::Rational;
///
/// let half = Rational::new(2, 4);
/// assert_eq!(&half - &Rational::from(2), "-3/2".parse()?);
/// # Ok::<(), canonicalisation::linear::ParseError>(())
/// ```
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct Rational {
    numerator: Integer,
    denominator: Integer,
}

impl Rational {
    /// The additive identity.
    pub const ZERO: Self = Self {
        numerator: Integer::ZERO,
        denominator: Integer::ONE,
    };
    /// The multiplicative identity.
    pub const ONE: Self = Self {
        numerator: Integer::ONE,
        denominator: Integer::ONE,
    };

    /// The reduced quotient `numerator / denominator`.
    ///
    /// # Panics
    ///
    /// Panics if `denominator` is zero.
    pub fn new(numerator: impl Into<Integer>, denominator: impl Into<Integer>) -> Self {
        let (mut numerator, mut denominator) = (numerator.into(), denominator.into());
        assert!(!denominator.is_zero(), "zero denominator");
        if denominator.is_negative() {
            (numerator, denominator) = (-numerator, -denominator);
        }
        if !denominator.is_one() {
            let common = numerator.gcd(&denominator);
            if !common.is_one() {
                numerator = numerator.div_rem(&common).0;
                denominator = denominator.div_rem(&common).0;
            }
        }
        Self {
            numerator,
            denominator,
        }
    }

    /// The numerator in lowest terms. It carries the sign.
    pub fn numerator(&self) -> &Integer {
        &self.numerator
    }

    /// The positive denominator in lowest terms.
    pub fn denominator(&self) -> &Integer {
        &self.denominator
    }

    /// Whether the value is zero.
    pub fn is_zero(&self) -> bool {
        self.numerator.is_zero()
    }

    /// Whether the value is one.
    pub fn is_one(&self) -> bool {
        self.numerator.is_one() && self.denominator.is_one()
    }

    /// The multiplicative inverse, or `None` for zero.
    pub fn recip(&self) -> Option<Self> {
        if self.is_zero() {
            return None;
        }
        let (numerator, denominator) = (self.denominator.clone(), self.numerator.clone());
        Some(if denominator.is_negative() {
            Self {
                numerator: -numerator,
                denominator: -denominator,
            }
        } else {
            Self {
                numerator,
                denominator,
            }
        })
    }

    fn plus(&self, other: &Self, flip: bool) -> Self {
        let signed = |value: Integer| if flip { -value } else { value };
        // A common factor of the sum and the denominator divides `shared`.
        let shared = self.denominator.gcd(&other.denominator);
        if shared.is_one() {
            let mut numerator = &self.numerator * &other.denominator;
            numerator += &signed(&other.numerator * &self.denominator);
            return Self {
                numerator,
                denominator: &self.denominator * &other.denominator,
            };
        }
        let left = self.denominator.div_rem(&shared).0;
        let right = other.denominator.div_rem(&shared).0;
        let mut numerator = &self.numerator * &right;
        numerator += &signed(&other.numerator * &left);
        let common = numerator.gcd(&shared);
        Self {
            numerator: numerator.div_rem(&common).0,
            denominator: &left * &other.denominator.div_rem(&common).0,
        }
    }
}

impl Default for Rational {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<T: Into<Integer>> From<T> for Rational {
    fn from(value: T) -> Self {
        Self {
            numerator: value.into(),
            denominator: Integer::ONE,
        }
    }
}

impl From<&Rational> for Rational {
    fn from(value: &Rational) -> Self {
        value.clone()
    }
}

impl Add for &Rational {
    type Output = Rational;

    fn add(self, other: &Rational) -> Rational {
        self.plus(other, false)
    }
}

impl Sub for &Rational {
    type Output = Rational;

    fn sub(self, other: &Rational) -> Rational {
        self.plus(other, true)
    }
}

impl Mul for &Rational {
    type Output = Rational;

    fn mul(self, other: &Rational) -> Rational {
        let reduce = |value: &Integer, common: &Integer| {
            if common.is_one() {
                value.clone()
            } else {
                value.div_rem(common).0
            }
        };
        // The denominators are positive, so neither divisor is zero.
        let first = self.numerator.gcd(&other.denominator);
        let second = other.numerator.gcd(&self.denominator);
        Rational {
            numerator: &reduce(&self.numerator, &first) * &reduce(&other.numerator, &second),
            denominator: &reduce(&self.denominator, &second) * &reduce(&other.denominator, &first),
        }
    }
}

impl Div for &Rational {
    type Output = Rational;

    /// # Panics
    ///
    /// Panics if `other` is zero. Use [`Rational::recip`] to test for this.
    fn div(self, other: &Rational) -> Rational {
        self.mul(&other.recip().expect("division by zero"))
    }
}

impl AddAssign<&Rational> for Rational {
    fn add_assign(&mut self, other: &Rational) {
        *self = &*self + other;
    }
}

impl SubAssign<&Rational> for Rational {
    fn sub_assign(&mut self, other: &Rational) {
        *self = &*self - other;
    }
}

impl Neg for Rational {
    type Output = Rational;

    fn neg(self) -> Rational {
        Rational {
            numerator: -self.numerator,
            denominator: self.denominator,
        }
    }
}

impl Neg for &Rational {
    type Output = Rational;

    fn neg(self) -> Rational {
        -self.clone()
    }
}

impl Ord for Rational {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.numerator * &other.denominator).cmp(&(&other.numerator * &self.denominator))
    }
}

impl PartialOrd for Rational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Rational {
    /// Writes an integer without a denominator, for example `-3` or `-3/2`.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.denominator.is_one() {
            self.numerator.fmt(out)
        } else {
            out.pad(&format!("{}/{}", self.numerator, self.denominator))
        }
    }
}

impl fmt::Debug for Rational {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, out)
    }
}

impl FromStr for Rational {
    type Err = ParseError;

    /// Reads `n` or `n/d` with a positive `d`. The fraction need not be reduced.
    fn from_str(text: &str) -> Result<Self, ParseError> {
        let bad = || ParseError(text.into());
        match text.split_once('/') {
            None => text.parse::<Integer>().map(Self::from),
            Some((numerator, denominator)) => {
                let numerator: Integer = numerator.parse().map_err(|_| bad())?;
                let denominator: Integer = denominator.parse().map_err(|_| bad())?;
                if denominator.is_zero() || denominator.is_negative() {
                    return Err(bad());
                }
                Ok(Self::new(numerator, denominator))
            }
        }
    }
}
