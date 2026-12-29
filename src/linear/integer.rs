//! Signed integers without a size limit.

use super::limbs;
use std::cmp::Ordering;
use std::fmt;
use std::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::str::FromStr;

/// An exact integer. Values in the range of `i64` are stored inline.
///
/// Arithmetic with `+`, `-` and `*` never overflows. A value has only one
/// representation, so equality and hashing are structural.
///
/// ```
/// use canonicalisation::linear::Integer;
///
/// let x: Integer = "-170141183460469231731687303715884105728".parse()?;
/// assert_eq!(&x + &Integer::from(1), (i128::MIN + 1).into());
/// # Ok::<(), canonicalisation::linear::ParseError>(())
/// ```
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct Integer(Repr);

#[derive(Clone, Eq, Hash, PartialEq)]
enum Repr {
    Small(i64),
    // Never a value in the range of `i64`.
    Big(Box<Big>),
}

#[derive(Clone, Eq, Hash, PartialEq)]
struct Big {
    negative: bool,
    limbs: Vec<u64>,
}

/// Text that is not an integer or a rational number.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParseError(pub(super) String);

impl fmt::Display for ParseError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "invalid number {:?}", self.0)
    }
}

impl std::error::Error for ParseError {}

const DECIMAL_DIGITS: usize = 19;
const DECIMAL_RADIX: u64 = 10_u64.pow(DECIMAL_DIGITS as u32);

impl Integer {
    /// The additive identity.
    pub const ZERO: Self = Self(Repr::Small(0));
    /// The multiplicative identity.
    pub const ONE: Self = Self(Repr::Small(1));

    pub(super) fn from_limbs(negative: bool, mut limbs: Vec<u64>) -> Self {
        limbs::trim(&mut limbs);
        match limbs.as_slice() {
            [] => return Self::ZERO,
            &[limb] => {
                let value = i128::from(limb);
                if let Ok(value) = i64::try_from(if negative { -value } else { value }) {
                    return Self(Repr::Small(value));
                }
            }
            _ => {}
        }
        Self(Repr::Big(Box::new(Big { negative, limbs })))
    }

    /// Runs `f` on the sign and the trimmed magnitude.
    pub(super) fn with_limbs<T>(&self, f: impl FnOnce(bool, &[u64]) -> T) -> T {
        match &self.0 {
            Repr::Small(0) => f(false, &[]),
            Repr::Small(value) => f(*value < 0, &[value.unsigned_abs()]),
            Repr::Big(big) => f(big.negative, &big.limbs),
        }
    }

    /// The value if it lies in the range of `i64`.
    pub fn to_i64(&self) -> Option<i64> {
        match self.0 {
            Repr::Small(value) => Some(value),
            Repr::Big(_) => None,
        }
    }

    /// Whether the value is zero.
    pub fn is_zero(&self) -> bool {
        matches!(self.0, Repr::Small(0))
    }

    /// Whether the value is one.
    pub fn is_one(&self) -> bool {
        matches!(self.0, Repr::Small(1))
    }

    /// Whether the value is less than zero.
    pub fn is_negative(&self) -> bool {
        match &self.0 {
            Repr::Small(value) => *value < 0,
            Repr::Big(big) => big.negative,
        }
    }

    /// The number of binary digits of the magnitude. Zero has none.
    pub fn bits(&self) -> usize {
        self.with_limbs(|_, limbs| limbs::bits(limbs))
    }

    /// The magnitude.
    pub fn abs(&self) -> Self {
        if self.is_negative() {
            -self
        } else {
            self.clone()
        }
    }

    /// The nonnegative greatest common divisor. It is zero only for two zeros.
    pub fn gcd(&self, other: &Self) -> Self {
        if let (Some(a), Some(b)) = (self.to_i64(), other.to_i64()) {
            return limbs::gcd_word(a.unsigned_abs(), b.unsigned_abs()).into();
        }
        self.with_limbs(|_, a| other.with_limbs(|_, b| Self::from_limbs(false, limbs::gcd(a, b))))
    }

    /// The nonnegative least common multiple. It is zero if an operand is.
    pub fn lcm(&self, other: &Self) -> Self {
        if self.is_one() {
            return other.abs();
        }
        if other.is_one() || self == other {
            return self.abs();
        }
        if self.is_zero() || other.is_zero() {
            return Self::ZERO;
        }
        (&self.div_rem(&self.gcd(other)).0 * other).abs()
    }

    /// The quotient rounded towards zero and the remainder, which has the
    /// sign of `self`.
    ///
    /// # Panics
    ///
    /// Panics if `divisor` is zero.
    pub fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        assert!(!divisor.is_zero(), "division by zero");
        if let (Some(a), Some(b)) = (self.to_i64(), divisor.to_i64()) {
            // Only i64::MIN / -1 leaves the range.
            if let Some(quotient) = a.checked_div(b) {
                return (quotient.into(), (a % b).into());
            }
        }
        self.with_limbs(|negative, a| {
            divisor.with_limbs(|flipped, b| {
                let mut rest = a.to_vec();
                let quotient = limbs::div_assign_rem(&mut rest, b);
                (
                    Self::from_limbs(negative ^ flipped, quotient),
                    Self::from_limbs(negative, rest),
                )
            })
        })
    }

    /// The representative in `0..modulus` of the residue class.
    ///
    /// # Panics
    ///
    /// Panics if `modulus` is zero.
    pub fn residue(&self, modulus: u64) -> u64 {
        let (negative, rest) = match self.0 {
            Repr::Small(value) => (value < 0, value.unsigned_abs() % modulus),
            Repr::Big(ref big) => (big.negative, limbs::rem_word(&big.limbs, modulus)),
        };
        if negative && rest != 0 {
            modulus - rest
        } else {
            rest
        }
    }

    /// Adds `left * right`.
    pub(super) fn add_product(&mut self, left: &Self, right: &Self) {
        if let (Repr::Small(value), Repr::Small(a), Repr::Small(b)) = (&self.0, &left.0, &right.0) {
            // The product is at most 2^126 in magnitude.
            *self = (i128::from(*a) * i128::from(*b) + i128::from(*value)).into();
        } else {
            *self += &(left * right);
        }
    }

    fn add_signed(&mut self, other: &Self, flip: bool) {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            let (a, b) = (i128::from(*a), i128::from(*b));
            *self = if flip { a - b } else { a + b }.into();
            return;
        }
        let (negative, mut limbs) = std::mem::replace(self, Self::ZERO).into_parts();
        *self = other.with_limbs(|sign, right| {
            if negative == (sign ^ flip) {
                limbs::add_assign(&mut limbs, right);
                Self::from_limbs(negative, limbs)
            } else if limbs::compare(&limbs, right) == Ordering::Less {
                let mut right = right.to_vec();
                limbs::sub_assign(&mut right, &limbs);
                Self::from_limbs(!negative, right)
            } else {
                limbs::sub_assign(&mut limbs, right);
                Self::from_limbs(negative, limbs)
            }
        });
    }

    fn into_parts(self) -> (bool, Vec<u64>) {
        match self.0 {
            Repr::Small(0) => (false, Vec::new()),
            Repr::Small(value) => (value < 0, vec![value.unsigned_abs()]),
            Repr::Big(big) => (big.negative, big.limbs),
        }
    }
}

impl Default for Integer {
    fn default() -> Self {
        Self::ZERO
    }
}

macro_rules! from_primitive {
    ($($kind:ty),*) => {$(
        impl From<$kind> for Integer {
            fn from(value: $kind) -> Self {
                match i64::try_from(value) {
                    Ok(value) => Self(Repr::Small(value)),
                    #[allow(unused_comparisons)]
                    Err(_) => {
                        let magnitude = i128::try_from(value)
                            .map_or(value as u128, i128::unsigned_abs);
                        Self::from_limbs(
                            value < 0,
                            vec![magnitude as u64, (magnitude >> 64) as u64],
                        )
                    }
                }
            }
        }
    )*};
}
from_primitive!(i32, i64, i128, u32, u64, u128, usize);

impl Neg for &Integer {
    type Output = Integer;

    fn neg(self) -> Integer {
        match &self.0 {
            Repr::Small(value) => (-i128::from(*value)).into(),
            Repr::Big(big) => Integer::from_limbs(!big.negative, big.limbs.clone()),
        }
    }
}

impl Neg for Integer {
    type Output = Integer;

    fn neg(self) -> Integer {
        let (negative, limbs) = self.into_parts();
        Integer::from_limbs(!negative, limbs)
    }
}

impl AddAssign<&Integer> for Integer {
    fn add_assign(&mut self, other: &Integer) {
        self.add_signed(other, false);
    }
}

impl SubAssign<&Integer> for Integer {
    fn sub_assign(&mut self, other: &Integer) {
        self.add_signed(other, true);
    }
}

impl MulAssign<&Integer> for Integer {
    fn mul_assign(&mut self, other: &Integer) {
        *self = &*self * other;
    }
}

impl Add for &Integer {
    type Output = Integer;

    fn add(self, other: &Integer) -> Integer {
        let mut sum = self.clone();
        sum += other;
        sum
    }
}

impl Sub for &Integer {
    type Output = Integer;

    fn sub(self, other: &Integer) -> Integer {
        let mut rest = self.clone();
        rest -= other;
        rest
    }
}

impl Mul for &Integer {
    type Output = Integer;

    fn mul(self, other: &Integer) -> Integer {
        if let (Repr::Small(a), Repr::Small(b)) = (&self.0, &other.0) {
            return (i128::from(*a) * i128::from(*b)).into();
        }
        self.with_limbs(|left, a| {
            other.with_limbs(|right, b| Integer::from_limbs(left != right, limbs::mul(a, b)))
        })
    }
}

impl Ord for Integer {
    fn cmp(&self, other: &Self) -> Ordering {
        self.with_limbs(|left, a| {
            other.with_limbs(|right, b| match (left, right) {
                (false, false) => limbs::compare(a, b),
                (true, true) => limbs::compare(b, a),
                _ => right.cmp(&left),
            })
        })
    }
}

impl PartialOrd for Integer {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Integer {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Repr::Big(big) = &self.0 else {
            return self.to_i64().unwrap_or_default().fmt(out);
        };
        let mut limbs = big.limbs.clone();
        let mut chunks = Vec::new();
        while !limbs.is_empty() {
            chunks.push(limbs::div_word(&mut limbs, DECIMAL_RADIX));
        }
        let mut digits = chunks.pop().unwrap_or(0).to_string();
        for chunk in chunks.iter().rev() {
            digits.push_str(&format!("{chunk:0width$}", width = DECIMAL_DIGITS));
        }
        out.pad_integral(!big.negative, "", &digits)
    }
}

impl fmt::Debug for Integer {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, out)
    }
}

impl FromStr for Integer {
    type Err = ParseError;

    /// Reads an optional `-` followed by at least one decimal digit.
    fn from_str(text: &str) -> Result<Self, ParseError> {
        let digits = text.strip_prefix('-').unwrap_or(text);
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(ParseError(text.into()));
        }
        if let Ok(value) = text.parse::<i64>() {
            return Ok(value.into());
        }
        let mut limbs = Vec::new();
        for chunk in digits.as_bytes().chunks(DECIMAL_DIGITS) {
            let value = chunk
                .iter()
                .fold(0, |value, digit| 10 * value + u64::from(digit - b'0'));
            limbs::mul_add_word(&mut limbs, 10_u64.pow(chunk.len() as u32), value);
        }
        Ok(Self::from_limbs(digits.len() < text.len(), limbs))
    }
}
