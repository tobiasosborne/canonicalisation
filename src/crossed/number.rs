//! Exact numbers in Z[1/2, zeta] for a primitive sixteenth root of unity zeta.

use std::fmt;
use std::ops::{Add, Mul, Neg, Sub};

/// The root of unity `exp(2*pi*i*k/16)`, stored as `k` modulo 16.
///
/// Every element of modulus one in Z[1/2, zeta] has this form. The prime above
/// two is unique and fixed by conjugation, so such an element is an algebraic
/// integer. All its conjugates have modulus one, so Kronecker's theorem makes
/// it a root of unity. Unitary scalar data in this ring lose nothing by using
/// `Phase`.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Phase(u8);

impl Phase {
    /// The number 1.
    pub const ONE: Self = Self(0);
    /// The number `i`.
    pub const I: Self = Self(4);
    /// The number -1.
    pub const MINUS_ONE: Self = Self(8);

    /// Constructs `exp(2*pi*i*k/16)`.
    pub const fn new(k: i32) -> Self {
        Self(k.rem_euclid(16) as u8)
    }

    /// Returns 1 or -1.
    pub const fn sign(negative: bool) -> Self {
        if negative { Self::MINUS_ONE } else { Self::ONE }
    }

    /// Returns the exponent in `0..16`.
    pub const fn exponent(self) -> u8 {
        self.0
    }

    /// Returns the inverse, which is also the complex conjugate.
    pub const fn inverse(self) -> Self {
        Self::new(-(self.0 as i32))
    }

    /// Raises this phase to an integer power.
    pub const fn pow(self, power: i32) -> Self {
        Self::new(self.0 as i32 * power.rem_euclid(16))
    }
}

impl Mul for Phase {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        Self((self.0 + other.0) % 16)
    }
}

impl fmt::Display for Phase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            0 => f.write_str("1"),
            4 => f.write_str("i"),
            8 => f.write_str("-1"),
            12 => f.write_str("-i"),
            k => write!(f, "z^{k}"),
        }
    }
}

/// An element of Z[1/2, zeta], where `zeta^8 = -1`.
///
/// The value is `sum_k coefficients[k] zeta^k / 2^shift`. The representation is
/// reduced, so derived equality is equality of complex numbers. The powers
/// `zeta^0` to `zeta^7` are linearly independent over the rationals because
/// `x^8 + 1` is irreducible.
///
/// Operators panic if a coefficient exceeds `i128` or the shift exceeds
/// `u32`. [`CrossedData`](super::CrossedData) bounds its entries so that the
/// laws it checks cannot overflow.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct Number {
    coefficients: [i128; 8],
    shift: u32,
}

const OVERFLOW: &str = "exact number exceeds its fixed capacity";

impl Number {
    /// The number 0.
    pub const ZERO: Self = Self {
        coefficients: [0; 8],
        shift: 0,
    };
    /// The number 1.
    pub const ONE: Self = Self {
        coefficients: [1, 0, 0, 0, 0, 0, 0, 0],
        shift: 0,
    };

    /// Constructs `sum_k coefficients[k] zeta^k / 2^shift`.
    pub fn new(coefficients: [i128; 8], shift: u32) -> Self {
        let mut value = Self {
            coefficients,
            shift,
        };
        value.reduce();
        value
    }

    /// Constructs `sqrt(2)^power`.
    pub fn sqrt_two_power(power: i32) -> Self {
        // The positive root is zeta^2 - zeta^6.
        let mut coefficients = [0; 8];
        if power % 2 == 0 {
            coefficients[0] = 1;
        } else {
            coefficients[2] = 1;
            coefficients[6] = -1;
        }
        let twos = power.div_euclid(2);
        if twos < 0 {
            return Self::new(coefficients, twos.unsigned_abs());
        }
        let scale = 1_i128.checked_shl(twos as u32).filter(|&scale| scale > 0);
        Self::new(coefficients.map(|c| c * scale.expect(OVERFLOW)), 0)
    }

    /// Returns the coefficients of `zeta^0` to `zeta^7` before the shift.
    pub fn coefficients(&self) -> [i128; 8] {
        self.coefficients
    }

    /// Returns the exponent of the common denominator `2^shift`.
    pub fn shift(&self) -> u32 {
        self.shift
    }

    /// Returns the complex conjugate.
    ///
    /// # Panics
    ///
    /// Panics if negating a nonconstant coefficient exceeds `i128`.
    #[must_use]
    pub fn conjugate(self) -> Self {
        let c = self.coefficients;
        // zeta^-k = -zeta^(8 - k).
        let coefficients = std::array::from_fn(|k| {
            if k == 0 {
                c[0]
            } else {
                c[8 - k].checked_neg().expect(OVERFLOW)
            }
        });
        Self {
            coefficients,
            ..self
        }
    }

    /// Returns the equal phase, if the number has one of the 16 exact values.
    pub fn phase(&self) -> Option<Phase> {
        (0..16).map(Phase::new).find(|&p| Self::from(p) == *self)
    }

    /// Returns the nearest floating point real and imaginary parts, for display only.
    pub fn approximate(&self) -> (f64, f64) {
        let scale = 0.5_f64.powi(self.shift.min(i32::MAX as u32) as i32);
        self.coefficients
            .iter()
            .enumerate()
            .fold((0.0, 0.0), |(re, im), (k, &c)| {
                let (sin, cos) = (k as f64 * std::f64::consts::PI / 8.0).sin_cos();
                (re + c as f64 * scale * cos, im + c as f64 * scale * sin)
            })
    }

    /// Whether numerators and the denominator are at most `2^16` in magnitude.
    pub(super) fn is_small(&self) -> bool {
        self.shift <= 16
            && self
                .coefficients
                .iter()
                .all(|c| c.unsigned_abs() <= 1 << 16)
    }

    fn reduce(&mut self) {
        if self.shift == 0 {
            return;
        }
        let zeros = self.coefficients.iter().filter(|&&c| c != 0);
        // Zero has no nonzero coefficient, so it receives shift zero.
        let spare = zeros.map(|c| c.trailing_zeros()).min();
        let cut = spare.unwrap_or(self.shift).min(self.shift);
        if cut > 0 {
            self.shift -= cut;
            for c in &mut self.coefficients {
                *c >>= cut.min(127);
            }
        }
    }

    fn numerators_at(&self, shift: u32) -> [i128; 8] {
        if *self == Self::ZERO {
            return [0; 8];
        }
        let scale = 1_i128
            .checked_shl(shift - self.shift)
            .filter(|&scale| scale > 0)
            .expect(OVERFLOW);
        self.coefficients
            .map(|c| c.checked_mul(scale).expect(OVERFLOW))
    }
}

impl From<Phase> for Number {
    fn from(phase: Phase) -> Self {
        let mut coefficients = [0; 8];
        let k = usize::from(phase.0);
        coefficients[k % 8] = if k < 8 { 1 } else { -1 };
        Self {
            coefficients,
            shift: 0,
        }
    }
}

impl From<i32> for Number {
    fn from(value: i32) -> Self {
        let mut coefficients = [0; 8];
        coefficients[0] = i128::from(value);
        Self {
            coefficients,
            shift: 0,
        }
    }
}

impl Add for Number {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        let shift = self.shift.max(other.shift);
        let (a, b) = (self.numerators_at(shift), other.numerators_at(shift));
        Self::new(
            std::array::from_fn(|k| a[k].checked_add(b[k]).expect(OVERFLOW)),
            shift,
        )
    }
}

impl Neg for Number {
    type Output = Self;

    fn neg(self) -> Self {
        Self {
            coefficients: self.coefficients.map(|c| c.checked_neg().expect(OVERFLOW)),
            ..self
        }
    }
}

impl Sub for Number {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        self + -other
    }
}

impl Mul for Number {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        let mut coefficients = [0_i128; 8];
        for (i, &a) in self.coefficients.iter().enumerate() {
            // Most entries have one or two nonzero coefficients.
            if a == 0 {
                continue;
            }
            for (j, &b) in other.coefficients.iter().enumerate() {
                if b == 0 {
                    continue;
                }
                let term = a.checked_mul(b).expect(OVERFLOW);
                let slot = &mut coefficients[(i + j) % 8];
                let sum = if i + j < 8 {
                    slot.checked_add(term)
                } else {
                    slot.checked_sub(term)
                };
                *slot = sum.expect(OVERFLOW);
            }
        }
        Self::new(
            coefficients,
            self.shift.checked_add(other.shift).expect(OVERFLOW),
        )
    }
}

impl Mul<Phase> for Number {
    type Output = Self;

    /// Rotates the coefficients. No product of coefficients is needed.
    fn mul(self, phase: Phase) -> Self {
        let turns = usize::from(phase.0);
        let mut coefficients = [0; 8];
        for (k, &c) in self.coefficients.iter().enumerate() {
            let target = (k + turns) % 16;
            coefficients[target % 8] = if target < 8 {
                c
            } else {
                c.checked_neg().expect(OVERFLOW)
            };
        }
        Self {
            coefficients,
            ..self
        }
    }
}

impl std::iter::Sum for Number {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl fmt::Display for Number {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(phase) = self.phase() {
            return phase.fmt(f);
        }
        let mut terms = String::new();
        for (k, &c) in self.coefficients.iter().enumerate().filter(|x| *x.1 != 0) {
            let sign = match (c < 0, terms.is_empty()) {
                (true, true) => "-",
                (true, false) => " - ",
                (false, true) => "",
                (false, false) => " + ",
            };
            terms.push_str(sign);
            let size = c.unsigned_abs();
            match (size, k) {
                (_, 0) => terms.push_str(&size.to_string()),
                (1, _) => terms.push_str(&format!("z^{k}")),
                _ => terms.push_str(&format!("{size}z^{k}")),
            }
        }
        match (terms.is_empty(), self.shift) {
            (true, _) => f.write_str("0"),
            (false, 0) => f.write_str(&terms),
            (false, shift) => write!(f, "({terms})/2^{shift}"),
        }
    }
}
