//! Exact natural numbers for reconstructed counts.

use std::cmp::Ordering;
use std::fmt;

const RADIX: u64 = 1_000_000_000_000_000_000;
const DIGITS: usize = 18;

/// An exact natural number of any size.
///
/// Its [`Display`](fmt::Display) form is plain decimal. The default is zero.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct Natural {
    // Least significant first, with no leading zero limbs. Zero is empty.
    limbs: Vec<u64>,
}

impl Natural {
    /// Returns zero.
    pub const fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    /// Returns one.
    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    /// Returns whether the value is zero.
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    /// Returns the value when it fits in `u128`.
    pub fn to_u128(&self) -> Option<u128> {
        self.limbs.iter().rev().try_fold(0_u128, |value, &limb| {
            value
                .checked_mul(u128::from(RADIX))?
                .checked_add(u128::from(limb))
        })
    }

    pub(super) fn add_assign(&mut self, rhs: &Self) {
        self.limbs.resize(self.limbs.len().max(rhs.limbs.len()), 0);
        let mut carry = 0;
        for (index, limb) in self.limbs.iter_mut().enumerate() {
            let sum = *limb + rhs.limbs.get(index).copied().unwrap_or(0) + carry;
            *limb = sum % RADIX;
            carry = sum / RADIX;
        }
        if carry != 0 {
            self.limbs.push(carry);
        }
    }

    /// Subtracts `rhs`, or returns `None` when the result would be negative.
    pub(super) fn checked_sub(&self, rhs: &Self) -> Option<Self> {
        if *self < *rhs {
            return None;
        }
        let mut limbs = self.limbs.clone();
        let mut borrow = 0;
        for (index, limb) in limbs.iter_mut().enumerate() {
            let taken = rhs.limbs.get(index).copied().unwrap_or(0) + borrow;
            borrow = u64::from(*limb < taken);
            *limb = *limb + borrow * RADIX - taken;
        }
        Some(Self::trimmed(limbs))
    }

    /// Replaces `self` by `self * factor + addend`.
    pub(super) fn mul_add_small(&mut self, factor: u64, addend: u64) {
        let mut carry = u128::from(addend);
        for limb in &mut self.limbs {
            let value = u128::from(*limb) * u128::from(factor) + carry;
            *limb = (value % u128::from(RADIX)) as u64;
            carry = value / u128::from(RADIX);
        }
        while carry != 0 {
            self.limbs.push((carry % u128::from(RADIX)) as u64);
            carry /= u128::from(RADIX);
        }
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    pub(super) fn product(&self, rhs: &Self) -> Self {
        let mut limbs = vec![0; self.limbs.len() + rhs.limbs.len()];
        for (shift, &factor) in rhs.limbs.iter().enumerate() {
            let mut carry = 0;
            for (index, &limb) in self.limbs.iter().enumerate() {
                let target: &mut u64 = &mut limbs[shift + index];
                let value = u128::from(limb) * u128::from(factor) + u128::from(*target) + carry;
                *target = (value % u128::from(RADIX)) as u64;
                carry = value / u128::from(RADIX);
            }
            limbs[shift + self.limbs.len()] = carry as u64;
        }
        Self::trimmed(limbs)
    }

    /// Divides in place and returns the remainder.
    pub(super) fn div_rem_small(&mut self, divisor: u64) -> u64 {
        assert_ne!(divisor, 0, "division by zero");
        let mut remainder = 0;
        for limb in self.limbs.iter_mut().rev() {
            let value = u128::from(remainder) * u128::from(RADIX) + u128::from(*limb);
            *limb = (value / u128::from(divisor)) as u64;
            remainder = (value % u128::from(divisor)) as u64;
        }
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        remainder
    }

    fn trimmed(mut limbs: Vec<u64>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self { limbs }
    }
}

impl From<u64> for Natural {
    fn from(value: u64) -> Self {
        Self::trimmed(vec![value % RADIX, value / RADIX])
    }
}

impl Ord for Natural {
    fn cmp(&self, other: &Self) -> Ordering {
        self.limbs
            .len()
            .cmp(&other.limbs.len())
            .then_with(|| self.limbs.iter().rev().cmp(other.limbs.iter().rev()))
    }
}

impl PartialOrd for Natural {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Natural {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some((head, rest)) = self.limbs.split_last() else {
            return f.pad_integral(true, "", "0");
        };
        let mut digits = head.to_string();
        for limb in rest.iter().rev() {
            digits.push_str(&format!("{limb:0DIGITS$}"));
        }
        f.pad_integral(true, "", &digits)
    }
}
