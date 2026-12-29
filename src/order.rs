//! Exact nonnegative counts for group actions, diagrams and coefficient spaces.
//!
//! The digit algorithms and intermediate bounds are formalised in
//! `Canon.Order` and `Canon.OrderOps`. Zero has no digits.

use std::cmp::Ordering;
use std::fmt::{self, Write};
use std::iter::Product;
use std::ops::{AddAssign, Mul, MulAssign};

const RADIX: u32 = 1_000_000_000;

/// An arbitrary-size natural number. Its default value is zero.
///
/// Used for orders of groups, sizes of orbits and dimensions of spaces.
/// [`Display`](fmt::Display) uses decimal notation.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct Order {
    // Least significant first, with no leading zero limbs.
    limbs: Vec<u32>,
}

impl Order {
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

    /// Returns the value if it fits in a `u128`.
    pub fn to_u128(&self) -> Option<u128> {
        self.limbs.iter().rev().try_fold(0_u128, |value, &limb| {
            value
                .checked_mul(u128::from(RADIX))?
                .checked_add(u128::from(limb))
        })
    }

    /// Returns `self - rhs`, or `None` for a negative result.
    pub fn checked_sub(&self, rhs: &Self) -> Option<Self> {
        if self < rhs {
            return None;
        }
        let mut result = self.clone();
        let mut borrow = 0;
        for (index, limb) in result.limbs.iter_mut().enumerate() {
            let taken = rhs.limbs.get(index).copied().unwrap_or(0) + borrow;
            borrow = u32::from(*limb < taken);
            *limb = *limb + borrow * RADIX - taken;
        }
        debug_assert_eq!(borrow, 0);
        result.trim();
        Some(result)
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    /// Replace the value by `self * factor + addend`, for two full-width words.
    pub(crate) fn mul_add_small(&mut self, factor: u64, addend: u64) {
        if factor == 0 {
            self.limbs.clear();
        } else if factor == 1 && addend == 0 {
            return;
        }
        let radix = u128::from(RADIX);
        let mut carry = u128::from(addend);
        for limb in &mut self.limbs {
            let product = u128::from(*limb) * u128::from(factor) + carry;
            *limb = (product % radix) as u32;
            carry = product / radix;
        }
        while carry != 0 {
            self.limbs.push((carry % radix) as u32);
            carry /= radix;
        }
    }

    /// Divide in place by a positive word and return the remainder.
    pub(crate) fn div_rem_small(&mut self, divisor: u64) -> u64 {
        assert_ne!(divisor, 0, "an order cannot be divided by zero");
        if divisor == 1 {
            return 0;
        }
        let divisor = u128::from(divisor);
        let mut remainder = 0;
        for limb in self.limbs.iter_mut().rev() {
            let dividend = remainder * u128::from(RADIX) + u128::from(*limb);
            *limb = (dividend / divisor) as u32;
            remainder = dividend % divisor;
        }
        self.trim();
        remainder as u64
    }

    pub(crate) fn div_exact_assign(&mut self, divisor: usize) {
        assert_eq!(
            self.div_rem_small(divisor as u64),
            0,
            "the factor must divide the order exactly"
        );
    }

    fn write_decimal(&self, out: &mut impl Write) -> fmt::Result {
        let Some((head, rest)) = self.limbs.split_last() else {
            return out.write_str("0");
        };
        write!(out, "{head}")?;
        for limb in rest.iter().rev() {
            write!(out, "{limb:09}")?;
        }
        Ok(())
    }
}

impl From<u64> for Order {
    fn from(value: u64) -> Self {
        let mut out = Self::zero();
        out.mul_add_small(0, value);
        out
    }
}

impl Ord for Order {
    fn cmp(&self, other: &Self) -> Ordering {
        self.limbs
            .len()
            .cmp(&other.limbs.len())
            .then_with(|| self.limbs.iter().rev().cmp(other.limbs.iter().rev()))
    }
}

impl PartialOrd for Order {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Mul for &Order {
    type Output = Order;

    fn mul(self, rhs: Self) -> Order {
        if self.is_zero() || rhs.is_zero() {
            return Order::zero();
        }
        // Each row finalises one more low digit. A limb product plus an
        // old digit and carry is bounded by RADIX² - 1, which fits u64.
        let mut limbs = vec![0_u32; self.limbs.len() + rhs.limbs.len()];
        let radix = u64::from(RADIX);
        for (shift, &factor) in rhs.limbs.iter().enumerate() {
            let mut carry = 0;
            for (dst, &x) in limbs[shift..].iter_mut().zip(&self.limbs) {
                let t = u64::from(x) * u64::from(factor) + u64::from(*dst) + carry;
                *dst = (t % radix) as u32;
                carry = t / radix;
            }
            limbs[shift + self.limbs.len()] = carry as u32;
        }
        let mut out = Order { limbs };
        out.trim();
        out
    }
}

impl AddAssign<&Self> for Order {
    fn add_assign(&mut self, rhs: &Self) {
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
}

impl MulAssign<usize> for Order {
    fn mul_assign(&mut self, factor: usize) {
        self.mul_add_small(factor as u64, 0);
    }
}

impl Product<usize> for Order {
    fn product<I: Iterator<Item = usize>>(factors: I) -> Self {
        let mut order = Self::one();
        for factor in factors {
            order *= factor;
        }
        order
    }
}

impl fmt::Display for Order {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.width().is_none() && !f.sign_plus() {
            return self.write_decimal(f);
        }
        let mut digits = String::new();
        self.write_decimal(&mut digits)?;
        f.pad_integral(true, "", &digits)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_and_one() {
        let mut zero = Order::default();
        assert_eq!(zero, Order::zero());
        assert_eq!(zero.to_string(), "0");
        zero *= usize::MAX;
        zero.div_exact_assign(usize::MAX);
        assert_eq!(zero, Order::zero());

        let mut one: Order = std::iter::empty::<usize>().product();
        assert_eq!(one, Order::one());
        assert_eq!(one.to_string(), "1");
        one += &zero;
        assert_eq!(one, Order::one());
        one *= 0;
        assert_eq!(one, zero);
    }

    #[test]
    fn addition_propagates_carry_across_limbs() {
        let mut order = Order {
            limbs: vec![RADIX - 1; 3],
        };
        order += &Order::one();
        assert_eq!(order.to_string(), "1000000000000000000000000000");

        let mut sum = Order::one();
        sum += &order;
        assert_eq!(sum.to_string(), "1000000000000000000000000001");
    }

    #[test]
    fn full_width_factors_and_exact_quotients() {
        let max = usize::MAX;
        let smaller = max - 1;
        let mut order: Order = [max, smaller, max].into_iter().product();
        #[cfg(target_pointer_width = "64")]
        assert_eq!(
            order.to_string(),
            "6277101735386680762474659955523912562341090735105509425150"
        );

        order.div_exact_assign(smaller);
        assert_eq!(
            order.to_string(),
            ((max as u128) * (max as u128)).to_string()
        );
        order.div_exact_assign(max);
        assert_eq!(order.to_string(), max.to_string());
        order.div_exact_assign(max);
        assert_eq!(order, Order::one());
    }

    #[test]
    #[should_panic(expected = "the factor must divide the order exactly")]
    fn exact_division_rejects_remainders() {
        Order::one().div_exact_assign(2);
    }

    fn agrees(value: &Order, oracle: u128) {
        assert_eq!(value.to_u128(), Some(oracle));
        assert_eq!(value.to_string(), oracle.to_string());
        assert_eq!(value.is_zero(), oracle == 0);
        assert!(value.limbs.iter().all(|&d| d < RADIX));
        assert_ne!(value.limbs.last(), Some(&0));
    }

    #[test]
    fn word_boundaries_against_u128() {
        let r = u64::from(RADIX);
        let edge = [
            0,
            1,
            2,
            r - 1,
            r,
            r + 1,
            r * r - 1,
            r * r,
            r * r + 1,
            u64::MAX - 1,
            u64::MAX,
        ];
        for a in edge {
            let x = Order::from(a);
            agrees(&x, a.into());
            for b in edge {
                let y = Order::from(b);
                assert_eq!(x.cmp(&y), a.cmp(&b));
                assert_eq!(x.checked_sub(&y), a.checked_sub(b).map(Order::from));
                let product = &x * &y;
                let ab = u128::from(a) * u128::from(b);
                agrees(&product, ab);
                for c in edge {
                    let mut z = x.clone();
                    z.mul_add_small(b, c);
                    let abc = ab + u128::from(c);
                    agrees(&z, abc);
                    let divisor = c.max(1);
                    assert_eq!(
                        u128::from(z.div_rem_small(divisor)),
                        abc % u128::from(divisor)
                    );
                    agrees(&z, abc / u128::from(divisor));
                }
            }
        }
        assert_eq!(format!("{:+05}", Order::from(12)), "+0012");
        assert_eq!(format!("{:>5}", Order::zero()), "    0");
    }

    #[test]
    fn exact_boundary_and_long_borrows() {
        let max = Order::from(u64::MAX);
        let mut largest = &max * &max;
        largest += &max;
        largest += &max;
        agrees(&largest, u128::MAX);
        largest += &Order::one();
        assert_eq!(largest.to_u128(), None);
        agrees(&largest.checked_sub(&Order::one()).unwrap(), u128::MAX);

        // (B^s - 1)^2 = (B^s - 2)B^s + 1, even for long carry chains.
        for s in [1, 2, 3, 10, 123] {
            let all = Order {
                limbs: vec![RADIX - 1; s],
            };
            let mut power = all.clone();
            power += &Order::one();
            assert_eq!(power.checked_sub(&Order::one()), Some(all.clone()));
            let mut expected = vec![0; 2 * s];
            expected[0] = 1;
            expected[s] = RADIX - 2;
            expected[s + 1..].fill(RADIX - 1);
            assert_eq!((&all * &all).limbs, expected);
        }
    }
}
