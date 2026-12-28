//! Exact nonnegative counts for finite groups and their orbits.

use std::fmt;
use std::iter::Product;
use std::ops::{AddAssign, MulAssign};

const RADIX: u32 = 1_000_000_000;

/// An exact count supporting addition and multiplication by `usize` factors.
/// Its default value is zero.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Order {
    // Least significant first, with no leading zero limbs. Zero is empty.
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

    pub(crate) fn div_exact_assign(&mut self, divisor: usize) {
        assert_ne!(divisor, 0, "an order cannot be divided by zero");
        if divisor == 1 {
            return;
        }

        let divisor = divisor as u128;
        let radix = u128::from(RADIX);
        let mut remainder = 0;
        for limb in self.limbs.iter_mut().rev() {
            let dividend = remainder * radix + u128::from(*limb);
            *limb = (dividend / divisor) as u32;
            remainder = dividend % divisor;
        }
        assert_eq!(remainder, 0, "the factor must divide the order exactly");
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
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
        match factor {
            0 => self.limbs.clear(),
            1 => (),
            _ => {
                let factor = factor as u128;
                let radix = u128::from(RADIX);
                let mut carry = 0;
                for limb in &mut self.limbs {
                    let product = u128::from(*limb) * factor + carry;
                    *limb = (product % radix) as u32;
                    carry = product / radix;
                }
                while carry != 0 {
                    self.limbs.push((carry % radix) as u32);
                    carry /= radix;
                }
            }
        }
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
        let Some((head, rest)) = self.limbs.split_last() else {
            return f.write_str("0");
        };
        write!(f, "{head}")?;
        for limb in rest.iter().rev() {
            write!(f, "{limb:09}")?;
        }
        Ok(())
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
}
