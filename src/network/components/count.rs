//! Exact group orders kept as products of powers and factorials.

use std::collections::BTreeMap;
use std::fmt;

use crate::order::Order;

/// An exact positive integer `∏ b^e · ∏ m!^k`.
///
/// The orders of large networks have millions of digits. This form grows only
/// with the number of distinct factors. Equality compares the numbers, not
/// their factorisations.
#[derive(Clone, Debug, Default)]
pub struct SymbolicOrder {
    powers: BTreeMap<usize, u128>,
    factorials: BTreeMap<usize, u128>,
}

impl SymbolicOrder {
    /// Returns one.
    pub fn one() -> Self {
        Self::default()
    }

    /// Multiplies by `base^exponent`.
    ///
    /// # Panics
    /// Panics if `base` is zero, which is never a group order.
    pub fn multiply_power(&mut self, base: usize, exponent: u128) {
        assert_ne!(base, 0, "a group order is positive");
        if base > 1 && exponent > 0 {
            *self.powers.entry(base).or_default() += exponent;
        }
    }

    /// Multiplies by `(count!)^exponent`.
    pub fn multiply_factorial(&mut self, count: usize, exponent: u128) {
        if count > 1 && exponent > 0 {
            *self.factorials.entry(count).or_default() += exponent;
        }
    }

    /// Multiplies by `other^exponent`.
    pub fn multiply(&mut self, other: &Self, exponent: u128) {
        for (&base, &power) in &other.powers {
            self.multiply_power(base, power * exponent);
        }
        for (&count, &power) in &other.factorials {
            self.multiply_factorial(count, power * exponent);
        }
    }

    /// Returns the factors `(b, e)` of the form `b^e`, by increasing `b`.
    pub fn powers(&self) -> impl Iterator<Item = (usize, u128)> + '_ {
        self.powers
            .iter()
            .map(|(&base, &exponent)| (base, exponent))
    }

    /// Returns the factors `(m, k)` of the form `(m!)^k`, by increasing `m`.
    pub fn factorials(&self) -> impl Iterator<Item = (usize, u128)> + '_ {
        self.factorials
            .iter()
            .map(|(&count, &power)| (count, power))
    }

    /// Returns the exponent of every prime divisor, by increasing prime.
    pub fn primes(&self) -> BTreeMap<usize, u128> {
        let mut primes: BTreeMap<usize, u128> = BTreeMap::new();
        for (&base, &exponent) in &self.powers {
            let mut rest = base;
            let mut divisor = 2;
            while divisor <= rest / divisor {
                while rest % divisor == 0 {
                    *primes.entry(divisor).or_default() += exponent;
                    rest /= divisor;
                }
                divisor += 1;
            }
            if rest > 1 {
                *primes.entry(rest).or_default() += exponent;
            }
        }
        if let Some((&largest, _)) = self.factorials.last_key_value() {
            for prime in primes_up_to(largest) {
                let mut exponent = 0;
                for (&count, &power) in self.factorials.range(prime..) {
                    let mut quotient = count;
                    while quotient > 0 {
                        quotient /= prime;
                        exponent += quotient as u128 * power;
                    }
                }
                *primes.entry(prime).or_default() += exponent;
            }
        }
        primes
    }

    /// Returns `self / divisor` if the quotient is an integer. The result is a
    /// product of prime powers.
    pub fn divide(&self, divisor: &Self) -> Option<Self> {
        let mut powers = self.primes();
        for (prime, exponent) in divisor.primes() {
            let left = powers.get_mut(&prime)?;
            *left = left.checked_sub(exponent)?;
        }
        powers.retain(|_, exponent| *exponent > 0);
        Some(Self {
            powers,
            factorials: BTreeMap::new(),
        })
    }

    /// Multiplies everything out. The time grows with the square of the number
    /// of digits, so check the exponents first.
    pub fn expand(&self) -> Order {
        let mut order = Order::one();
        for (&base, &exponent) in &self.powers {
            for _ in 0..exponent {
                order *= base;
            }
        }
        for (&count, &power) in &self.factorials {
            for _ in 0..power {
                for factor in 2..=count {
                    order *= factor;
                }
            }
        }
        order
    }
}

impl PartialEq for SymbolicOrder {
    fn eq(&self, other: &Self) -> bool {
        (self.powers == other.powers && self.factorials == other.factorials)
            || self.primes() == other.primes()
    }
}

impl Eq for SymbolicOrder {}

impl FromIterator<usize> for SymbolicOrder {
    /// Multiplies the factors.
    fn from_iter<I: IntoIterator<Item = usize>>(factors: I) -> Self {
        let mut order = Self::one();
        for factor in factors {
            order.multiply_power(factor, 1);
        }
        order
    }
}

impl fmt::Display for SymbolicOrder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        let factors = [(&self.powers, ""), (&self.factorials, "!")];
        for (map, mark) in factors {
            for (base, exponent) in map {
                if !std::mem::take(&mut first) {
                    f.write_str(" * ")?;
                }
                write!(f, "{base}{mark}")?;
                if *exponent > 1 {
                    write!(f, "^{exponent}")?;
                }
            }
        }
        if first {
            f.write_str("1")?;
        }
        Ok(())
    }
}

fn primes_up_to(limit: usize) -> impl Iterator<Item = usize> {
    let mut composite = vec![false; limit + 1];
    for number in 2..=limit {
        if composite[number] || number > limit / number {
            continue;
        }
        for multiple in (number * number..=limit).step_by(number) {
            composite[multiple] = true;
        }
    }
    (2..=limit).filter(move |&number| !composite[number])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_do_not_depend_on_the_factorisation() {
        let mut a = SymbolicOrder::one();
        a.multiply_factorial(6, 2);
        a.multiply_power(7, 1);
        let b: SymbolicOrder = [720, 720, 7].into_iter().collect();
        assert_eq!(a, b);
        assert_eq!(a.expand(), b.expand());
        assert_eq!(a.to_string(), "7 * 6!^2");
        assert_eq!(b.to_string(), "7 * 720^2");
        assert_eq!(a.divide(&b), Some(SymbolicOrder::one()));
        assert_eq!(SymbolicOrder::one().to_string(), "1");
        assert_eq!(SymbolicOrder::one().divide(&b), None);
        assert_ne!(a, [720, 720, 5].into_iter().collect());
    }

    #[test]
    fn quotients_are_exact() {
        let mut a = SymbolicOrder::one();
        a.multiply_factorial(1000, 1);
        let mut b = SymbolicOrder::one();
        b.multiply_factorial(998, 1);
        assert_eq!(a.divide(&b).unwrap().expand().to_string(), "999000");
        let mut huge = SymbolicOrder::one();
        huge.multiply_factorial(1_000_000, 1);
        let mut other = SymbolicOrder::one();
        other.multiply_factorial(999_999, 1);
        other.multiply_power(1_000_000, 1);
        assert_eq!(huge, other);
    }
}
