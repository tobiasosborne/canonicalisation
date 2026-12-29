//! Prime fields below `2^62` and reconstruction from their residues.

use super::natural::Natural;

/// Primes stay below this value, so four products of residues fit `prime * 2^64`.
const PRIME_LIMIT: u64 = 1 << 62;
/// Each prime exceeds `2^PRIME_BITS`.
pub(super) const PRIME_BITS: usize = 61;

/// Arithmetic modulo an odd prime, with residues in Montgomery form.
#[derive(Clone, Copy, Debug)]
pub(super) struct Field {
    prime: u64,
    // -prime^{-1} modulo 2^64.
    negated_inverse: u64,
    // 2^128 modulo prime.
    square: u64,
}

impl Field {
    pub(super) fn new(prime: u64) -> Self {
        assert!(prime % 2 == 1 && prime < PRIME_LIMIT);
        // Each Newton step doubles the number of correct low bits. An odd
        // number is its own inverse modulo 8.
        let mut inverse = prime;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2_u64.wrapping_sub(prime.wrapping_mul(inverse)));
        }
        let radix = (1_u128 << 64) % u128::from(prime);
        Self {
            prime,
            negated_inverse: inverse.wrapping_neg(),
            square: (radix * radix % u128::from(prime)) as u64,
        }
    }

    pub(super) fn prime(&self) -> u64 {
        self.prime
    }

    /// Maps `value < prime * 2^64` to `value / 2^64` modulo the prime.
    fn reduce(&self, value: u128) -> u64 {
        let factor = (value as u64).wrapping_mul(self.negated_inverse);
        let quotient = ((value + u128::from(factor) * u128::from(self.prime)) >> 64) as u64;
        if quotient >= self.prime {
            quotient - self.prime
        } else {
            quotient
        }
    }

    pub(super) fn encode(&self, value: u64) -> u64 {
        self.reduce(u128::from(value % self.prime) * u128::from(self.square))
    }

    pub(super) fn encode_signed(&self, value: i64) -> u64 {
        let residue = self.encode(value.unsigned_abs());
        if value < 0 {
            self.negate(residue)
        } else {
            residue
        }
    }

    pub(super) fn decode(self, residue: u64) -> u64 {
        self.reduce(u128::from(residue))
    }

    pub(super) fn one(&self) -> u64 {
        self.encode(1)
    }

    pub(super) fn negate(&self, value: u64) -> u64 {
        if value == 0 { 0 } else { self.prime - value }
    }

    pub(super) fn add(&self, left: u64, right: u64) -> u64 {
        let sum = left + right;
        if sum >= self.prime {
            sum - self.prime
        } else {
            sum
        }
    }

    pub(super) fn mul(&self, left: u64, right: u64) -> u64 {
        self.reduce(u128::from(left) * u128::from(right))
    }

    pub(super) fn inverse(&self, value: u64) -> u64 {
        assert_ne!(value, 0, "zero has no inverse");
        let mut result = self.one();
        let mut power = value;
        let mut exponent = self.prime - 2;
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = self.mul(result, power);
            }
            power = self.mul(power, power);
            exponent >>= 1;
        }
        result
    }

    /// Returns the inner product of two slices of residues.
    ///
    /// Stops at the end of the shorter slice.
    pub(super) fn dot(&self, left: &[u64], right: &[u64]) -> u64 {
        let length = left.len().min(right.len());
        // Four products add less than `limit`, and the sum stays below `limit`
        // between blocks. That is the bound required by `reduce`.
        let limit = u128::from(self.prime) << 64;
        let mut sum = 0_u128;
        for (left, right) in left[..length].chunks(4).zip(right[..length].chunks(4)) {
            for (&x, &y) in left.iter().zip(right) {
                sum += u128::from(x) * u128::from(y);
            }
            if sum >= limit {
                sum -= limit;
            }
        }
        self.reduce(sum)
    }

    /// Adds `factor * source` to `target` termwise.
    pub(super) fn add_scaled(&self, target: &mut [u64], factor: u64, source: &[u64]) {
        for (value, &term) in target.iter_mut().zip(source) {
            *value = self.add(*value, self.mul(factor, term));
        }
    }
}

/// Returns the largest `count` primes below `2^62` in descending order.
pub(super) fn primes(count: usize) -> Vec<u64> {
    let mut candidate = PRIME_LIMIT - 1;
    let mut primes = Vec::with_capacity(count);
    while primes.len() < count {
        if is_prime(candidate) {
            primes.push(candidate);
        }
        candidate -= 2;
        assert!(candidate > 1 << PRIME_BITS, "too many primes requested");
    }
    primes
}

/// Deterministic Miller-Rabin test for odd integers below `2^62`.
///
/// The first twelve primes are sufficient witnesses for every integer below
/// 318665857834031151167461 (Sorenson and Webster, <https://arxiv.org/abs/1509.00864>).
fn is_prime(value: u64) -> bool {
    const WITNESSES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    if value < 2 {
        return false;
    }
    for witness in WITNESSES {
        if value % witness == 0 {
            return value == witness;
        }
    }
    let field = Field::new(value);
    let one = field.one();
    let minus_one = field.negate(one);
    let shift = (value - 1).trailing_zeros();
    WITNESSES.iter().all(|&witness| {
        let base = field.encode(witness);
        let mut power = one;
        for bit in (shift..u64::BITS).rev() {
            power = field.mul(power, power);
            if (value - 1) >> bit & 1 == 1 {
                power = field.mul(power, base);
            }
        }
        if power == one || power == minus_one {
            return true;
        }
        (1..shift).any(|_| {
            power = field.mul(power, power);
            power == minus_one
        })
    })
}

/// Reconstruction of naturals from residues modulo fixed distinct primes.
pub(super) struct Reconstruction {
    fields: Vec<Field>,
    // `inverses[i]` inverts the product of the first `i` primes modulo prime `i`.
    inverses: Vec<u64>,
}

impl Reconstruction {
    pub(super) fn new(primes: &[u64]) -> Self {
        let fields: Vec<Field> = primes.iter().map(|&prime| Field::new(prime)).collect();
        let inverses = fields
            .iter()
            .enumerate()
            .map(|(index, field)| {
                let product = primes[..index]
                    .iter()
                    .fold(field.one(), |acc, &q| field.mul(acc, field.encode(q)));
                field.inverse(product)
            })
            .collect();
        Self { fields, inverses }
    }

    /// Returns the mixed radix digits of the least natural with these residues.
    ///
    /// Digit `i` has weight equal to the product of the first `i` primes.
    pub(super) fn digits(&self, residues: &[u64]) -> Vec<u64> {
        assert_eq!(residues.len(), self.fields.len());
        let mut digits: Vec<u64> = Vec::with_capacity(residues.len());
        for (index, field) in self.fields.iter().enumerate() {
            // Evaluate the preceding digits modulo this prime by Horner's rule.
            let known = (0..index).rev().fold(0, |acc, earlier| {
                let weight = field.encode(self.fields[earlier].prime);
                field.add(field.mul(acc, weight), field.encode(digits[earlier]))
            });
            let missing = field.add(field.encode(residues[index]), field.negate(known));
            digits.push(field.decode(field.mul(missing, self.inverses[index])));
        }
        digits
    }

    pub(super) fn value(&self, digits: &[u64]) -> Natural {
        let mut value = Natural::zero();
        for (field, &digit) in self.fields.iter().zip(digits).rev() {
            value.mul_add_small(field.prime, digit);
        }
        value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primality_agrees_with_trial_division() {
        for value in 0..20_000_u64 {
            let expected =
                value >= 2 && (2..).take_while(|d| d * d <= value).all(|d| value % d != 0);
            assert_eq!(is_prime(value), expected, "{value}");
        }
        // Strong pseudoprimes to several small bases.
        for value in [3_215_031_751, 3_474_749_660_383, 341_550_071_728_321] {
            assert!(!is_prime(value));
        }
        assert!(is_prime((1 << 61) - 1));
        assert_eq!(primes(3)[0], (1 << 62) - 57);
    }

    #[test]
    fn field_operations_agree_with_wide_remainders() {
        let field = Field::new(primes(1)[0]);
        let p = u128::from(field.prime());
        let mut x = 0x9e37_79b9_7f4a_7c15_u64;
        let mut values = vec![0, 1, field.prime() - 1];
        for _ in 0..200 {
            x = x.wrapping_mul(0xd129_0ff2_36b7_2e45).wrapping_add(0x1337);
            values.push(x % field.prime());
        }
        let encoded: Vec<u64> = values.iter().map(|&v| field.encode(v)).collect();
        for (&value, &residue) in values.iter().zip(&encoded) {
            assert_eq!(field.decode(residue), value);
            if value != 0 {
                assert_eq!(field.mul(residue, field.inverse(residue)), field.one());
            }
        }
        let expected = values
            .iter()
            .fold(0, |acc, &v| (acc + u128::from(v) * u128::from(v) % p) % p);
        assert_eq!(
            u128::from(field.decode(field.dot(&encoded, &encoded))),
            expected
        );
        assert_eq!(field.add(field.encode_signed(-24), field.encode(24)), 0);
    }

    #[test]
    fn reconstruction_recovers_every_small_value() {
        let moduli = [3, 5, 7, 11];
        let reconstruction = Reconstruction::new(&moduli);
        for value in 0..3 * 5 * 7 * 11 {
            let residues: Vec<u64> = moduli.iter().map(|p| value % p).collect();
            let digits = reconstruction.digits(&residues);
            assert_eq!(reconstruction.value(&digits), Natural::from(value));
        }
    }
}
