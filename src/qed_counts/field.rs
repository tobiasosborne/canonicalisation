//! Prime fields below `2^62`, truncated power series and residue reconstruction.

use super::Natural;

const PRIME_LIMIT: u64 = 1 << 62;
/// Every prime used here exceeds this power of two.
pub(super) const PRIME_BITS: usize = 61;

/// Arithmetic modulo an odd prime. Residues are multiplied by `2^64`.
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
        assert!(prime % 2 == 1 && (3..PRIME_LIMIT).contains(&prime));
        // Newton's iteration, correct to 3 bits at the start since x * x = 1
        // modulo 8 for every odd x, and to 96 bits after five doublings.
        let inverse = (0..5).fold(prime, |x, _| {
            x.wrapping_mul(2_u64.wrapping_sub(prime.wrapping_mul(x)))
        });
        let radix = (1_u128 << 64) % u128::from(prime);
        Self {
            prime,
            negated_inverse: inverse.wrapping_neg(),
            square: (radix * radix % u128::from(prime)) as u64,
        }
    }

    /// Divides `value < prime * 2^64` by `2^64`. The result is reduced.
    fn reduce(self, value: u128) -> u64 {
        let factor = (value as u64).wrapping_mul(self.negated_inverse);
        let quotient = (value + u128::from(factor) * u128::from(self.prime)) >> 64;
        self.wrap(quotient as u64)
    }

    /// Reduces a value below twice the prime.
    fn wrap(self, value: u64) -> u64 {
        if value >= self.prime {
            value - self.prime
        } else {
            value
        }
    }

    pub(super) fn encode(self, value: u64) -> u64 {
        self.reduce(u128::from(value % self.prime) * u128::from(self.square))
    }

    pub(super) fn decode(self, residue: u64) -> u64 {
        self.reduce(u128::from(residue))
    }

    pub(super) fn one(self) -> u64 {
        self.encode(1)
    }

    pub(super) fn neg(self, value: u64) -> u64 {
        self.wrap(self.prime - value)
    }

    pub(super) fn add(self, left: u64, right: u64) -> u64 {
        self.wrap(left + right)
    }

    pub(super) fn sub(self, left: u64, right: u64) -> u64 {
        self.wrap(left + self.prime - right)
    }

    pub(super) fn mul(self, left: u64, right: u64) -> u64 {
        self.reduce(u128::from(left) * u128::from(right))
    }

    fn pow(self, base: u64, exponent: u64) -> u64 {
        (0..u64::BITS - exponent.leading_zeros())
            .rev()
            .fold(self.one(), |power, bit| {
                let power = self.mul(power, power);
                if exponent >> bit & 1 == 1 {
                    self.mul(power, base)
                } else {
                    power
                }
            })
    }

    pub(super) fn inverse(self, value: u64) -> u64 {
        assert_ne!(value, 0, "zero has no inverse");
        self.pow(value, self.prime - 2)
    }

    /// The inner product of two slices of equal length.
    pub(super) fn dot(self, left: &[u64], right: &[u64]) -> u64 {
        assert_eq!(left.len(), right.len());
        // Four products add less than `limit`, and the sum is below `limit`
        // between blocks. So it stays below `2 * limit < 2^127`.
        let limit = u128::from(self.prime) << 64;
        let mut sum = 0_u128;
        for (left, right) in left.chunks(4).zip(right.chunks(4)) {
            for (&x, &y) in left.iter().zip(right) {
                sum += u128::from(x) * u128::from(y);
            }
            if sum >= limit {
                sum -= limit;
            }
        }
        self.reduce(sum)
    }
}

/// The largest `count` primes below `2^62` in descending order.
pub(super) fn primes(count: usize) -> Vec<u64> {
    let found: Vec<u64> = (1 << PRIME_BITS..PRIME_LIMIT)
        .rev()
        .step_by(2)
        .filter(|&candidate| is_prime(candidate))
        .take(count)
        .collect();
    assert_eq!(found.len(), count, "too many primes requested");
    found
}

/// Miller-Rabin for integers below `2^62`.
///
/// The first twelve primes suffice as bases for every integer below
/// 318665857834031151167461 (Sorenson and Webster, <https://arxiv.org/abs/1509.00864>).
fn is_prime(value: u64) -> bool {
    const BASES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    if let Some(divisor) = BASES.iter().find(|&&base| value % base == 0) {
        return value == *divisor;
    }
    if value < 2 {
        return false;
    }
    let field = Field::new(value);
    let minus_one = field.neg(field.one());
    let twos = (value - 1).trailing_zeros();
    BASES.iter().all(|&base| {
        let mut power = field.pow(field.encode(base), (value - 1) >> twos);
        power == field.one()
            || (0..twos).any(|_| {
                let found = power == minus_one;
                power = field.mul(power, power);
                found
            })
    })
}

/// A power series truncated by a [`Ring`]. The empty vector is zero.
pub(super) type Series = Vec<u64>;

/// Power series modulo a prime and modulo a positive power of the variable.
#[derive(Clone, Copy, Debug)]
pub(super) struct Ring {
    pub(super) field: Field,
    /// Number of coefficients kept.
    pub(super) len: usize,
}

impl Ring {
    pub(super) fn one(self) -> Series {
        let mut series = vec![0; self.len];
        series[0] = self.field.one();
        series
    }

    pub(super) fn add_assign(self, target: &mut Series, other: &[u64]) {
        self.combine(target, other, Field::add);
    }

    pub(super) fn sub_assign(self, target: &mut Series, other: &[u64]) {
        self.combine(target, other, Field::sub);
    }

    fn combine(self, target: &mut Series, other: &[u64], op: fn(Field, u64, u64) -> u64) {
        if other.is_empty() {
            return;
        }
        target.resize(self.len, 0);
        for (x, &y) in target.iter_mut().zip(other) {
            *x = op(self.field, *x, y);
        }
    }

    pub(super) fn scale(self, series: &[u64], factor: u64) -> Series {
        series.iter().map(|&x| self.field.mul(x, factor)).collect()
    }

    /// Multiplies by the variable.
    pub(super) fn shift(self, mut series: Series) -> Series {
        if !series.is_empty() {
            series.pop();
            series.insert(0, 0);
        }
        series
    }

    pub(super) fn mul(self, left: &[u64], right: &[u64]) -> Series {
        if left.is_empty() || right.is_empty() {
            return Series::new();
        }
        let reversed: Vec<u64> = right.iter().rev().copied().collect();
        (1..=self.len)
            .map(|terms| {
                self.field
                    .dot(&left[..terms], &reversed[self.len - terms..])
            })
            .collect()
    }

    /// Inverts a series with constant term one.
    pub(super) fn inverse(self, series: &[u64]) -> Series {
        assert_eq!(series.first(), Some(&self.field.one()), "not normalised");
        // Coefficient k of the result is stored at position len - 1 - k.
        let mut reversed = vec![0; self.len];
        reversed[self.len - 1] = self.field.one();
        for k in 1..self.len {
            let sum = self
                .field
                .dot(&series[1..=k], &reversed[self.len - k..self.len]);
            reversed[self.len - 1 - k] = self.field.neg(sum);
        }
        reversed.reverse();
        reversed
    }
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

    /// Returns the least natural with these residues, which are not encoded.
    ///
    /// The last prime confirms the others. Panics unless the value is below
    /// the product of the primes before it.
    pub(super) fn confirmed(&self, residues: &[u64]) -> Natural {
        assert_eq!(residues.len(), self.fields.len());
        // Mixed radix digits. Digit i has weight equal to the product of the
        // first i primes.
        let mut digits: Vec<u64> = Vec::with_capacity(residues.len());
        for ((&field, &inverse), &residue) in self.fields.iter().zip(&self.inverses).zip(residues) {
            let known = self
                .fields
                .iter()
                .zip(&digits)
                .rev()
                .fold(0, |acc, (earlier, &digit)| {
                    let weight = field.encode(earlier.prime);
                    field.add(field.mul(acc, weight), field.encode(digit))
                });
            let missing = field.sub(field.encode(residue), known);
            digits.push(field.decode(field.mul(missing, inverse)));
        }
        assert_eq!(digits.last(), Some(&0), "the confirming prime disagrees");
        let mut value = Natural::zero();
        for (field, &digit) in self.fields.iter().zip(&digits).rev() {
            value.mul_add_small(field.prime, digit);
        }
        value
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn samples(modulus: u64, count: usize) -> Vec<u64> {
        let mut x = 0x9e37_79b9_7f4a_7c15_u64;
        let mut values = vec![0, 1, 2, modulus - 2, modulus - 1];
        values.resize_with(count, || {
            x = x.wrapping_mul(0xd129_0ff2_36b7_2e45).wrapping_add(0x1337);
            x % modulus
        });
        values
    }

    #[test]
    fn primality_agrees_with_trial_division() {
        for value in 0..20_000_u64 {
            let expected =
                value >= 2 && (2..).take_while(|d| d * d <= value).all(|d| value % d != 0);
            assert_eq!(is_prime(value), expected, "{value}");
        }
        // Strong pseudoprimes to the first few bases.
        for value in [3_215_031_751, 3_474_749_660_383, 341_550_071_728_321] {
            assert!(!is_prime(value));
        }
        assert!(is_prime((1 << 61) - 1));
        assert_eq!(primes(2), [(1 << 62) - 57, (1 << 62) - 87]);
    }

    #[test]
    fn field_operations_agree_with_wide_remainders() {
        for p in [3, 1_000_003, (1 << 61) - 1, primes(1)[0]] {
            let (field, wide) = (Field::new(p), u128::from(p));
            let values = samples(p, 60);
            let codes: Vec<u64> = values.iter().map(|&v| field.encode(v)).collect();
            for (&x, &a) in values.iter().zip(&codes) {
                assert_eq!(field.decode(a), x % p);
                assert_eq!(field.add(a, field.neg(a)), 0);
                if x % p != 0 {
                    assert_eq!(field.mul(a, field.inverse(a)), field.one());
                }
                for (&y, &b) in values.iter().zip(&codes) {
                    let (x, y) = (u128::from(x), u128::from(y));
                    let decode = |v| u128::from(field.decode(v));
                    assert_eq!(decode(field.mul(a, b)), x * y % wide);
                    assert_eq!(decode(field.add(a, b)), (x + y) % wide);
                    assert_eq!(decode(field.sub(a, b)), (x + wide - y % wide) % wide);
                }
            }
            // Every length near the block size, at the largest residues.
            for len in 0..=codes.len() {
                let expected = values[..len]
                    .iter()
                    .fold(0, |acc, &v| (acc + u128::from(v) * u128::from(v)) % wide);
                let dot = field.dot(&codes[..len], &codes[..len]);
                assert_eq!(u128::from(field.decode(dot)), expected);
                let top = vec![p - 1; len];
                let expected = u128::from(p - 1) * u128::from(p - 1) % wide * len as u128 % wide;
                let raw = field.dot(&top, &top);
                // The raw result carries one factor of 2^-64.
                assert_eq!(u128::from(field.mul(raw, field.square)), expected);
            }
        }
    }

    #[test]
    fn series_products_and_inverses() {
        let field = Field::new(primes(1)[0]);
        for len in 1..12 {
            let ring = Ring { field, len };
            let mut x = samples(1 << 40, len + 1);
            x.remove(0);
            let y: Vec<u64> = x.iter().rev().copied().collect();
            let mut expected = vec![0; len];
            for i in 0..len {
                for j in 0..len - i {
                    expected[i + j] = field.add(expected[i + j], field.mul(x[i], y[j]));
                }
            }
            assert_eq!(ring.mul(&x, &y), expected);
            assert_eq!(ring.mul(&x, &ring.one()), x);
            assert_eq!(ring.mul(&x, &[]), []);
            x[0] = field.one();
            assert_eq!(ring.mul(&x, &ring.inverse(&x)), ring.one());
            assert_eq!(ring.shift(x.clone())[1..], x[..len - 1]);
        }
    }

    #[test]
    fn reconstruction_recovers_every_value_below_the_bound() {
        let reconstruction = Reconstruction::new(&[7, 5, 11, 13]);
        for value in 0..7 * 5 * 11 {
            let residues = [value % 7, value % 5, value % 11, value % 13];
            assert_eq!(reconstruction.confirmed(&residues), Natural::from(value));
        }
    }

    #[test]
    #[should_panic(expected = "the confirming prime disagrees")]
    fn a_corrupted_residue_is_rejected() {
        Reconstruction::new(&[7, 5, 11, 13]).confirmed(&[4, 4, 4, 5]);
    }
}
