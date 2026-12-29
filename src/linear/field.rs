//! Prime fields below `2^62` for discovery, and the way back to fractions.

use super::Integer;
use super::limbs;

/// Primes stay below this value.
const LIMIT: u64 = 1 << 62;

/// Arithmetic modulo an odd prime, with residues in Montgomery form.
#[derive(Clone, Copy, Debug)]
pub(super) struct Field {
    prime: u64,
    // -prime^{-1} modulo 2^64.
    negated_inverse: u64,
    // 2^64 and 2^128 modulo the prime.
    one: u64,
    square: u64,
}

impl Field {
    fn new(prime: u64) -> Self {
        debug_assert!(prime % 2 == 1 && prime < LIMIT);
        // An odd number is its own inverse modulo 8. Each Newton step doubles
        // the number of correct bits.
        let mut inverse = prime;
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2_u64.wrapping_sub(prime.wrapping_mul(inverse)));
        }
        let one = ((1_u128 << 64) % u128::from(prime)) as u64;
        Self {
            prime,
            negated_inverse: inverse.wrapping_neg(),
            one,
            square: (u128::from(one) * u128::from(one) % u128::from(prime)) as u64,
        }
    }

    pub(super) fn prime(&self) -> u64 {
        self.prime
    }

    pub(super) fn one(&self) -> u64 {
        self.one
    }

    /// Adds the product of two residues to an unreduced sum.
    ///
    /// Sums start at zero and stay below `prime * 2^63 < 2^125`. Use
    /// [`Self::reduce`] to obtain the residue of the sum.
    #[inline]
    pub(super) fn accumulate(&self, sum: u128, a: u64, b: u64) -> u128 {
        let limit = u128::from(self.prime) << 63;
        // The product is below `prime * 2^62`, so one subtraction suffices.
        let sum = sum.wrapping_add(u128::from(a) * u128::from(b));
        if sum >= limit { sum - limit } else { sum }
    }

    /// Maps `value < prime * 2^64` to `value / 2^64`.
    #[inline]
    pub(super) fn reduce(&self, value: u128) -> u64 {
        let factor = (value as u64).wrapping_mul(self.negated_inverse);
        let quotient = ((value + u128::from(factor) * u128::from(self.prime)) >> 64) as u64;
        if quotient >= self.prime {
            quotient - self.prime
        } else {
            quotient
        }
    }

    #[inline]
    pub(super) fn mul(&self, a: u64, b: u64) -> u64 {
        self.reduce(u128::from(a) * u128::from(b))
    }

    /// Returns `a * b + c`.
    #[inline]
    pub(super) fn mul_add(&self, a: u64, b: u64, c: u64) -> u64 {
        let sum = self.mul(a, b) + c;
        if sum >= self.prime {
            sum - self.prime
        } else {
            sum
        }
    }

    #[inline]
    pub(super) fn negate(&self, a: u64) -> u64 {
        if a == 0 { 0 } else { self.prime - a }
    }

    pub(super) fn encode(&self, value: &Integer) -> u64 {
        self.encode_word(value.residue(self.prime))
    }

    /// Encodes a residue below the prime.
    pub(super) fn encode_word(&self, value: u64) -> u64 {
        self.mul(value, self.square)
    }

    pub(super) fn decode(&self, value: u64) -> u64 {
        self.reduce(u128::from(value))
    }

    fn pow(&self, mut base: u64, mut exponent: u64) -> u64 {
        let mut result = self.one;
        while exponent != 0 {
            if exponent & 1 == 1 {
                result = self.mul(result, base);
            }
            base = self.mul(base, base);
            exponent >>= 1;
        }
        result
    }

    /// The inverse of a nonzero element.
    pub(super) fn invert(&self, value: u64) -> u64 {
        debug_assert_ne!(value, 0);
        self.pow(value, self.prime - 2)
    }
}

fn is_prime(n: u64) -> bool {
    const BASES: [u64; 12] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37];
    if BASES.iter().any(|&p| n % p == 0) {
        return BASES.contains(&n);
    }
    // Miller-Rabin with these bases decides every 64-bit number (Sorenson
    // and Webster 2017).
    let field = Field::new(n);
    let minus_one = field.negate(field.one);
    let twos = (n - 1).trailing_zeros();
    BASES.iter().all(|&base| {
        let mut x = field.pow(field.encode_word(base), (n - 1) >> twos);
        x == field.one
            || (0..twos).any(|_| {
                let found = x == minus_one;
                x = field.mul(x, x);
                found
            })
    })
}

/// The leading binary digits of pi. Primes next to a power of two would let
/// the powers of two in ordinary equations pass for small numbers.
const START: u64 = 0x3243_f6a8_885a_308d;

/// Fields for the primes up to [`START`], in descending order.
///
/// A prime that is unsuited to a system only costs time.
#[derive(Clone, Debug)]
pub(super) struct Primes(u64);

impl Primes {
    pub(super) fn new() -> Self {
        Self(START + 2)
    }
}

impl Iterator for Primes {
    type Item = Field;

    fn next(&mut self) -> Option<Field> {
        loop {
            self.0 -= 2;
            if is_prime(self.0) {
                return Some(Field::new(self.0));
            }
        }
    }
}

/// Residue classes modulo a product of distinct primes.
///
/// Values are kept in mixed form, so adding a prime costs one word operation
/// per limb and value.
#[derive(Clone, Debug)]
pub(super) struct Residues {
    modulus: Vec<u64>,
    bits: usize,
}

impl Residues {
    pub(super) fn new() -> Self {
        Self {
            modulus: vec![1],
            bits: 1,
        }
    }

    /// Prepares the step from this modulus `M` to `M * prime`.
    pub(super) fn step(&self, field: &Field) -> Step {
        let residue = field.encode_word(limbs::rem_word(&self.modulus, field.prime()));
        Step {
            field: *field,
            inverse: field.invert(residue),
        }
    }

    /// Changes a class modulo `M` to one modulo `M * prime` that also has the
    /// given Montgomery residue. There must be a limb for every prime.
    pub(super) fn lift(&self, step: &Step, value: &mut [u64], residue: u64) {
        let field = &step.field;
        let old = field.encode_word(limbs::rem_word(value, field.prime()));
        let digit = field.mul(
            field.mul_add(field.one(), residue, field.negate(old)),
            step.inverse,
        );
        self.append(value, field.decode(digit));
    }

    /// Changes a class modulo `M` by a multiple of `M`, for a modulus that
    /// grows by a repeated prime.
    pub(super) fn append(&self, value: &mut [u64], digit: u64) {
        if digit != 0 {
            limbs::add_multiple(value, &self.modulus, digit);
        }
    }

    pub(super) fn extend(&mut self, prime: u64) {
        limbs::mul_add_word(&mut self.modulus, prime, 0);
        self.bits = limbs::bits(&self.modulus);
    }

    /// Whether a numerator and a denominator with this many bits in total are
    /// far below what a random class would show.
    ///
    /// The margin grows with the modulus. Therefore only finitely many moduli
    /// admit a wrong fraction, see lemma 6 of the proof. The final answer is
    /// checked exactly in any case.
    fn convincing(&self, bits: usize) -> bool {
        bits + 24 + self.bits / 16 < self.bits
    }

    /// The representative of least magnitude of `factor * value`, if it is
    /// convincingly small.
    fn small_multiple(&self, value: &[u64], factor: &Integer) -> Option<Integer> {
        let mut rest = factor.with_limbs(|_, factor| limbs::mul(value, factor));
        limbs::div_assign_rem(&mut rest, &self.modulus);
        let mut negative = false;
        if limbs::bits(&rest) + 1 >= self.bits {
            let mut other = self.modulus.clone();
            limbs::sub_assign(&mut other, &rest);
            rest = other;
            negative = true;
        }
        self.convincing(limbs::bits(&rest) + factor.bits())
            .then(|| Integer::from_limbs(negative, rest))
    }

    /// Finds `n / d` with small `n` and `d` in the class of `value`.
    ///
    /// `denominator` is a guess for `d`. On success it is replaced by a
    /// multiple of itself and `d`, and the numerator over that multiple is
    /// returned.
    pub(super) fn fraction(
        &self,
        value: &[u64],
        denominator: &mut Integer,
    ) -> Option<(Integer, Option<Integer>)> {
        if let Some(numerator) = self.small_multiple(value, denominator) {
            return Some((numerator, None));
        }
        // Clear the known part first. What remains has a smaller denominator.
        let mut scaled = denominator.with_limbs(|_, d| limbs::mul(value, d));
        limbs::div_assign_rem(&mut scaled, &self.modulus);
        let (numerator, extra, negative) = self.shortest(&scaled)?;
        let extra = Integer::from_limbs(false, extra);
        let numerator = Integer::from_limbs(negative, numerator);
        if !self.convincing(numerator.bits() + extra.bits() + denominator.bits()) {
            return None;
        }
        *denominator = &*denominator * &extra;
        Some((numerator, Some(extra)))
    }

    /// A pair `(n, d, sign)` with `n = ±d * value` and small `n * d`.
    fn shortest(&self, value: &[u64]) -> Option<(Vec<u64>, Vec<u64>, bool)> {
        if let (&[modulus], &[value]) = (self.modulus.as_slice(), value) {
            // The largest quotient follows the pair with the least product
            // (Monagan, ISSAC 2004).
            let (mut a, mut b) = (modulus, value);
            let (mut u, mut v) = (0_u64, 1_u64);
            let mut negative = false;
            let mut best = (0, 0, 0, false);
            while b != 0 {
                let quotient = a / b;
                if quotient > best.0 {
                    best = (quotient, b, v, negative);
                }
                (a, b) = (b, a % b);
                (u, v) = (v, u + quotient * v);
                negative = !negative;
            }
            return Some((vec![best.1], vec![best.2], best.3));
        }
        let (n, d, negative) = limbs::half_euclid(&self.modulus, value, self.bits / 2);
        (!n.is_empty() && limbs::gcd(&n, &d) == [1]).then_some((n, d, negative))
    }
}

/// Precomputed data for [`Residues::lift`].
pub(super) struct Step {
    field: Field,
    inverse: u64,
}

#[cfg(test)]
mod tests {
    use super::super::Rational;
    use super::*;

    #[test]
    fn descending_primes() {
        let primes: Vec<_> = Primes::new().take(3).map(|f| f.prime()).collect();
        assert!(primes.is_sorted_by(|a, b| a > b));
        assert!(primes[0] <= START && START - primes[2] < 1_000);
        // The three largest primes below 2^62.
        let top = (1..=117).filter(|gap| gap % 2 == 1 && is_prime(LIMIT - gap));
        assert_eq!(top.collect::<Vec<_>>(), [57, 87, 117]);
        let small: Vec<_> = (3..200).step_by(2).filter(|&n| is_prime(n)).collect();
        let sieve: Vec<_> = (3..200_u64)
            .step_by(2)
            .filter(|n| (2..*n).all(|d| n % d != 0))
            .collect();
        assert_eq!(small, sieve);
    }

    #[test]
    fn field_laws() {
        let field = Primes::new().next().unwrap();
        for value in [1_i64, -1, 2, i64::MIN, i64::MAX, 123_456_789] {
            let x = field.encode(&value.into());
            assert_eq!(field.mul(x, field.invert(x)), field.one());
            assert_eq!(field.mul_add(field.one(), x, field.negate(x)), 0);
            let decoded = u128::from(field.decode(x));
            let expected = i128::from(value).rem_euclid(i128::from(field.prime()));
            assert_eq!(decoded, expected as u128);
        }
    }

    /// Residues of a common row of fractions determine them.
    #[test]
    fn reconstruct_rows() {
        let big: Integer = "123456789012345678901234567890".parse().unwrap();
        let rows = [
            vec![Rational::new(1, 3), Rational::new(-5, 6), Rational::ZERO],
            vec![Rational::from(7), Rational::new(1, 2), Rational::new(-1, 9)],
            vec![
                Rational::new(-22, 7),
                Rational::new(1, 49),
                Rational::from(-1),
            ],
            vec![
                Rational::new(big.clone(), 77),
                Rational::new(-1, big.clone()),
                Rational::new(5, 11),
            ],
            vec![Rational::new(i64::MAX, i64::MAX - 1), Rational::ONE],
        ];
        for row in rows {
            let mut residues = Residues::new();
            let mut values = vec![[0; 12]; row.len()];
            let mut found = None;
            for field in Primes::new().take(12) {
                let step = residues.step(&field);
                for (value, target) in values.iter_mut().zip(&row) {
                    let residue = field.mul(
                        field.encode(target.numerator()),
                        field.invert(field.encode(target.denominator())),
                    );
                    residues.lift(&step, value, residue);
                }
                residues.extend(field.prime());
                let mut denominator = Integer::ONE;
                let mut numerators: Vec<Integer> = Vec::new();
                let ok = values.iter().all(|value| {
                    let Some((n, extra)) = residues.fraction(value, &mut denominator) else {
                        return false;
                    };
                    if let Some(extra) = extra {
                        numerators.iter_mut().for_each(|m| *m *= &extra);
                    }
                    numerators.push(n);
                    true
                });
                if ok {
                    found = Some((numerators, denominator));
                    break;
                }
            }
            let (numerators, denominator) = found.expect("enough primes");
            let answer: Vec<_> = numerators
                .into_iter()
                .map(|n| Rational::new(n, denominator.clone()))
                .collect();
            assert_eq!(answer, row);
        }
    }
}
