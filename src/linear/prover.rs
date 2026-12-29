//! Coefficients that express a vector through the original equations.
//!
//! The selected equations, restricted to the pivot columns, form a
//! nonsingular matrix. One factorisation modulo a prime gives the solution
//! digit by digit (Dixon, *Exact solution of linear equations using p-adic
//! expansions*, 1982). Every answer is checked exactly before it is returned.

use super::field::{Field, Primes, Residues};
use super::system::clear_denominators;
use super::{Comparison, Error, Integer, Quotient, Rational, System, Vector, verify};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

const NONE: u32 = u32::MAX;

/// Produces evidence for equality and inequality in a [`Quotient`].
///
/// Construction factors the selected equations once. Each answer refers only
/// to the caller's equations, see [`Comparison::check`].
///
/// ```
/// use canonicalisation::linear::{Comparison, Prover, System, Vector};
///
/// let mut system = System::new(3);
/// system.push(&Vector::new([(2, 2), (1, -1)]))?;
/// let quotient = system.solve();
/// let prover = Prover::new(&system, &quotient)?;
///
/// let (a, b) = (Vector::unit(1), Vector::new([(2, 2)]));
/// let answer = prover.compare(&a, &b)?;
/// assert_eq!(answer, Comparison::Equal(Vector::new([(0, -1)])));
/// assert!(answer.check(&system, &a, &b));
/// # Ok::<(), canonicalisation::linear::Error>(())
/// ```
pub struct Prover<'a> {
    system: &'a System,
    quotient: &'a Quotient,
    factors: Factors,
    // The selected equations as integers at the pivot positions.
    rows: Vec<Vec<(u32, Integer)>>,
    // Column to pivot position, or NONE.
    positions: Vec<u32>,
}

/// A triangular factorisation modulo a prime, `row i = R_i + sum l_ik R_k`.
struct Factors {
    field: Field,
    // Entries of `R_i` after position `i`, and the inverse of the one there.
    upper: Vec<Vec<(u32, u64)>>,
    inverses: Vec<u64>,
    // The multipliers `l_ik` for `k < i`.
    lower: Vec<Vec<(u32, u64)>>,
}

impl Factors {
    /// Returns `None` if a leading minor vanishes modulo the prime.
    fn new(field: Field, rows: &[Vec<(u32, Integer)>]) -> Option<Self> {
        let size = rows.len();
        let mut entries = vec![0_u128; size];
        let mut seen = vec![false; size];
        let mut factors = Self {
            field,
            upper: Vec::with_capacity(size),
            inverses: Vec::with_capacity(size),
            lower: Vec::with_capacity(size),
        };
        for (i, row) in rows.iter().enumerate() {
            let mut support = Vec::with_capacity(row.len());
            let mut pending = BinaryHeap::new();
            let mut touch = |p: u32, pending: &mut BinaryHeap<Reverse<u32>>| {
                if !std::mem::replace(&mut seen[p as usize], true) {
                    support.push(p);
                    if (p as usize) < i {
                        pending.push(Reverse(p));
                    }
                }
            };
            for (p, value) in row {
                touch(*p, &mut pending);
                entries[*p as usize] = field.encode(value).into();
            }
            // The encoded entries must enter sums with the scale of products.
            for (p, _) in row {
                let entry = &mut entries[*p as usize];
                *entry = field.accumulate(0, *entry as u64, field.one());
            }
            let mut lower = Vec::new();
            while let Some(Reverse(p)) = pending.pop() {
                let k = p as usize;
                let entry = field.reduce(std::mem::take(&mut entries[k]));
                if entry == 0 {
                    continue;
                }
                let multiplier = field.mul(entry, factors.inverses[k]);
                let factor = field.negate(multiplier);
                for &(q, value) in &factors.upper[k] {
                    touch(q, &mut pending);
                    let slot = &mut entries[q as usize];
                    *slot = field.accumulate(*slot, factor, value);
                }
                lower.push((p, multiplier));
            }
            let mut upper = Vec::new();
            let mut pivot = 0;
            for p in support {
                seen[p as usize] = false;
                let entry = field.reduce(std::mem::take(&mut entries[p as usize]));
                if p as usize == i {
                    pivot = entry;
                } else if entry != 0 {
                    upper.push((p, entry));
                }
            }
            if pivot == 0 {
                return None;
            }
            factors.inverses.push(field.invert(pivot));
            factors.upper.push(upper);
            factors.lower.push(lower);
        }
        Some(factors)
    }

    /// Replaces `target` by the residues of `x` with `sum x_i row_i = target`.
    fn solve(&self, target: &mut [u64]) {
        let field = &self.field;
        for i in 0..target.len() {
            if target[i] == 0 {
                continue;
            }
            let value = field.mul(target[i], self.inverses[i]);
            target[i] = value;
            let factor = field.negate(value);
            for &(p, entry) in &self.upper[i] {
                let slot = &mut target[p as usize];
                *slot = field.mul_add(factor, entry, *slot);
            }
        }
        for i in (0..target.len()).rev() {
            if target[i] == 0 {
                continue;
            }
            let factor = field.negate(target[i]);
            for &(k, multiplier) in &self.lower[i] {
                let slot = &mut target[k as usize];
                *slot = field.mul_add(factor, multiplier, *slot);
            }
        }
    }
}

impl<'a> Prover<'a> {
    /// Prepares proofs from the equations that the quotient was computed from.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Foreign`] unless the certificate of the quotient is
    /// valid for this system.
    pub fn new(system: &'a System, quotient: &'a Quotient) -> Result<Self, Error> {
        let certificate = quotient.certificate();
        if system.columns() != quotient.columns() || verify(system, certificate).is_err() {
            return Err(Error::Foreign);
        }
        let mut positions = vec![NONE; system.columns()];
        for (p, &(_, column)) in certificate.pivots.iter().enumerate() {
            positions[column] = p as u32;
        }
        let rows: Vec<Vec<_>> = certificate
            .pivots
            .iter()
            .map(|&(row, _)| {
                let terms = system.view(row);
                let terms = terms.terms().map(|(c, v)| (positions[c], v.clone()));
                terms.filter(|term| term.0 != NONE).collect()
            })
            .collect();
        // The rows are independent, so only finitely many primes fail.
        let factors = Primes::new()
            .find_map(|field| Factors::new(field, &rows))
            .expect("a suitable prime");
        Ok(Self {
            system,
            quotient,
            factors,
            rows,
            positions,
        })
    }

    /// Decides whether two vectors have the same class, with evidence.
    ///
    /// # Errors
    ///
    /// Rejects an entry outside the columns.
    pub fn compare(&self, left: &Vector, right: &Vector) -> Result<Comparison, Error> {
        let difference = left - right;
        Ok(match self.quotient.separate(&difference)? {
            Some(functional) => Comparison::Different(functional),
            None => Comparison::Equal(self.combine(&difference)),
        })
    }

    /// The combination of equations that gives a vector, indexed by row, or
    /// `None` if the class of the vector is not zero.
    ///
    /// The combination uses only the equations selected by the certificate.
    /// As these are independent, it is unique.
    ///
    /// # Errors
    ///
    /// Rejects an entry outside the columns.
    pub fn derive(&self, vector: &Vector) -> Result<Option<Vector>, Error> {
        let zero = self.quotient.normal_form(vector)?.is_zero();
        Ok(zero.then(|| self.combine(vector)))
    }

    /// Solves for a vector that is known to be a combination.
    fn combine(&self, vector: &Vector) -> Vector {
        let (values, denominator) = clear_denominators(vector);
        let mut target = vec![Integer::ZERO; self.rows.len()];
        for ((c, _), value) in vector.terms().iter().zip(values) {
            // The other columns follow, since the vector is a combination.
            if self.positions[*c] != NONE {
                target[self.positions[*c] as usize] = value;
            }
        }
        let field = &self.factors.field;
        let mut residues = Residues::new();
        let mut solution = vec![Vec::new(); self.rows.len()];
        let mut attempt = 1;
        let mut doubtful = 0;
        for digits in 1_usize.. {
            let mut digit: Vec<u64> = target.iter().map(|t| field.encode(t)).collect();
            self.factors.solve(&mut digit);
            for (value, digit) in solution.iter_mut().zip(&mut digit) {
                *digit = field.decode(*digit);
                value.push(0);
                residues.append(value, *digit);
            }
            residues.extend(field.prime());
            self.advance(&mut target, &digit);
            let finished = target.iter().all(Integer::is_zero);
            if digits < attempt && !finished {
                continue;
            }
            attempt = digits + digits.div_ceil(2);
            let Some(answer) = self.reconstruct(&residues, &solution, &denominator, &mut doubtful)
            else {
                continue;
            };
            if self.system.combine(&answer).as_ref() == Ok(vector) {
                return answer;
            }
        }
        unreachable!("the expansion determines the solution")
    }

    /// Replaces `target` by `(target - sum digit_i row_i) / prime`.
    fn advance(&self, target: &mut [Integer], digits: &[u64]) {
        let prime = self.factors.field.prime();
        let mut sums = vec![Some(0_i128); target.len()];
        for (row, &digit) in self.rows.iter().zip(digits) {
            if digit == 0 {
                continue;
            }
            for (p, value) in row {
                let product = value
                    .to_i64()
                    .and_then(|value| i128::from(value).checked_mul(digit.into()));
                let sum = &mut sums[*p as usize];
                *sum = sum.zip(product).and_then(|(s, t)| s.checked_add(t));
            }
        }
        // Entries that overflowed are summed again without a limit.
        let mut large: Vec<_> = sums
            .iter()
            .map(|sum| sum.is_none().then_some(Integer::ZERO))
            .collect();
        if large.iter().any(Option::is_some) {
            for (row, &digit) in self.rows.iter().zip(digits) {
                for (p, value) in row {
                    if let Some(sum) = &mut large[*p as usize] {
                        sum.add_product(value, &digit.into());
                    }
                }
            }
        }
        for ((t, sum), large) in target.iter_mut().zip(sums).zip(large) {
            if sum == Some(0) && t.is_zero() {
                continue;
            }
            *t -= &large.unwrap_or_else(|| sum.unwrap_or(0).into());
            let (quotient, rest) = t.div_rem(&prime.into());
            debug_assert!(rest.is_zero());
            *t = quotient;
        }
    }

    /// Guesses the combination, or returns `None` if this needs more digits.
    fn reconstruct(
        &self,
        residues: &Residues,
        solution: &[Vec<u64>],
        scale: &Integer,
        doubtful: &mut usize,
    ) -> Option<Vector> {
        if let Some(value) = solution.get(*doubtful) {
            residues.fraction(value, &mut Integer::ONE.clone())?;
        }
        let pivots = &self.quotient.certificate().pivots;
        let mut common = Integer::ONE;
        let mut terms: Vec<(usize, Integer, Integer)> = Vec::new();
        for (i, value) in solution.iter().enumerate() {
            if value.iter().all(|&limb| limb == 0) {
                continue;
            }
            let Some((numerator, _)) = residues.fraction(value, &mut common) else {
                *doubtful = i;
                return None;
            };
            terms.push((pivots[i].0, numerator, common.clone()));
        }
        // The selected rows were multiplied by their denominators.
        Some(Vector::new(terms.into_iter().map(|(row, n, d)| {
            let view = self.system.view(row);
            (row, Rational::new(&n * view.denominator, &d * scale))
        })))
    }
}
