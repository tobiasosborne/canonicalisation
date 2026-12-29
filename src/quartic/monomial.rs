//! Convert a split rational basis to independent ordinary contractions.
//! Each row is a dual coordinate on the binary pairing words. Pivoting
//! changes dual coordinates and leaves the quotient kernel unchanged.

use super::{CurvatureBasis, Topology};
use std::fmt;

mod ordinary;

pub use ordinary::OrdinaryBasis;

/// The optional monomial conversion stores a dense matrix on binary words.
pub const MAX_MONOMIAL_DEGREE: usize = 9;

/// Failures of the conversion to ordinary contractions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MonomialError {
    /// The matrix of [`CurvatureBasis::monomial_basis`] would exceed the
    /// supported degree.
    Degree(usize),
    /// The exact result does not fit. A primitive row of
    /// [`CurvatureBasis::monomial_basis`] needs more than 64 bits, or a
    /// coefficient of [`OrdinaryBasis::solve`] needs more than 62 bits, or its
    /// check by a common denominator needs more than 128 bits.
    Overflow,
    /// The coordinate functionals do not have full row rank, or the number of
    /// supplied coordinates differs from the dimension.
    Rank,
}

impl fmt::Display for MonomialError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Degree(n) => write!(f, "monomial degree {n} exceeds {MAX_MONOMIAL_DEGREE}"),
            Self::Overflow => write!(f, "an exact coefficient exceeded the supported integers"),
            Self::Rank => write!(f, "curvature coordinates have the wrong rank or number"),
        }
    }
}

impl std::error::Error for MonomialError {}

/// A reduced rational coefficient with positive denominator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Fraction {
    pub numerator: i128,
    pub denominator: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a.abs()
}

impl Fraction {
    fn new(num: i128, den: i128) -> Self {
        let factor = gcd(num, den) * den.signum();
        Self {
            numerator: num / factor,
            denominator: den / factor,
        }
    }
}

/// A basis consisting entirely of ordinary Riemann contractions.
#[derive(Clone, Debug)]
pub struct MonomialBasis {
    n: usize,
    masks: Vec<usize>,
    rows: Vec<Vec<i64>>,
}

impl CurvatureBasis {
    /// Choose the lexicographically first independent subsequence in
    /// increasing binary mask order. Bit zero corresponds to vertex zero.
    ///
    /// # Errors
    /// See [`MonomialError`]. No partial basis is returned on failure.
    pub fn monomial_basis(&self) -> Result<MonomialBasis, MonomialError> {
        if self.n > MAX_MONOMIAL_DEGREE {
            return Err(MonomialError::Degree(self.n));
        }
        let width = 1 << self.n;
        let mut rows = vec![vec![0; width]; self.dimension()];
        let mut digits = vec![0; self.n];
        for x in 0..width {
            for (i, d) in digits.iter_mut().enumerate() {
                *d = ((x >> i) & 1) as u8;
            }
            let column = self.coordinates(&digits).expect("binary pairing word");
            for (row, value) in rows.iter_mut().zip(column) {
                row[x] = i64::from(value);
            }
        }
        let masks = eliminate(&mut rows, width)?;
        Ok(MonomialBasis {
            n: self.n,
            masks,
            rows,
        })
    }
}

fn eliminate(rows: &mut [Vec<i64>], width: usize) -> Result<Vec<usize>, MonomialError> {
    let mut masks = Vec::new();
    let mut work = vec![0; width];
    for x in 0..width {
        let k = masks.len();
        if k == rows.len() {
            break;
        }
        let Some(j) = rows[k..].iter().position(|row| row[x] != 0) else {
            continue;
        };
        rows.swap(k, k + j);
        let (before, tail) = rows.split_at_mut(k);
        let (pivot, after) = tail.split_first_mut().expect("selected pivot");
        let p = i128::from(pivot[x]);
        for row in before.iter_mut().chain(after) {
            let v = i128::from(row[x]);
            if v == 0 {
                continue;
            }
            // The difference of any two i64 products fits i128 and is
            // strictly larger than i128::MIN, so its absolute value fits.
            let mut factor = 0;
            for ((a, &b), &c) in work.iter_mut().zip(&*row).zip(&*pivot) {
                *a = p * i128::from(b) - v * i128::from(c);
                factor = gcd(factor, *a);
            }
            if factor == 0 {
                return Err(MonomialError::Rank);
            }
            for (a, &b) in row.iter_mut().zip(&work) {
                *a = i64::try_from(b / factor).map_err(|_| MonomialError::Overflow)?;
            }
        }
        masks.push(x);
    }
    if masks.len() != rows.len() {
        return Err(MonomialError::Rank);
    }
    Ok(masks)
}

impl MonomialBasis {
    /// Pivot contractions using the mask convention of [`super::Expansion`].
    pub fn masks(&self) -> &[usize] {
        &self.masks
    }

    /// Reduce an ordinary pairing word, in the same convention as
    /// [`CurvatureBasis::coordinates`]. Returns `None` on malformed input.
    pub fn coordinates(&self, pairings: &[u8]) -> Option<Vec<Fraction>> {
        if pairings.len() != self.n {
            return None;
        }
        let mut mask = 0;
        let mut third = 0;
        for (i, &j) in pairings.iter().enumerate() {
            match j {
                0 => {}
                1 => mask |= 1 << i,
                2 => third |= 1 << i,
                _ => return None,
            }
        }
        Some(self.project(mask, third, false))
    }

    pub(super) fn project(&self, mask: usize, third: usize, negate: bool) -> Vec<Fraction> {
        // Each third pairing contributes -(e0+e1).
        let negative = negate ^ (third.count_ones() % 2 == 1);
        self.rows
            .iter()
            .zip(&self.masks)
            .map(|(row, &pivot)| {
                let mut sum = 0;
                let mut subset = third;
                loop {
                    sum += i128::from(row[mask | subset]);
                    if subset == 0 {
                        break;
                    }
                    subset = (subset - 1) & third;
                }
                Fraction::new(if negative { -sum } else { sum }, i128::from(row[pivot]))
            })
            .collect()
    }
}

impl Topology {
    /// Convert a binary pairing word to a raw mate word with `R_abcd`
    /// at every vertex. Returns `None` if a bit outside this graph is set.
    pub fn monomial(&self, mask: usize) -> Option<Vec<usize>> {
        if mask >> self.degree() != 0 {
            return None;
        }
        let image = |i: usize| {
            if mask & (1 << (i / 4)) == 0 {
                i
            } else {
                4 * (i / 4) + [0, 3, 1, 2][i % 4]
            }
        };
        let mates = self.mates();
        let mut output = vec![0; mates.len()];
        for (i, &j) in mates.iter().enumerate() {
            output[image(i)] = image(j);
        }
        Some(output)
    }
}
