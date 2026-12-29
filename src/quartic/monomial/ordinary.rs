//! Ordinary contractions that stay independent modulo two.
//!
//! The integral coordinates of [`CurvatureBasis`] have full rank over the
//! field of two elements, because the local change of basis has determinant
//! `w^2 - w`, whose norm is three. One machine word therefore holds 64 matrix
//! entries. A choice of columns with an odd determinant is independent over
//! the rationals, and Cramer's rule leaves only odd denominators.

use super::super::curvature::{Block, CurvatureBasis, Reduction};
use super::{Fraction, MonomialError};

/// The two binary digits of `a + b*w` at every word of a given length.
struct Planes {
    a: Vec<u64>,
    b: Vec<u64>,
}

// Positions inside a machine word whose bit `v` of the index is zero.
const LOW: [u64; 6] = [
    0x5555_5555_5555_5555,
    0x3333_3333_3333_3333,
    0x0f0f_0f0f_0f0f_0f0f,
    0x00ff_00ff_00ff_00ff,
    0x0000_ffff_0000_ffff,
    0x0000_0000_ffff_ffff,
];

/// Add the two frequencies for pairing zero. Weight them by `w` and `w^2`
/// for pairing one. The arguments are the digits of the two values.
fn butterfly(pa: u64, qa: u64, pb: u64, qb: u64) -> [u64; 4] {
    [pa ^ pb, qa ^ qb, qa ^ pb ^ qb, pa ^ qa ^ pb]
}

impl Planes {
    fn new(n: usize) -> Self {
        let words = (1usize << n).div_ceil(64);
        Self {
            a: vec![0; words],
            b: vec![0; words],
        }
    }

    /// Load the labels of one frequency orbit. Signs are invisible here.
    fn load(&mut self, basis: &CurvatureBasis, block: &Block) {
        self.a.fill(0);
        self.b.fill(0);
        for &(x, label) in &basis.words[block.start..block.end] {
            let bit = 1 << (x % 64);
            if label.power != 1 {
                self.a[x / 64] |= bit;
            }
            if label.power != 0 {
                self.b[x / 64] |= bit;
            }
        }
    }

    /// Replace a function on frequencies by its values on pairing words.
    fn transform(&mut self, n: usize) {
        for (v, &low) in LOW.iter().enumerate().take(n) {
            let shift = 1 << v;
            for (a, b) in self.a.iter_mut().zip(&mut self.b) {
                let [p, q, r, s] =
                    butterfly(*a & low, *b & low, (*a >> shift) & low, (*b >> shift) & low);
                *a = p | r << shift;
                *b = q | s << shift;
            }
        }
        for v in 6..n {
            let half = 1 << (v - 6);
            for (a, b) in self
                .a
                .chunks_exact_mut(2 * half)
                .zip(self.b.chunks_exact_mut(2 * half))
            {
                let (a0, a1) = a.split_at_mut(half);
                let (b0, b1) = b.split_at_mut(half);
                for i in 0..half {
                    [a0[i], b0[i], a1[i], b1[i]] = butterfly(a0[i], b0[i], a1[i], b1[i]);
                }
            }
        }
    }
}

/// Row echelon form over two elements, indexed by the least set bit.
struct Echelon {
    row: Vec<Option<Vec<u64>>>,
}

impl Echelon {
    fn insert(&mut self, mut row: Vec<u64>) -> bool {
        let mut start = 0;
        while let Some(k) = (start..row.len()).find(|&k| row[k] != 0) {
            let bit = 64 * k + row[k].trailing_zeros() as usize;
            let Some(pivot) = &self.row[bit] else {
                self.row[bit] = Some(row);
                return true;
            };
            for (a, &b) in row[k..].iter_mut().zip(&pivot[k..]) {
                *a ^= b;
            }
            start = k;
        }
        false
    }
}

/// Independent ordinary contractions and an exact solver for coordinates.
///
/// Every coefficient of a contraction on this basis has an odd denominator.
#[derive(Clone, Debug)]
pub struct OrdinaryBasis<'a> {
    basis: &'a CurvatureBasis,
    masks: Vec<usize>,
    // Row-major values of each coordinate functional on the chosen masks,
    // followed by the inverse of the same matrix modulo two.
    matrix: Vec<i32>,
    inverse: Vec<u64>,
}

impl CurvatureBasis {
    /// The lexicographically first masks, in increasing order, whose coordinate
    /// columns are independent modulo two. They are a rational basis.
    ///
    /// This differs from [`Self::monomial_basis`], which is the first choice
    /// independent over the rationals and can have an even determinant. The
    /// square of a curvature tensor is minus twice its crossed contraction, so
    /// the crossed word is selected here and the square is selected there.
    pub fn ordinary_masks(&self) -> Vec<usize> {
        let mut planes = Planes::new(self.n);
        let mut echelon = Echelon {
            row: vec![None; 1 << self.n],
        };
        for block in &self.blocks {
            planes.load(self, block);
            planes.transform(self.n);
            // A real block has one direction, a power of w up to the factor
            // 1 + 2w, which is one modulo two. Read a digit where it is odd.
            let full = match block.self_conjugate {
                None => echelon.insert(planes.a.clone()) && echelon.insert(planes.b.clone()),
                Some(eta) if eta.power == 2 => echelon.insert(planes.b.clone()),
                Some(_) => echelon.insert(planes.a.clone()),
            };
            assert!(full, "Fourier coordinates have full rank modulo two");
        }
        let masks = (0..1 << self.n)
            .filter(|&x| echelon.row[x].is_some())
            .collect::<Vec<_>>();
        debug_assert_eq!(masks.len(), self.dimension());
        masks
    }

    /// Select [`Self::ordinary_masks`] and prepare exact reductions onto them.
    /// This stores one integer for each pair of basis elements.
    pub fn ordinary_basis(&self) -> OrdinaryBasis<'_> {
        let masks = self.ordinary_masks();
        let d = masks.len();
        let mut matrix = vec![0; d * d];
        let mut digits = vec![0; self.n];
        for (j, &mask) in masks.iter().enumerate() {
            for (i, digit) in digits.iter_mut().enumerate() {
                *digit = ((mask >> i) & 1) as u8;
            }
            let column = self.coordinates(&digits).expect("binary pairing word");
            for (i, value) in column.into_iter().enumerate() {
                matrix[i * d + j] = value;
            }
        }
        let inverse = invert(&matrix, d);
        OrdinaryBasis {
            basis: self,
            masks,
            matrix,
            inverse,
        }
    }
}

/// Invert an integral matrix with an odd determinant modulo two.
fn invert(matrix: &[i32], d: usize) -> Vec<u64> {
    let words = d.div_ceil(64);
    let set = |row: &mut [u64], j: usize| row[j / 64] |= 1 << (j % 64);
    let get = |row: &[u64], j: usize| row[j / 64] >> (j % 64) & 1 == 1;
    let mut rows = (0..d)
        .map(|i| {
            let mut row = vec![0; 2 * words];
            for j in 0..d {
                if matrix[i * d + j] & 1 == 1 {
                    set(&mut row, j);
                }
            }
            set(&mut row[words..], i);
            row
        })
        .collect::<Vec<Vec<u64>>>();
    for k in 0..d {
        let j = (k..d)
            .find(|&j| get(&rows[j], k))
            .expect("chosen columns are independent modulo two");
        rows.swap(k, j);
        let pivot = std::mem::take(&mut rows[k]);
        for row in &mut rows {
            if !row.is_empty() && get(row, k) {
                for (a, &b) in row.iter_mut().zip(&pivot) {
                    *a ^= b;
                }
            }
        }
        rows[k] = pivot;
    }
    rows.iter().flat_map(|row| row[words..].to_vec()).collect()
}

// Two bits are kept for the sign of a numerator and for uniqueness.
const DIGITS: usize = 126;

/// The fraction with small terms congruent to `value` modulo `2^DIGITS`.
fn reconstruct(value: u128) -> Option<(i128, i128)> {
    let (mut r0, mut r1) = (1i128 << DIGITS, i128::try_from(value).ok()?);
    let (mut t0, mut t1) = (0i128, 1i128);
    while r1 >= 1 << (DIGITS / 2 - 1) {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (t0, t1) = (t1, t0.checked_sub(q.checked_mul(t1)?)?);
    }
    Some(if t1 < 0 { (-r1, -t1) } else { (r1, t1) })
}

impl OrdinaryBasis<'_> {
    /// Selected words in increasing order, with vertex zero as the low bit.
    /// [`super::super::Topology::monomial`] turns one into a mate word.
    pub fn masks(&self) -> &[usize] {
        &self.masks
    }

    /// Exact coefficients of a pairing word with entries `0`, `1` or `2`.
    /// Returns `None` on malformed input.
    ///
    /// # Errors
    /// See [`Self::solve`].
    pub fn coordinates(&self, pairings: &[u8]) -> Option<Result<Vec<Fraction>, MonomialError>> {
        Some(self.solve(&self.basis.coordinates(pairings)?))
    }

    /// Convert coordinates on [`CurvatureBasis::elements`] to coefficients of
    /// the selected contractions. Lift the solution one binary digit at a
    /// time, recover fractions, and check the linear system over the integers.
    ///
    /// # Errors
    /// [`MonomialError::Rank`] if the length is wrong and
    /// [`MonomialError::Overflow`] if a fraction needs more than 62 bits or
    /// the common denominator does not fit. No unchecked value is returned.
    pub fn solve(&self, coordinates: &[i32]) -> Result<Vec<Fraction>, MonomialError> {
        let d = self.masks.len();
        if coordinates.len() != d {
            return Err(MonomialError::Rank);
        }
        let words = d.div_ceil(64);
        let mut residue = coordinates
            .iter()
            .map(|&x| i64::from(x))
            .collect::<Vec<_>>();
        let mut solution = vec![0u128; d];
        let mut odd = vec![0u64; words];
        for digit in 0..DIGITS {
            if residue.iter().all(|&r| r == 0) {
                break;
            }
            odd.fill(0);
            for (i, &r) in residue.iter().enumerate() {
                odd[i / 64] |= ((r & 1) as u64) << (i % 64);
            }
            let mut step = vec![false; d];
            for (j, bit) in step.iter_mut().enumerate() {
                let row = &self.inverse[j * words..(j + 1) * words];
                let parity = row.iter().zip(&odd).fold(0, |a, (&x, &y)| a ^ (x & y));
                *bit = parity.count_ones() % 2 == 1;
                solution[j] |= u128::from(*bit) << digit;
            }
            for (i, r) in residue.iter_mut().enumerate() {
                let row = &self.matrix[i * d..(i + 1) * d];
                let sum = row
                    .iter()
                    .zip(&step)
                    .map(|(&a, &x)| if x { i64::from(a) } else { 0 })
                    .sum::<i64>();
                debug_assert_eq!((*r - sum) % 2, 0);
                *r = (*r - sum) / 2;
            }
        }
        let fractions = solution
            .into_iter()
            .map(|x| reconstruct(x).map(|(a, b)| Fraction::new(a, b)))
            .collect::<Option<Vec<_>>>()
            .ok_or(MonomialError::Overflow)?;
        self.check(&fractions, coordinates)?;
        Ok(fractions)
    }

    // The solution is unique, so satisfying the equations is conclusive.
    fn check(&self, fractions: &[Fraction], goal: &[i32]) -> Result<(), MonomialError> {
        let checked = || {
            let mut common = 1i128;
            for f in fractions {
                common = common.checked_mul(f.denominator / super::gcd(common, f.denominator))?;
            }
            let scaled = fractions
                .iter()
                .map(|f| f.numerator.checked_mul(common / f.denominator))
                .collect::<Option<Vec<_>>>()?;
            for (row, &goal) in self.matrix.chunks_exact(scaled.len()).zip(goal) {
                let mut sum = 0i128;
                for (&a, &x) in row.iter().zip(&scaled) {
                    sum = sum.checked_add(x.checked_mul(i128::from(a))?)?;
                }
                if sum != common.checked_mul(i128::from(goal))? {
                    return None;
                }
            }
            Some(())
        };
        if fractions.is_empty() {
            return Ok(());
        }
        checked().ok_or(MonomialError::Overflow)
    }
}

impl Reduction {
    /// Contraction masks independent modulo two, with the input's exact
    /// coefficients. Unlike [`Self::monomials`] this covers every degree of
    /// the explicit atlas.
    ///
    /// # Errors
    /// Propagates [`OrdinaryBasis::solve`].
    pub fn ordinary(&self) -> Result<(Vec<usize>, Vec<Fraction>), MonomialError> {
        let basis = self.basis.ordinary_basis();
        let coefficients = basis.solve(&self.coordinates)?;
        Ok((basis.masks, coefficients))
    }
}
