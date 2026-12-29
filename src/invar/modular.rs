//! Row reduction modulo one large prime.
//!
//! The rank modulo a prime is at most the rational rank. Rows that are kept
//! here are therefore independent over the rationals. A row that is dropped
//! has to be confirmed by exact arithmetic before it counts as dependent.

use std::collections::BinaryHeap;

/// The Mersenne prime `2^61 - 1`.
pub(super) const PRIME: u64 = (1 << 61) - 1;

pub(super) fn add(a: u64, b: u64) -> u64 {
    let sum = a + b;
    if sum >= PRIME { sum - PRIME } else { sum }
}

pub(super) fn neg(a: u64) -> u64 {
    if a == 0 { 0 } else { PRIME - a }
}

pub(super) fn mul(a: u64, b: u64) -> u64 {
    let product = u128::from(a) * u128::from(b);
    add(product as u64 & PRIME, (product >> 61) as u64)
}

pub(super) fn power(mut base: u64, mut exponent: u64) -> u64 {
    let mut result = 1;
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = mul(result, base);
        }
        base = mul(base, base);
        exponent >>= 1;
    }
    result
}

/// The inverse of a nonzero residue.
pub(super) fn inverse(a: u64) -> u64 {
    debug_assert_ne!(a, 0);
    power(a, PRIME - 2)
}

pub(super) fn residue(a: i64) -> u64 {
    let r = a.unsigned_abs() % PRIME;
    if a < 0 { neg(r) } else { r }
}

/// Reproducible residues from a seed.
pub(super) struct Residues(u64);

impl Residues {
    pub(super) fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub(super) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % PRIME
    }
}

/// An echelon form in which the greatest column of each row is its pivot.
pub(super) struct Echelon {
    // The row with a given pivot has coefficient one there. Only its other
    // entries are stored.
    rows: Vec<Option<Vec<(u32, u64)>>>,
    values: Vec<u64>,
    listed: Vec<bool>,
    heap: BinaryHeap<u32>,
}

impl Echelon {
    pub(super) fn new(columns: usize) -> Self {
        Self {
            rows: vec![None; columns],
            values: vec![0; columns],
            listed: vec![false; columns],
            heap: BinaryHeap::new(),
        }
    }

    /// Whether some row has its greatest entry in this column.
    pub(super) fn is_pivot(&self, column: usize) -> bool {
        self.rows[column].is_some()
    }

    fn put(&mut self, column: u32, value: u64) {
        let i = column as usize;
        self.values[i] = add(self.values[i], value);
        if !self.listed[i] {
            self.listed[i] = true;
            self.heap.push(column);
        }
    }

    /// Adds a row and returns its pivot, or `None` if the rank stays the same.
    pub(super) fn insert(&mut self, row: impl IntoIterator<Item = (usize, u64)>) -> Option<usize> {
        for (column, value) in row {
            self.put(column as u32, value);
        }
        let mut kept: Vec<(u32, u64)> = Vec::new();
        while let Some(column) = self.heap.pop() {
            let i = column as usize;
            self.listed[i] = false;
            let value = std::mem::take(&mut self.values[i]);
            if value == 0 {
                continue;
            }
            // Reducing the tail as well keeps later rows short.
            if let Some(pivot) = self.rows[i].take() {
                let factor = neg(value);
                for &(c, v) in &pivot {
                    self.put(c, mul(factor, v));
                }
                self.rows[i] = Some(pivot);
            } else {
                kept.push((column, value));
            }
        }
        let (&(pivot, leading), rest) = kept.split_first()?;
        let scale = inverse(leading);
        let rest = rest.iter().map(|&(c, v)| (c, mul(v, scale))).collect();
        self.rows[pivot as usize] = Some(rest);
        Some(pivot as usize)
    }

    /// Rewrites every row so that only its pivot is a pivot of any row.
    ///
    /// Later rows reduce in one pass over their entries.
    pub(super) fn close(&mut self) {
        for pivot in 0..self.rows.len() {
            let Some(row) = self.rows[pivot].take() else {
                continue;
            };
            for &(column, value) in &row {
                match &self.rows[column as usize] {
                    // Smaller rows are closed already.
                    Some(other) => {
                        let factor = neg(value);
                        for &(c, v) in other {
                            let i = c as usize;
                            self.values[i] = add(self.values[i], mul(factor, v));
                            if !self.listed[i] {
                                self.listed[i] = true;
                                self.heap.push(c);
                            }
                        }
                    }
                    None => self.put(column, value),
                }
            }
            let mut closed = Vec::with_capacity(self.heap.len());
            while let Some(column) = self.heap.pop() {
                self.listed[column as usize] = false;
                let value = std::mem::take(&mut self.values[column as usize]);
                if value != 0 {
                    closed.push((column, value));
                }
            }
            self.rows[pivot] = Some(closed);
        }
    }
}
