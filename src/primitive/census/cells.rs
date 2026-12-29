//! Ordered partitions of the unplaced vertices.
//!
//! A labelling is built from its first vertex on. The placed vertices are
//! forgotten. Those still to place are held in ordered nonempty cells, one
//! bit mask each. Two of them share a cell exactly if all placed vertices
//! see them alike. The next vertex always comes from the first cell.

use super::MAX_VERTICES as N;
use std::cmp::Ordering;

/// Neighbour counts of one vertex in the cells of a partition. The first
/// entry excludes the vertex itself. Counts in the same partition determine
/// the greatest row of the upper triangle and compare in the same way.
pub(super) type Row = [u8; N];

/// A partition with at most one cell per vertex.
#[derive(Clone, Copy)]
pub(super) struct Cells {
    pub masks: [u32; N],
    pub len: usize,
}

pub(super) fn bits(mut mask: u32) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}

/// The lowest `n` bits, for `n` up to 32.
pub(super) fn all(n: usize) -> u32 {
    ((1u64 << n) - 1) as u32
}

impl Cells {
    pub const EMPTY: Self = Self {
        masks: [0; N],
        len: 0,
    };

    fn push(&mut self, mask: u32) {
        self.masks[self.len % N] = mask;
        self.len += usize::from(mask != 0);
    }

    pub fn whole(n: usize) -> Self {
        let mut cells = Self::EMPTY;
        cells.push(all(n));
        cells
    }

    /// The partition after placing the adjacent vertices `u` and `v`.
    pub fn pair(n: usize, adj: &[u32; N], u: usize, v: usize) -> Self {
        let (a, b) = (adj[u % N], adj[v % N]);
        let mut cells = Self::EMPTY;
        cells.push(a & b);
        cells.push(a & !b & !(1 << v));
        cells.push(b & !a & !(1 << u));
        cells.push(all(n) & !(a | b));
        cells
    }

    pub fn first(&self) -> u32 {
        if self.len == 0 { 0 } else { self.masks[0] }
    }

    /// Place `v` from the first cell and record its row and the new partition.
    pub fn place(&self, v: usize, adj: u32, row: &mut Row, next: &mut Self) {
        next.len = 0;
        let mut keep = !(1 << v);
        for (count, &mask) in row.iter_mut().zip(&self.masks[..self.len]) {
            let cell = mask & keep;
            keep = !0;
            let seen = cell & adj;
            if seen == 0 {
                *count = 0;
                next.push(cell);
                continue;
            }
            *count = seen.count_ones() as u8;
            next.push(seen);
            next.push(cell & !seen);
        }
    }

    /// Compare the row of `v` with `row`, stopping at the first difference.
    /// `next` is the new partition only if the two are equal.
    pub fn compare(&self, v: usize, adj: u32, row: &Row, next: &mut Self) -> Ordering {
        next.len = 0;
        let mut keep = !(1 << v);
        for (&count, &mask) in row.iter().zip(&self.masks[..self.len.min(N)]) {
            let cell = mask & keep;
            keep = !0;
            let seen = cell & adj;
            if seen == 0 {
                if count != 0 {
                    return Ordering::Less;
                }
                next.push(cell);
                continue;
            }
            let order = (seen.count_ones() as u8).cmp(&count);
            if order != Ordering::Equal {
                return order;
            }
            next.push(seen);
            next.push(cell & !seen);
        }
        Ordering::Equal
    }
}
