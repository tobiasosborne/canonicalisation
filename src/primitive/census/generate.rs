//! Orderly generation by rows of the upper triangle.
//!
//! The rows are completed in order and the numbering itself has to stay
//! the greatest one. Any other numbering with equal rows so far sleeps until
//! the row it needs next is complete. The last few vertices are completed in
//! one step from a table of all graphs with the missing degrees.

use super::cells::{Cells, Row, all, bits};
use super::{MAX_VERTICES as N, Part, SPLIT};
use std::cmp::Ordering;

/// Vertices whose mutual edges are read from the table.
const TAIL: usize = 5;
/// Largest number of open vertices with a tabulated degree test.
const OPEN: usize = 8;
/// End of a list of sleeping numberings.
const NIL: u32 = u32::MAX;

#[derive(Clone)]
struct Sleeper {
    cells: Cells,
    depth: usize,
    next: u32,
}

/// Every graph on the last vertices, grouped by its degrees.
struct Tail {
    size: usize,
    // Position of each degree list in base five, first vertex lowest.
    start: Vec<u32>,
    // Neighbours within the tail.
    graphs: Vec<[u8; TAIL]>,
}

impl Tail {
    fn new(size: usize) -> Self {
        let pairs: Vec<_> = (0..size)
            .flat_map(|j| (0..j).map(move |i| (i, j)))
            .collect();
        let mut groups = vec![Vec::new(); 5usize.pow(size as u32)];
        for choice in 0..1u32 << pairs.len() {
            let mut graph = [0u8; TAIL];
            for (bit, &(i, j)) in pairs.iter().enumerate() {
                if choice >> bit & 1 != 0 {
                    graph[i] |= 1 << j;
                    graph[j] |= 1 << i;
                }
            }
            let degrees = graph.iter().rev();
            groups[degrees.fold(0, |k, g| 5 * k + g.count_ones() as usize)].push(graph);
        }
        let mut tail = Self {
            size,
            start: vec![0],
            graphs: Vec::new(),
        };
        for group in groups {
            tail.graphs.extend(group);
            tail.start.push(tail.graphs.len() as u32);
        }
        tail
    }
}

/// Which multisets of at most eight degrees from one to four belong to a
/// simple graph. The index holds the number of vertices of degree `r` in
/// its base sixteen digit `r - 1`.
fn realisable() -> Vec<u64> {
    let mut table = vec![0u64; 1 << 10];
    for code in 0..1usize << 16 {
        let mut degrees = Vec::new();
        for r in (0..4).rev() {
            degrees.extend(std::iter::repeat_n(r + 1, code >> (4 * r) & 15));
        }
        // The Erdős–Gallai conditions, for degrees in descending order.
        let graphic = degrees.len() <= OPEN
            && degrees.iter().sum::<usize>() % 2 == 0
            && (1..=degrees.len()).all(|k| {
                let (high, low) = degrees.split_at(k);
                let room = low.iter().map(|&d| d.min(k)).sum::<usize>();
                high.iter().sum::<usize>() <= k * (k - 1) + room
            });
        if graphic {
            table[code >> 6] |= 1 << (code & 63);
        }
    }
    table
}

/// Whether at least `bound` bits are set. Bounds are at most four.
#[inline(always)]
fn at_least(mut mask: u32, bound: usize) -> bool {
    for _ in 1..bound {
        mask &= mask.wrapping_sub(1);
    }
    bound == 0 || mask != 0
}

fn above(v: usize) -> u32 {
    !1 << v
}

struct Generator<'a> {
    n: usize,
    adj: [u32; N],
    degree: [u8; N],
    // Vertices of degree below four, and their missing degrees as the
    // index of `realisable`, restricted to those after the current row.
    open: u32,
    missing: u64,
    // Rows and partitions of the numbering itself.
    rows: [Row; N],
    path: [Cells; N + 1],
    // Partitions of the one competitor under comparison, by depth.
    work: [Cells; N + 1],
    sleepers: Vec<Sleeper>,
    // First sleeper waiting for each vertex.
    waiting: [u32; N],
    ties: u64,
    realisable: Vec<u64>,
    tail: Tail,
    part: Part,
    seen: u64,
    emit: &'a mut dyn FnMut(&[u32], u64),
}

impl Generator<'_> {
    /// Record row `v` of the numbering itself. False if this vertex allows a
    /// greater row, by renaming inside a cell.
    fn settle(&mut self, v: usize) -> bool {
        let (head, rest) = self.path.split_at_mut(v + 1);
        let next = &mut rest[0];
        head[v].place(v, self.adj[v], &mut self.rows[v], next);
        // The new cells are ordered and hold consecutive vertices exactly
        // if each one lies below its successor.
        next.masks[..next.len.min(N)]
            .windows(2)
            .all(|w| w[0].leading_zeros() + w[1].trailing_zeros() >= 32)
    }

    /// Follow every numbering that agrees with the present one so far and
    /// places `v` next. Rows up to `known` are complete. True if some
    /// numbering is greater.
    fn beats(&mut self, depth: usize, v: usize, known: usize) -> bool {
        let (head, rest) = self.work.split_at_mut(depth + 1);
        let row = &self.rows[depth];
        match head[depth].compare(v, self.adj[v], row, &mut rest[0]) {
            Ordering::Less => false,
            Ordering::Greater => true,
            Ordering::Equal => self.follow(depth + 1, known),
        }
    }

    /// Continue from `work[depth]` with every choice of the next vertex.
    fn follow(&mut self, depth: usize, known: usize) -> bool {
        let first = self.work[depth].first();
        if first == 0 {
            self.ties += 1;
            return false;
        }
        for v in bits(first) {
            if v > known {
                self.sleep(self.work[depth], depth, v);
            } else if self.beats(depth, v, known) {
                return true;
            }
        }
        false
    }

    fn sleep(&mut self, cells: Cells, depth: usize, v: usize) {
        let next = std::mem::replace(&mut self.waiting[v], self.sleepers.len() as u32);
        self.sleepers.push(Sleeper { cells, depth, next });
    }

    fn wake(&mut self, v: usize, known: usize) -> bool {
        let mut index = self.waiting[v];
        while index != NIL {
            let Sleeper { cells, depth, next } = &self.sleepers[index as usize];
            let (depth, next) = (*depth, *next);
            let row = &self.rows[depth];
            match cells.compare(v, self.adj[v], row, &mut self.work[depth + 1]) {
                Ordering::Less => {}
                Ordering::Greater => return true,
                Ordering::Equal => {
                    if self.follow(depth + 1, known) {
                        return true;
                    }
                }
            }
            index = next;
        }
        false
    }

    /// All numberings that begin with `u` and `v`. The first two rows agree
    /// if the edge lies in as many triangles as the edge from 0 to 1.
    fn start(&mut self, u: usize, v: usize, known: usize) -> bool {
        self.work[2] = Cells::pair(self.n, &self.adj, u, v);
        self.follow(2, known)
    }

    /// Numberings that leave the present one at this depth.
    fn siblings(&mut self, depth: usize, known: usize) -> bool {
        let first = self.path[depth].first();
        for v in bits(first & first.wrapping_sub(1)) {
            if v > known {
                self.sleep(self.path[depth], depth, v);
                continue;
            }
            let row = &self.rows[depth];
            let next = &mut self.work[depth + 1];
            match self.path[depth].compare(v, self.adj[v], row, next) {
                Ordering::Less => {}
                Ordering::Greater => return true,
                Ordering::Equal => {
                    if self.follow(depth + 1, known) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Whether row `k` puts some edge into more than `T` triangles.
    fn crowded<const T: usize>(&self, k: usize) -> bool {
        let row = self.adj[k];
        bits(row).any(|v| {
            let common = row & self.adj[v];
            at_least(common, T + 1)
                || v > k && bits(common).any(|w| at_least(self.adj[v] & self.adj[w], T + 1))
        })
    }

    fn row<const T: usize>(&mut self, k: usize) {
        // The first cell sees the placed vertices if any vertex does.
        if k > 0 && self.degree[k] == 0 {
            return;
        }
        let left = 4 - self.degree[k];
        let missing = self.missing;
        if left > 0 {
            self.missing -= 1 << (4 * (left - 1));
        }
        let mut starts = 0;
        for &cell in &self.path[k].masks[..self.path[k].len] {
            let cell = cell & !(1 << k);
            starts |= cell & cell.wrapping_neg();
        }
        self.choose::<T>(k, starts, above(k), left);
        self.missing = missing;
    }

    // Choose the missing neighbours of k in ascending order. A neighbour
    // inside a cell requires all the earlier vertices of that cell.
    fn choose<const T: usize>(&mut self, k: usize, starts: u32, after: u32, left: u8) {
        if left == 0 {
            if k == 1 {
                match (self.adj[0] & self.adj[1]).count_ones() {
                    0 => self.complete::<0>(k),
                    1 => self.complete::<1>(k),
                    2 => self.complete::<2>(k),
                    _ => self.complete::<3>(k),
                }
            } else {
                self.complete::<T>(k);
            }
            return;
        }
        for v in bits(after & self.open & (starts | self.adj[k] << 1)) {
            let missing = self.missing;
            let r = 4 - self.degree[v];
            self.missing -= 1 << (4 * (r - 1));
            if r > 1 {
                self.missing += 1 << (4 * (r - 2));
            } else {
                self.open &= !(1 << v);
            }
            self.adj[k] |= 1 << v;
            self.adj[v] |= 1 << k;
            self.degree[v] += 1;
            self.choose::<T>(k, starts, above(v), left - 1);
            self.degree[v] -= 1;
            self.adj[v] &= !(1 << k);
            self.adj[k] &= !(1 << v);
            self.open |= 1 << v;
            self.missing = missing;
        }
    }

    fn complete<const T: usize>(&mut self, k: usize) {
        let after = self.n - 1 - k;
        if after <= OPEN
            && self.realisable[self.missing as usize >> 6] >> (self.missing & 63) & 1 == 0
        {
            return;
        }
        if k > 0 && self.crowded::<T>(k) {
            return;
        }
        // Deal the prefixes of this length out to the parts in turn. In
        // small graphs the last row before the tail has to serve.
        if k == SPLIT.min(self.n - 1 - self.tail.size) {
            self.seen += 1;
            if self.seen % self.part.count != self.part.index {
                return;
            }
        }
        self.settle(k);
        let waiting = self.waiting;
        let sleepers = self.sleepers.len();
        if !self.improves::<T>(k) {
            if after == self.tail.size {
                self.finish::<T>(k);
            } else {
                self.row::<T>(k + 1);
            }
        }
        self.sleepers.truncate(sleepers);
        self.waiting = waiting;
    }

    // Everything that a complete row k allows to be compared.
    fn improves<const T: usize>(&mut self, k: usize) -> bool {
        if k == 0 {
            return false;
        }
        if self.wake(k, k) {
            return true;
        }
        for u in bits(self.adj[k] & !above(k)) {
            if at_least(self.adj[k] & self.adj[u], T)
                && (self.start(k, u, k) || k > 1 && self.start(u, k, k))
            {
                return true;
            }
        }
        self.siblings(k + 1, k)
    }

    fn finish<const T: usize>(&mut self, k: usize) {
        let (first, size) = (k + 1, self.tail.size);
        let degrees = self.degree[first..self.n].iter().rev();
        let group = degrees.fold(0, |s, &d| 5 * s + usize::from(4 - d));
        let mut before = [0; TAIL];
        before[..size].copy_from_slice(&self.adj[first..self.n]);
        for index in self.tail.start[group]..self.tail.start[group + 1] {
            let graph = &self.tail.graphs[index as usize];
            for i in 0..size {
                self.adj[first + i] = before[i] | u32::from(graph[i]) << first;
            }
            self.ties = 0;
            if self.greatest::<T>(first) {
                (self.emit)(&self.adj[..self.n], 1 + self.ties);
            }
        }
        self.adj[first..self.n].copy_from_slice(&before[..size]);
    }

    /// The graph is complete. Decide whether its numbering is the greatest
    /// and count the others that attain it.
    fn greatest<const T: usize>(&mut self, first: usize) -> bool {
        let n = self.n;
        // Edges with exactly T triangles that were not complete before.
        let mut tight = [(0u8, 0u8); 4 * TAIL];
        let mut count = 0;
        for v in first..n {
            let earlier = self.adj[v] & !above(v);
            if earlier == 0 {
                return false;
            }
            for u in bits(earlier) {
                let common = self.adj[u] & self.adj[v];
                if at_least(common, T + 1) {
                    return false;
                }
                if at_least(common, T) {
                    tight[count] = (u as u8, v as u8);
                    count += 1;
                }
            }
        }
        for v in first..n {
            if !self.settle(v) {
                return false;
            }
        }
        let known = n - 1;
        !((first..n).any(|v| self.wake(v, known))
            || tight[..count].iter().any(|&(u, v)| {
                let (u, v) = (usize::from(u), usize::from(v));
                self.start(u, v, known) || self.start(v, u, known)
            })
            || (first..n).any(|v| self.siblings(v + 1, known)))
    }
}

/// Emit every connected simple quartic graph on `n >= 5` vertices once, as
/// adjacency masks of its canonical numbering with its automorphism order.
pub(super) fn connected(n: usize, part: Part, emit: &mut dyn FnMut(&[u32], u64)) {
    let mut path = [Cells::EMPTY; N + 1];
    path[0] = Cells::whole(n);
    let mut generator = Generator {
        n,
        adj: [0; N],
        degree: [0; N],
        open: all(n),
        missing: (n as u64) << 12,
        rows: [[0; N]; N],
        path,
        work: [Cells::EMPTY; N + 1],
        sleepers: Vec::new(),
        waiting: [NIL; N],
        ties: 0,
        realisable: realisable(),
        // Rows 0 and 1 fix the number of triangles.
        tail: Tail::new(TAIL.min(n - 2)),
        part,
        seen: 0,
        emit,
    };
    generator.row::<0>(0);
}
