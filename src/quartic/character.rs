//! An independent character shortcut for constructing rank offsets.
//! First descend through the kernel of the action on vertices. A double
//! edge equates two parity labels. A loop forces even parity. A triple
//! or quadruple edge leaves a single symmetric line at its two ends.

use super::{MAX_DEGREE as N, Topology};

type Neighbours = [[u8; 4]; N];
type Perm = [u8; N];

struct Factors {
    // At a simple vertex this is the vertex itself. On a chain of double
    // edges this is the least vertex of the chain.
    unit: [usize; N],
    // Only units with two choices contribute to the trace.
    active: u16,
    simple: u16,
}

impl Factors {
    fn new(rows: &Neighbours, start: usize, end: usize) -> Self {
        let mut unit = std::array::from_fn(|i| i);
        let mut simple = 0;
        let mut fixed = 0;
        for i in start..end {
            let a = rows[i];
            if a[0] == a[2] || a[1] == a[3] || a.contains(&(i as u8)) {
                fixed |= 1u16 << i;
            }
            if a.windows(2).all(|pair| pair[0] != pair[1]) {
                simple |= 1u16 << i;
            }
            for pair in a.windows(2) {
                let j = pair[0] as usize;
                if j <= i || pair[1] != pair[0] {
                    continue;
                }
                let (u, v) = (unit[i].min(unit[j]), unit[i].max(unit[j]));
                for x in &mut unit[start..end] {
                    if *x == v {
                        *x = u;
                    }
                }
            }
        }
        let mut active = 0;
        for &r in &unit[start..end] {
            active |= 1u16 << r;
        }
        for (i, &r) in unit.iter().enumerate().take(end).skip(start) {
            if fixed & (1u16 << i) != 0 {
                active &= !(1u16 << r);
            }
        }
        Self {
            unit,
            active,
            simple,
        }
    }

    fn trace(&self, rows: &Neighbours, start: usize, end: usize, p: &Perm) -> i64 {
        // Sorting the transported neighbours stably is the ordinal edge
        // lift. Its sign is the parity of the inversions in this row.
        let mut negative = 0u16;
        let mut offset = [0; N];
        for i in start..end {
            let r = self.unit[i];
            if self.active & (1 << r) == 0 {
                continue;
            }
            let a = rows[i].map(|v| p[v as usize]);
            let mut inv = false;
            for k in 0..4 {
                for j in 0..k {
                    inv ^= a[j] > a[k];
                }
            }
            if inv {
                negative ^= 1 << r;
            }
            if self.simple & (1 << i) != 0 {
                let rank = |x| a.iter().filter(|&&b| b < x).count();
                offset[i] = (rank(a[0]) ^ rank(a[1])) - 1;
            }
        }
        let mut todo = self.active;
        let mut value = 1;
        while todo != 0 {
            let mut i = todo.trailing_zeros() as usize;
            let mut negative_cycle = false;
            let mut axis = 0;
            while todo & (1 << i) != 0 {
                todo ^= 1 << i;
                let odd = negative & (1 << i) != 0;
                negative_cycle ^= odd;
                axis = (offset[i] + if odd { 3 - axis } else { axis }) % 3;
                i = self.unit[p[i] as usize];
            }
            if negative_cycle {
                return 0;
            }
            value *= if axis == 0 { 2 } else { -1 };
        }
        value
    }
}

impl Topology {
    /// Dimension of the metric curvature block without building a basis.
    /// This uses the character of each vertex cycle after imposing the
    /// loop and parallel-edge symmetries. It is independent of frequency
    /// traversal. For repeated components it counts symmetric powers.
    pub fn curvature_dimension(&self) -> usize {
        let mates = self.mates();
        let mut rows = [[0; 4]; N];
        for (i, &j) in mates.iter().enumerate() {
            rows[i / 4][i % 4] = (j / 4) as u8;
        }
        let mut start = 0;
        let mut previous = 0;
        let mut copies = 0;
        let mut d = 0;
        let mut result = 1;
        while start < self.degree() {
            let mut end = start + 1;
            let mut i = start;
            while i < end {
                end = end.max(rows[i][3] as usize + 1);
                i += 1;
            }
            let size = end - start;
            if start - previous == size
                && (start..end).all(|v| rows[v - size].map(|j| j + size as u8) == rows[v])
            {
                copies += 1;
            } else {
                let factors = Factors::new(&rows, start, end);
                let mut sum = 1i64 << factors.active.count_ones();
                let mut order = 1;
                for p in &self.symmetries {
                    if (start..end).contains(&(p[start] as usize))
                        && (start..end).any(|i| p[i] as usize != i)
                    {
                        sum += factors.trace(&rows, start, end, p);
                        order += 1;
                    }
                }
                assert!(sum >= 0 && sum % order == 0);
                d = (sum / order) as usize;
                copies = 1;
            }
            // Successive copy factors multiply to binomial(d+m-1,m).
            result *= d + copies - 1;
            assert_eq!(result % copies, 0);
            result /= copies;
            previous = start;
            start = end;
        }
        result
    }
}
