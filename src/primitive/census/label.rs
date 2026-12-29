//! The greatest numbering of one graph, by depth-first search.

use super::MAX_VERTICES as N;
use super::cells::{Cells, Row, bits};
use std::cmp::Ordering;

/// All numberings with the greatest upper triangle.
pub(super) struct Label {
    /// Vertex at each position of the first greatest numbering.
    pub order: [u8; N],
    /// Number of greatest numberings, the order of the vertex group.
    pub count: u64,
    // Links from each vertex to a smaller one in its orbit, if there is one.
    parent: [u8; N],
}

impl Label {
    /// The least vertex of each orbit.
    pub fn orbits(&self, n: usize) -> impl Iterator<Item = usize> + '_ {
        (0..n).filter(|&v| usize::from(self.parent[v]) == v)
    }
}

struct Search<'a> {
    adj: &'a [u32; N],
    n: usize,
    rows: [Row; N],
    // Rows of the best numbering that are determined so far.
    known: usize,
    order: [u8; N],
    found: Label,
}

impl Search<'_> {
    fn visit(&mut self, cells: &Cells, depth: usize) {
        if depth == self.n {
            self.leaf();
            return;
        }
        let mut next = Cells::EMPTY;
        for v in bits(cells.first()) {
            let order = if depth == self.known {
                Ordering::Greater
            } else {
                cells.compare(v, self.adj[v], &self.rows[depth], &mut next)
            };
            match order {
                Ordering::Less => continue,
                Ordering::Greater => {
                    self.rows[depth] = [0; N];
                    cells.place(v, self.adj[v], &mut self.rows[depth], &mut next);
                    self.known = depth + 1;
                    self.found.count = 0;
                }
                Ordering::Equal => {}
            }
            self.order[depth] = v as u8;
            self.visit(&next, depth + 1);
        }
    }

    fn leaf(&mut self) {
        let found = &mut self.found;
        found.count += 1;
        if found.count == 1 {
            found.order = self.order;
            found.parent = std::array::from_fn(|i| i as u8);
        }
        // Join the orbits of each vertex and its image.
        for i in 0..self.n {
            let (mut a, mut b) = (found.order[i], self.order[i]);
            while found.parent[usize::from(a)] != a {
                a = found.parent[usize::from(a)];
            }
            while found.parent[usize::from(b)] != b {
                b = found.parent[usize::from(b)];
            }
            found.parent[usize::from(a.max(b))] = a.min(b);
        }
    }
}

/// Search a connected simple quartic graph on `n` vertices.
pub(super) fn search(n: usize, adj: &[u32; N]) -> Label {
    let mut search = Search {
        adj,
        n,
        rows: [[0; N]; N],
        known: 0,
        order: [0; N],
        found: Label {
            order: [0; N],
            count: 0,
            parent: [0; N],
        },
    };
    search.visit(&Cells::whole(n), 0);
    search.found
}
