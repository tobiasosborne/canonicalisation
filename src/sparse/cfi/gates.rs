//! Tetrahedral gates, their coordinates and their automorphisms.

use super::Graph;

const EMPTY: usize = usize::MAX;

/// Inner vertices are even triples of bits. Number them by two free bits,
/// so that addition of triples becomes XOR of numbers.
const TRIPLES: [[bool; 3]; 4] = [
    [false, false, false],
    [false, true, true],
    [true, false, true],
    [true, true, false],
];

/// Contribution of a set bit at each port to the number of an even triple.
const WEIGHT: [usize; 3] = [2, 1, 0];

/// Slot of an inner vertex.
const fn inner(gate: usize, triple: usize) -> usize {
    10 * gate + triple
}

/// Slot of one end of a port. Port `i` of gate `g` has number `3 * g + i`.
const fn outer(port: usize, end: bool) -> usize {
    10 * (port / 3) + 4 + 2 * (port % 3) + end as usize
}

/// A partition of the graph into gates. An outer vertex `(p, a)` meets the
/// inner vertices of its gate with bit `a` at `p`, and `(mate[p], a ^ crossed[p])`.
pub(super) struct Gates {
    /// The vertex in each slot, ten consecutive slots per gate.
    pub vertex: Vec<usize>,
    pub mate: Vec<usize>,
    pub crossed: Vec<bool>,
}

fn others(row: &[usize], x: usize) -> [usize; 2] {
    match row.iter().position(|&y| y == x) {
        Some(0) => [row[1], row[2]],
        Some(1) => [row[0], row[2]],
        _ => [row[0], row[1]],
    }
}

/// Reports every subdivided tetrahedron with `v` as its least branch vertex.
fn tetrahedra(adj: &[Vec<usize>], v: usize, mut found: impl FnMut([usize; 10])) {
    let [a, b, c] = [adj[v][0], adj[v][1], adj[v][2]];
    for x in others(&adj[a], v) {
        for y in others(&adj[b], v) {
            for z in others(&adj[c], v) {
                if v > x.min(y).min(z) || x == y || y == z || z == x {
                    continue;
                }
                let [p, q] = others(&adj[x], a);
                // The remaining neighbours of x lead to y and z in some order.
                for (xy, xz) in [(p, q), (q, p)] {
                    let row = others(&adj[y], b);
                    if !adj[y].contains(&xy) || xy == b {
                        continue;
                    }
                    let yz = if row[0] == xy { row[1] } else { row[0] };
                    let row = others(&adj[z], c);
                    if row != [xz, yz] && row != [yz, xz] {
                        continue;
                    }
                    let gate = [v, x, y, z, a, yz, b, xz, c, xy];
                    if (0..10).all(|i| !gate[..i].contains(&gate[i])) {
                        found(gate);
                    }
                }
            }
        }
    }
}

impl Gates {
    /// Finds all gates, requiring them to partition the vertices and to be
    /// linked port by port.
    pub fn find(graph: &Graph) -> Option<Self> {
        let n = graph.len();
        if n == 0 || n % 10 != 0 || graph.adj.iter().any(|row| row.len() != 3) {
            return None;
        }
        let mut vertex = Vec::with_capacity(n);
        let mut slot = vec![EMPTY; n];
        for v in 0..n {
            let mut disjoint = true;
            tetrahedra(&graph.adj, v, |gate| {
                for x in gate {
                    disjoint &= slot[x] == EMPTY;
                    slot[x] = vertex.len();
                    vertex.push(x);
                }
            });
            if !disjoint {
                return None;
            }
        }
        if vertex.len() != n {
            return None;
        }

        let ports = 3 * (n / 10);
        let (mut mate, mut crossed) = (Vec::with_capacity(ports), Vec::with_capacity(ports));
        for p in 0..ports {
            // An inner vertex has all its neighbours in the gate. The third
            // neighbour of an outer vertex is therefore another outer one.
            let link = |end| {
                let row = &graph.adj[vertex[outer(p, end)]];
                let out = |&&x: &&usize| slot[x] / 10 != p / 3 || slot[x] % 10 >= 4;
                let x = slot[*row.iter().find(out).expect("a cubic outer vertex")];
                (3 * (x / 10) + (x % 10 - 4) / 2, x % 2 == 1)
            };
            let ((q, a), (r, b)) = (link(false), link(true));
            if q == p || q != r || a == b {
                return None;
            }
            mate.push(q);
            crossed.push(a);
        }
        Some(Self {
            vertex,
            mate,
            crossed,
        })
    }

    /// The number of gates.
    pub fn len(&self) -> usize {
        self.vertex.len() / 10
    }

    /// Reads a map of slots as a map of vertices.
    pub fn on_vertices(&self, slots: &[usize]) -> Vec<usize> {
        let mut image = vec![0; slots.len()];
        for (&v, &slot) in self.vertex.iter().zip(slots) {
            image[v] = self.vertex[slot];
        }
        image
    }
}

/// The map of slots which sends port `p` to `ports[p]`, turning it if `turns[p]`.
///
/// `ports` maps gates to gates and the turns have even sum at each gate.
pub(super) fn transport(ports: &[usize], turns: &[bool]) -> Vec<usize> {
    let mut image = Vec::with_capacity(ports.len() / 3 * 10);
    for (to, turn) in ports.chunks_exact(3).zip(turns.chunks_exact(3)) {
        for triple in TRIPLES {
            let mut number = 0;
            for i in 0..3 {
                if triple[i] ^ turn[i] {
                    number ^= WEIGHT[to[i] % 3];
                }
            }
            image.push(inner(to[0] / 3, number));
        }
        for i in 0..3 {
            image.extend([outer(to[i], turn[i]), outer(to[i], !turn[i])]);
        }
    }
    image
}
