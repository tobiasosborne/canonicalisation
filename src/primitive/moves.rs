//! Local witnesses. Replaying a witness requires no canonical labelling,
//! planarity search or census enumeration.
mod dual;

use super::{Completion, Edge, MAX_VERTICES as N, normalise, validate};
pub use dual::{Faces, Split};

type Rows = [u32; N];

fn bit(v: usize) -> u32 {
    1 << v
}

fn vertices(mut set: u32) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if set == 0 {
            return None;
        }
        let v = set.trailing_zeros() as usize;
        set &= set - 1;
        Some(v)
    })
}

fn adjacency(edges: &[Edge]) -> Rows {
    let mut adj = [0; N];
    for &(u, v) in edges {
        adj[u] |= bit(v);
        adj[v] |= bit(u);
    }
    adj
}

fn component(adj: &Rows, set: u32) -> u32 {
    let mut pending = set & set.wrapping_neg();
    let mut seen = pending;
    while pending != 0 {
        let v = pending.trailing_zeros() as usize;
        pending &= pending - 1;
        let new = adj[v] & set & !seen;
        pending |= new;
        seen |= new;
    }
    seen
}

fn connected(adj: &Rows, set: u32) -> bool {
    component(adj, set) == set
}

fn mask(n: usize, cut: &[usize]) -> Option<u32> {
    let mut used = 0;
    for &v in cut {
        if v >= n || used & bit(v) != 0 {
            return None;
        }
        used |= bit(v);
    }
    Some(used)
}

// Every unordered bipartition of components, with the first component
// fixed on the left. The two sides need not be individual components.
fn separations<const K: usize>(adj: &Rows, n: usize, mut emit: impl FnMut([usize; K], u32, u32)) {
    if n < K + 2 {
        return;
    }
    let full = bit(n) - 1;
    let mut cut = std::array::from_fn(|i| i);
    loop {
        let rest = full ^ cut.iter().fold(0, |acc, &v| acc | bit(v));
        let first = component(adj, rest);
        if first != rest {
            let mut pieces = vec![first];
            let mut todo = rest ^ first;
            while todo != 0 {
                let piece = component(adj, todo);
                pieces.push(piece);
                todo ^= piece;
            }
            for subset in (1..bit(pieces.len()) - 1).step_by(2) {
                let left = vertices(subset).fold(0, |acc, i| acc | pieces[i]);
                emit(cut, left, rest ^ left);
            }
        }
        let Some(i) = (0..K).rev().find(|&i| cut[i] < n - K + i) else {
            break;
        };
        cut[i] += 1;
        for j in i + 1..K {
            cut[j] = cut[j - 1] + 1;
        }
    }
}

fn partition(g: &Completion, cut: &[usize], left: u32) -> Option<(u32, u32)> {
    separate(g.order(), &adjacency(g.edges()), cut, left)
}

fn separate(n: usize, adj: &Rows, cut: &[usize], left: u32) -> Option<(u32, u32)> {
    let sep = mask(n, cut)?;
    if left == 0 || left >> n != 0 || left & sep != 0 {
        return None;
    }
    let right = (bit(n) - 1) ^ sep ^ left;
    if right == 0
        || vertices(left).any(|v| adj[v] & right != 0)
        || cut
            .iter()
            .any(|&v| adj[v] & left == 0 || adj[v] & right == 0)
    {
        return None;
    }
    Some((sep, right))
}

/// A three-vertex separation, with the left interior as a vertex mask.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Product {
    /// Vertices of the missing triangle.
    pub cut: [usize; 3],
    /// Interior of the first factor.
    pub left: u32,
}

impl Product {
    /// Recover both smaller primitive completions, restoring a triangle
    /// on each and compressing retained vertex numbers in increasing order.
    pub fn factors(&self, g: &Completion) -> Option<[Completion; 2]> {
        let (sep, right) = partition(g, &self.cut, self.left)?;
        let [a, b, c] = self.cut;
        let factor = |side: u32| {
            let keep = side | sep;
            let number = |v| (keep & (bit(v) - 1)).count_ones() as usize;
            let mut edges = Vec::new();
            for &(u, v) in g.edges() {
                if sep & bit(u) != 0 && sep & bit(v) != 0 {
                    return None;
                }
                if keep & bit(u) != 0 && keep & bit(v) != 0 {
                    edges.push((number(u), number(v)));
                }
            }
            edges.extend([(a, b), (a, c), (b, c)].map(|(u, v)| (number(u), number(v))));
            Completion::new(keep.count_ones() as usize, &edges).ok()
        };
        Some([factor(self.left)?, factor(right)?])
    }
}

/// Schnetz's double transposition of the terminals on one side of a split.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Twist {
    /// Swap a with b and c with d, in this order of coordinates.
    pub cut: [usize; 4],
    /// Interior of the side to exchange.
    pub left: u32,
}

impl Twist {
    fn apply(&self, g: &Completion) -> Option<Vec<Edge>> {
        partition(g, &self.cut, self.left)?;
        let [a, b, c, d] = self.cut;
        let swap = |v| {
            self.cut
                .iter()
                .position(|&w| w == v)
                .map_or(v, |i| self.cut[i ^ 1])
        };
        let mut edges = Vec::new();
        let mut degree = [0i32; N];
        for &(u, v) in g.edges() {
            let (x, y) = if (bit(u) | bit(v)) & self.left != 0 {
                (swap(u), swap(v))
            } else {
                (u, v)
            };
            degree[x] += 1;
            degree[y] += 1;
            edges.push((x.min(y), x.max(y)));
        }
        // Excesses at a,c are s+t,s-t. Only the two indicated opposite
        // pairs are movable. A negative transfer reverses the direction.
        let mut transfer = |from: Edge, to: Edge, twice: i32| {
            let (u, v) = match twice {
                0 => return Some(()),
                2 => (from, to),
                -2 => (to, from),
                _ => return None,
            };
            let pos = edges
                .iter()
                .position(|&e| e == (u.0.min(u.1), u.0.max(u.1)))?;
            edges[pos] = v;
            Some(())
        };
        transfer((a, c), (b, d), degree[a] + degree[c] - 8)?;
        transfer((a, d), (b, c), degree[a] - degree[c])?;
        Some(edges)
    }
}

/// A local identity before any final graph isomorphism.
/// Faces in a witness are explicit, so their validity can be checked
/// independently of the method that found them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Move {
    /// Twist with forced opposite-edge repairs.
    Twist(Twist),
    /// Delete one vertex and take the planar dual of the remaining graph.
    Fourier {
        /// Removed vertex.
        root: usize,
        /// Faces in the original numbering.
        faces: Faces,
    },
    /// Repeated duality with one exceptional high-degree vertex at
    /// each intermediate inversion (Schnetz, Remark 2.14).
    ExtendedFourier {
        /// Removed vertex in the initial graph.
        root: usize,
        /// At least two sphere witnesses, in order.
        chain: Vec<Faces>,
    },
    /// Fourier duality on one side of a four-vertex separation.
    Split(Split),
    /// A chain of Fourier splits through one exceptional vertex per inversion.
    ExtendedSplit(Vec<Split>),
}

impl Move {
    pub(super) fn raw(&self, g: &Completion) -> Option<Vec<Edge>> {
        let mut edges = match self {
            Self::Twist(t) => t.apply(g)?,
            Self::Fourier { root, faces } => dual::fourier(g, *root, faces)?,
            Self::ExtendedFourier { root, chain } => dual::extended(g, *root, chain)?,
            Self::Split(s) => dual::split_chain(g, std::slice::from_ref(s))?,
            Self::ExtendedSplit(chain) => {
                if chain.len() < 2 {
                    return None;
                }
                dual::split_chain(g, chain)?
            }
        };
        validate(g.order(), &edges).ok()?;
        normalise(&mut edges);
        if edges.windows(2).any(|w| w[0] == w[1]) {
            return None;
        }
        Some(edges)
    }

    /// Check the separation or embedding, construct the transformed graph
    /// and recheck all primitive cuts. No atlas or search is used.
    pub fn apply(&self, g: &Completion) -> Option<Completion> {
        Completion::new(g.order(), &self.raw(g)?).ok()
    }
}

impl Completion {
    /// All unordered three-cut factorizations, with a witness for each.
    pub fn products(&self) -> Vec<(Product, [Self; 2])> {
        let mut products = Vec::new();
        separations(&adjacency(self.edges()), self.order(), |cut, left, _| {
            let p = Product { cut, left };
            if let Some(factors) = p.factors(self) {
                products.push((p, factors));
            }
        });
        products
    }

    /// Search for local moves on an irreducible completion. Includes
    /// self-identities. Use [`Move::apply`] to check individual witnesses.
    pub fn moves(&self) -> Vec<Move> {
        if !self.products().is_empty() {
            return Vec::new();
        }
        self.candidates(false)
            .into_iter()
            .filter(|m| m.apply(self).is_some())
            .collect()
    }

    pub(super) fn candidates(&self, extended: bool) -> Vec<Move> {
        let n = self.order();
        let mut moves = Vec::new();
        if n < 5 {
            return moves;
        }
        let adj = adjacency(self.edges());
        for root in 0..n {
            if let Some(m) = dual::search_fourier(self, root, extended) {
                moves.push(m);
            }
        }
        separations(&adj, n, |cut: [usize; 4], left, right| {
            let [a, b, c, d] = cut;
            // A single interior vertex is joined to all four terminals.
            // Its twist is trivial, as is twisting the other side up to
            // relabelling. Fourier splits can still act here.
            if left.count_ones() > 1 && right.count_ones() > 1 {
                for cut in [cut, [a, c, b, d], [a, d, b, c]] {
                    moves.push(Move::Twist(Twist { cut, left }));
                }
            }
            for side in [left, right] {
                if side.count_ones() == 1 {
                    continue;
                }
                for i in 0..4 {
                    let mut terminals = cut;
                    terminals.swap(i, 3);
                    dual::splits(n, self.edges(), terminals, side, |s| {
                        moves.push(Move::Split(s))
                    });
                }
            }
        });
        if extended {
            dual::search_splits(self, &mut moves);
        }
        moves
    }
}
