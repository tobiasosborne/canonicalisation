//! Planar duality with an explicit combinatorial sphere certificate.

use super::{Completion, Edge, Move, N, Rows, adjacency, bit, connected, separate, vertices};

/// Unoriented face cycles. Each vertex occurs once on each incident face.
/// The index in this list is the corresponding vertex of the dual.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Faces(pub Vec<Vec<usize>>);

impl Faces {
    // In a 3-connected plane graph, faces are precisely the induced
    // nonseparating cycles. A single longer face is allowed during inversion.
    pub(super) fn find(adj: &Rows, set: u32) -> Option<Self> {
        let n = set.count_ones() as usize;
        let edges = vertices(set)
            .map(|v| (adj[v] & set).count_ones() as usize)
            .sum::<usize>()
            / 2;
        let need = (edges + 2).checked_sub(n)?;
        let mut faces = Vec::new();
        for a in vertices(set) {
            let larger = set & !(bit(a + 1) - 1);
            let mut end = adj[a] & larger;
            while end != 0 {
                let b = end.trailing_zeros() as usize;
                end &= end - 1;
                for d in vertices(end) {
                    let rest = set ^ (bit(a) | bit(b) | bit(d));
                    if adj[b] & bit(d) != 0 {
                        if connected(adj, rest) {
                            faces.push(vec![a, b, d]);
                        }
                    } else {
                        for c in vertices(adj[b] & adj[d] & larger & !adj[a]) {
                            if connected(adj, rest ^ bit(c)) {
                                faces.push(vec![a, b, c, d]);
                            }
                        }
                    }
                }
            }
        }
        if faces.len() + 1 == need {
            // The one remaining face is forced by incidence parity.
            let mut rim = [0; N];
            for face in &faces {
                for (i, &u) in face.iter().enumerate() {
                    let v = face[(i + 1) % face.len()];
                    rim[u] ^= bit(v);
                    rim[v] ^= bit(u);
                }
            }
            let start = vertices(set).find(|&v| rim[v] != 0)?;
            let mut v = start;
            let mut cycle = Vec::new();
            while rim[v] != 0 {
                let w = rim[v].trailing_zeros() as usize;
                cycle.push(v);
                rim[v] ^= bit(w);
                rim[w] ^= bit(v);
                v = w;
            }
            if v != start || cycle.len() < 5 || rim.iter().any(|&x| x != 0) {
                return None;
            }
            faces.push(cycle);
        }
        (faces.len() == need).then_some(Self(faces))
    }

    // Glue polygons along the graph edges. Check every vertex link is a
    // single circle, not a disjoint union. Euler characteristic two and
    // connectedness then force a sphere. 'set' may have gaps in its labels.
    fn dual(&self, adj: &Rows, set: u32) -> Option<Vec<Edge>> {
        let n = set.count_ones() as usize;
        if !connected(adj, set) || n < 4 || self.0.len() > N {
            return None;
        }
        let mut first = [[usize::MAX; N]; N];
        let mut links = [[0u32; N]; N];
        let mut edges = Vec::new();
        for (face, cycle) in self.0.iter().enumerate() {
            if !(3..=n).contains(&cycle.len()) {
                return None;
            }
            let used = super::mask(N, cycle)?;
            if used & !set != 0 {
                return None;
            }
            for i in 0..cycle.len() {
                let u = cycle[(i + cycle.len() - 1) % cycle.len()];
                let v = cycle[i];
                let w = cycle[(i + 1) % cycle.len()];
                if adj[v] & bit(w) == 0 {
                    return None;
                }
                links[v][u] |= bit(w);
                links[v][w] |= bit(u);
                let entry = &mut first[v.min(w)][v.max(w)];
                match *entry {
                    usize::MAX => *entry = face,
                    N => return None,
                    f => {
                        edges.push((f, face));
                        *entry = N;
                    }
                }
            }
        }
        for u in vertices(set) {
            if !connected(&links[u], adj[u] & set) {
                return None;
            }
            for v in vertices(adj[u] & set) {
                if first[u.min(v)][u.max(v)] != N {
                    return None;
                }
            }
        }
        (n + self.0.len() == edges.len() + 2).then_some(edges)
    }
}

// Complete a candidate decompletion without changing its vertex numbering.
fn close(n: usize, mut edges: Vec<Edge>, root: usize) -> Option<Vec<Edge>> {
    let mut degree = [0usize; N];
    for &(u, v) in &edges {
        degree[u] += 1;
        degree[v] += 1;
    }
    for (v, &d) in degree[..n].iter().enumerate() {
        if v == root {
            continue;
        }
        match d {
            3 => edges.push((v, root)),
            4 => (),
            _ => return None,
        }
    }
    (edges.len() == 2 * n).then_some(edges)
}

pub(super) fn fourier(g: &Completion, root: usize, faces: &Faces) -> Option<Vec<Edge>> {
    let n = g.order();
    if root >= n || faces.0.len() != n - 1 {
        return None;
    }
    let edges = faces.dual(&adjacency(g.edges()), (bit(n) - 1) ^ bit(root))?;
    close(n, edges, n - 1)
}

// Schnetz, Remark 2.14. For a unique excessive vertex w, add a
// new vertex on all trivalent vertices, then delete w. Reuse w's label.
// Never collapse parallel edges into an unweighted adjacency bit.
fn invert(n: usize, mut edges: Vec<Edge>, root: usize) -> Option<Vec<Edge>> {
    super::normalise(&mut edges);
    if edges.windows(2).any(|p| p[0] == p[1]) || edges.len() != 2 * n - 4 {
        return None;
    }
    let mut degree = [0; N];
    for &(u, v) in &edges {
        if u == v || u == root || v == root {
            return None;
        }
        degree[u] += 1;
        degree[v] += 1;
    }
    let mut high = None;
    for (i, &d) in degree[..n].iter().enumerate() {
        if i == root {
            continue;
        }
        match d {
            3 | 4 => (),
            5.. if high.is_none() => high = Some(i),
            _ => return None,
        }
    }
    let w = high?;
    edges.retain(|&(u, v)| u != w && v != w);
    for (i, &d) in degree[..n].iter().enumerate() {
        if d == 3 {
            edges.push((i, w))
        }
    }
    (edges.len() == 2 * n - 4).then_some(edges)
}

pub(super) fn extended(g: &Completion, root: usize, chain: &[Faces]) -> Option<Vec<Edge>> {
    let n = g.order();
    if root >= n || chain.len() < 2 {
        return None;
    }
    let mut set = (bit(n) - 1) ^ bit(root);
    let mut adj = adjacency(g.edges());
    for (i, faces) in chain.iter().enumerate() {
        if faces.0.len() != n - 1 {
            return None;
        }
        let dual = faces.dual(&adj, set)?;
        if i + 1 == chain.len() {
            return close(n, dual, n - 1);
        }
        adj = adjacency(&invert(n, dual, n - 1)?);
        set = bit(n - 1) - 1;
    }
    None
}

pub(super) fn search_fourier(g: &Completion, root: usize, extended: bool) -> Option<Move> {
    let n = g.order();
    let mut set = (bit(n) - 1) ^ bit(root);
    let mut adj = adjacency(g.edges());
    let mut chain = Vec::new();
    let mut seen = Vec::new();
    loop {
        let faces = Faces::find(&adj, set)?;
        if faces.0.iter().all(|f| f.len() <= 4) {
            if chain.is_empty() {
                return Some(Move::Fourier { root, faces });
            }
            chain.push(faces);
            return Some(Move::ExtendedFourier { root, chain });
        }
        if !extended || chain.len() >= 63 || seen.contains(&adj) {
            return None;
        }
        seen.push(adj);
        let edges = faces.dual(&adj, set)?;
        adj = adjacency(&invert(n, edges, n - 1)?);
        set = bit(n - 1) - 1;
        chain.push(faces);
    }
}

/// Hu, Schnetz, Shaw and Yeats's Fourier split. The marking of the three
/// terminal edges is part of the certificate, even if some are absent.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Split {
    /// Terminals [0,1,z,∞], with ∞ removed before the duality.
    pub cut: [usize; 4],
    /// Interior of the side to dualise.
    pub left: u32,
    /// Bit i assigns the edge opposite terminal i to the left side.
    pub assigned: u8,
    /// Sphere after adding the boundary triangle. Collapse any resulting
    /// terminal double edges first. The replay restores the digons.
    pub faces: Faces,
}

fn triangle([a, b, c, _]: [usize; 4]) -> [Edge; 3] {
    [(b, c), (a, c), (a, b)]
}

struct Piece {
    adj: Rows,
    set: u32,
    fixed: Vec<Edge>,
    available: u8,
    needed: u32,
}

impl Piece {
    fn new(n: usize, edges: &[Edge], cut: [usize; 4], left: u32) -> Option<Self> {
        let root = cut[3];
        if root >= n {
            return None;
        }
        let (sep, right) = separate(n, &completed_adj(n, edges, root), &cut, left)?;
        let terms = sep ^ bit(root);
        let mut changed = Vec::new();
        let mut fixed = Vec::new();
        let mut available = 0;
        for &(u, v) in edges {
            if u == root || v == root {
                continue;
            }
            let ends = bit(u) | bit(v);
            if ends & left != 0 {
                changed.push((u, v));
            } else if ends & right != 0 {
                fixed.push((u, v));
            } else {
                let i = cut.iter().position(|&x| ends & bit(x) == 0)?;
                available |= 1u8 << i;
            }
        }
        // m = E - 2*V_internal must be exactly 2, counting terminal
        // edges assigned to this side but not the added triangle.
        let needed = (2 * left.count_ones() + 2).checked_sub(changed.len() as u32)?;
        if needed > available.count_ones() {
            return None;
        }
        changed.extend(triangle(cut));
        Some(Self {
            adj: adjacency(&changed),
            set: left | terms,
            fixed,
            available,
            needed,
        })
    }
}

pub(super) fn splits(
    n: usize,
    edges: &[Edge],
    cut: [usize; 4],
    left: u32,
    mut emit: impl FnMut(Split),
) {
    let Some(piece) = Piece::new(n, edges, cut, left) else {
        return;
    };
    let Some(faces) = Faces::find(&piece.adj, piece.set) else {
        return;
    };
    for assigned in 0u8..8 {
        if assigned & !piece.available == 0 && assigned.count_ones() == piece.needed {
            emit(Split {
                cut,
                left,
                assigned,
                faces: faces.clone(),
            });
        }
    }
}

impl Split {
    fn transform(&self, n: usize, edges: &[Edge]) -> Option<Vec<Edge>> {
        let cut = self.cut;
        let root = cut[3];
        let piece = Piece::new(n, edges, cut, self.left)?;
        if self.assigned & !piece.available != 0 || self.assigned.count_ones() != piece.needed {
            return None;
        }
        let mut fixed = piece.fixed;
        let mut augmented = piece.adj;
        for (i, (a, b)) in triangle(cut).into_iter().enumerate() {
            if self.assigned & (1 << i) == 0 {
                augmented[a] &= !bit(b);
                augmented[b] &= !bit(a);
                if piece.available & (1 << i) != 0 {
                    fixed.push((a, b));
                }
            }
        }
        let right = (bit(n) - 1) ^ self.left ^ bit(root);
        if !connected(&augmented, piece.set) || !connected(&adjacency(&fixed), right) {
            return None;
        }

        let faces = &self.faces.0;
        let dual = self.faces.dual(&piece.adj, piece.set)?;
        let outer = faces
            .iter()
            .position(|f| f.len() == 3 && cut[..3].iter().all(|v| f.contains(v)))?;
        let mut rename = vec![None; faces.len()];
        for (i, (u, v)) in triangle(cut).into_iter().enumerate() {
            let (j, _) = faces.iter().enumerate().find(|(j, f)| {
                *j != outer
                    && (0..f.len()).any(|k| {
                        let a = f[k];
                        let b = f[(k + 1) % f.len()];
                        (a == u && b == v) || (a == v && b == u)
                    })
            })?;
            if self.assigned & (1 << i) == 0 {
                if rename[j].replace(cut[i]).is_some() {
                    return None;
                }
            } else {
                // In the expanded map the new digon is the terminal.
                // Its edge to face j survives deletion of the outer star.
                fixed.push((cut[i], N + j));
            }
        }
        let mut labels = vertices(self.left);
        for (j, number) in rename.iter_mut().enumerate() {
            if j != outer && number.is_none() {
                *number = Some(labels.next()?);
            }
        }
        if labels.next().is_some() {
            return None;
        }
        for (_, v) in &mut fixed {
            if *v >= N {
                *v = rename[*v - N]?
            }
        }
        for (i, j) in dual {
            if i != outer && j != outer {
                fixed.push((rename[i]?, rename[j]?))
            }
        }
        Some(fixed)
    }
}

// Reconstruct incidence to infinity (a nonzero weight of 4-d) from
// unit-weight finite edges. Only incidence is used for the separator.
fn completed_adj(n: usize, edges: &[Edge], root: usize) -> Rows {
    let mut adj = adjacency(edges);
    adj[root] = 0;
    for v in vertices((bit(n) - 1) ^ bit(root)) {
        adj[v] &= !bit(root);
        if adj[v].count_ones() != 4 {
            adj[root] |= bit(v);
            adj[v] |= bit(root);
        }
    }
    adj
}

pub(super) fn split_chain(g: &Completion, chain: &[Split]) -> Option<Vec<Edge>> {
    let root = chain.first()?.cut[3];
    let n = g.order();
    let mut edges = g.edges().to_vec();
    for (i, s) in chain.iter().enumerate() {
        if s.cut[3] != root {
            return None;
        }
        let out = s.transform(n, &edges)?;
        if i + 1 == chain.len() {
            return close(n, out, root);
        }
        edges = invert(n, out, root)?;
    }
    None
}

pub(super) fn search_splits(g: &Completion, moves: &mut Vec<Move>) {
    use std::collections::{BTreeSet, VecDeque};
    let n = g.order();
    let mut seen = BTreeSet::new();
    let mut todo = VecDeque::new();
    let mut more = Vec::new();
    let mut follow =
        |steps: &[Split], s: Split, es: &[Edge], queue: &mut VecDeque<(Vec<Split>, Vec<Edge>)>| {
            let root = s.cut[3];
            let Some(out) = s.transform(n, es) else {
                return;
            };
            if !steps.is_empty() && close(n, out.clone(), root).is_some() {
                let mut chain = steps.to_vec();
                chain.push(s);
                more.push(Move::ExtendedSplit(chain));
            } else if let Some(next) = invert(n, out, root) {
                let Ok(graph) = crate::sparse::Graph::new(vec![0; n], &next) else {
                    return;
                };
                let key = graph.relabel(&graph.canonicalise().image).unwrap();
                if seen.len() < 1000 && seen.insert(key) {
                    let mut chain = steps.to_vec();
                    chain.push(s);
                    queue.push_back((chain, next));
                }
            }
        };
    for m in moves.iter() {
        if let Move::Split(s) = m {
            follow(&[], s.clone(), g.edges(), &mut todo)
        }
    }
    while let Some((steps, es)) = todo.pop_front() {
        let root = steps[0].cut[3];
        let adj = completed_adj(n, &es, root);
        super::separations(&adj, n, |mut cut: [usize; 4], left, right| {
            let Some(i) = cut.iter().position(|&x| x == root) else {
                return;
            };
            cut.swap(3, i);
            for side in [left, right] {
                splits(n, &es, cut, side, |s| follow(&steps, s, &es, &mut todo));
            }
        });
    }
    moves.extend(more);
}
