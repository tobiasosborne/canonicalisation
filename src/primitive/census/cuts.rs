//! Small edge cuts, by growing sets that such a cut need not divide.
//!
//! Call a set of vertices *thin* if at most four edges leave it and at least
//! two vertices lie on either side. Suppose that a thin set avoids a set `X`.
//! If a vertex has two neighbours in `X`, then some thin set avoids this
//! vertex as well, because moving the vertex across the cut adds no edge to
//! it. Growing `X` in this way usually exhausts the graph. If it stops early,
//! a flow decides whether some thin set contains one more vertex.
//!
//! For the flow, orient the edges along closed trails, so that two arcs enter
//! and two leave every vertex. The arcs entering and leaving a set are equally
//! many. A thin set is then a set entered by at most two arcs, and two units
//! of flow suffice to find it.

use super::MAX_VERTICES as N;
use super::cells::{all, bits};

type Arcs = [u32; N];

/// Out-neighbours for an orientation with two arcs into and out of each vertex.
fn orient(adj: &[u32]) -> Arcs {
    let mut left = [0; N];
    left[..adj.len()].copy_from_slice(adj);
    let mut out = [0; N];
    for start in 0..adj.len() {
        // Even degrees bring every maximal trail back to its start.
        while left[start] != 0 {
            let mut v = start;
            while left[v] != 0 {
                let w = left[v].trailing_zeros() as usize;
                left[v] &= left[v] - 1;
                left[w] &= !(1 << v);
                out[v] |= 1 << w;
                v = w;
            }
        }
    }
    out
}

/// Vertices reachable from `source` without entering `blocked`.
fn reach(arcs: &[u32], source: u32, blocked: u32) -> u32 {
    let (mut seen, mut todo) = (source, source);
    while todo != 0 {
        let v = todo.trailing_zeros() as usize;
        todo &= todo - 1;
        let new = arcs[v] & !(seen | blocked);
        seen |= new;
        todo |= new;
    }
    seen
}

/// Send one unit from `source` to `target` by reversing the arcs of a path.
fn augment(arcs: &mut Arcs, source: u32, target: usize) -> bool {
    let mut parent = [0u8; N];
    let (mut seen, mut todo) = (source, source);
    while todo != 0 {
        let v = todo.trailing_zeros() as usize;
        todo &= todo - 1;
        let new = arcs[v] & !seen;
        for w in bits(new) {
            parent[w] = v as u8;
        }
        seen |= new;
        todo |= new;
        if new >> target & 1 != 0 {
            let mut w = target;
            while source >> w & 1 == 0 {
                let v = usize::from(parent[w]);
                arcs[v] &= !(1 << w);
                arcs[w] |= 1 << v;
                w = v;
            }
            return true;
        }
    }
    false
}

/// The largest side, away from `source`, of a cut that separates `target`
/// from `source` and is left by at most `units` arcs. Ignores the singleton
/// `target` itself, which two arcs enter.
fn separate(out: &Arcs, whole: u32, source: u32, target: usize, units: usize) -> Option<u32> {
    let mut arcs = *out;
    for _ in 0..units {
        if !augment(&mut arcs, source, target) {
            return Some(whole & !reach(&arcs, source, 1 << target));
        }
    }
    let side = whole & !reach(&arcs, source, 1 << target);
    if units == 2 {
        return (side != 1 << target).then_some(side);
    }
    // More than the permitted number of units arrive.
    (!augment(&mut arcs, source, target)).then_some(side)
}

/// Some three vertices joined to each other.
fn triangle(adj: &[u32]) -> Option<u32> {
    (0..adj.len()).find_map(|u| {
        let edges = bits(adj[u] & (!1 << u));
        edges.map(|v| (v, adj[u] & adj[v])).find_map(|(v, common)| {
            (common != 0).then(|| 1 << u | 1 << v | (common & common.wrapping_neg()))
        })
    })
}

/// One side of a cut by at most `2 * units` edges with at least two vertices
/// on either side, for a connected simple quartic graph and one or two units.
pub(super) fn cut(adj: &[u32], units: usize) -> Option<u32> {
    // One side of any cut contains two vertices of a given triangle, and the
    // third has two neighbours there.
    if let Some(source) = triangle(adj) {
        return avoiding(adj, source, units);
    }
    // The side that contains 0 contains one of its neighbours.
    bits(adj[0]).find_map(|v| avoiding(adj, 1 | 1 << v, units))
}

/// A thin set, if there is one that avoids `source`.
fn avoiding(adj: &[u32], mut source: u32, units: usize) -> Option<u32> {
    let whole = all(adj.len());
    let mut arcs = None;
    // Vertices with at least one and with at least two neighbours in source.
    let (mut one, mut two) = (0, 0);
    let mut new = source;
    loop {
        while new != 0 {
            let v = new.trailing_zeros() as usize;
            two |= one & adj[v];
            one |= adj[v];
            new = (new & (new - 1)) | (two & !source);
            source |= new;
        }
        // At most three vertices span at most three edges. Six edges or more
        // leave them.
        let rest = whole & !source;
        if rest.count_ones() < 4 {
            return None;
        }
        let target = (one & rest).trailing_zeros() as usize;
        let arcs = arcs.get_or_insert_with(|| orient(adj));
        if let Some(side) = separate(arcs, whole, source, target, units) {
            return Some(side);
        }
        new = 1 << target;
        source |= new;
    }
}

/// Whether the removal of one vertex disconnects a connected graph.
pub(super) fn articulated(adj: &[u32]) -> bool {
    (0..adj.len()).any(|v| {
        let rest = all(adj.len()) & !(1 << v);
        reach(adj, rest & rest.wrapping_neg(), 1 << v) != rest
    })
}

/// Try to join all neighbours of `v` outside `blocked` to different vertices
/// of `ends` by disjoint paths. Every path takes the first way it finds, so
/// that failure proves nothing.
fn fan(adj: &[u32], v: usize, ends: u32, mut blocked: u32) -> bool {
    blocked |= 1 << v | adj[v] & ends;
    let starts = adj[v] & !blocked;
    blocked |= starts;
    for start in bits(starts) {
        let mut layers = [0; N];
        let (mut seen, mut depth) = (blocked, 0);
        layers[0] = 1 << start;
        while layers[depth] & ends == 0 {
            let next = bits(layers[depth]).fold(0, |s, w| s | adj[w]) & !seen;
            if next == 0 {
                return false;
            }
            seen |= next;
            depth += 1;
            layers[depth] = next;
        }
        let mut w = (layers[depth] & ends).trailing_zeros() as usize;
        blocked |= 1 << w;
        for &layer in layers[..depth].iter().rev() {
            w = (layer & adj[w]).trailing_zeros() as usize;
            blocked |= 1 << w;
        }
    }
    true
}

/// Disjoint paths that rule out every separation by three vertices.
fn joined(adj: &[u32]) -> bool {
    // If 0 separates two of its neighbours from the other two, the first is
    // separated from the second or the third.
    let mut others = bits(adj[0]);
    let (a, b, c) = match (others.next(), others.next(), others.next()) {
        (Some(a), Some(b), Some(c)) => (a, b, c),
        _ => return false,
    };
    for v in [b, c] {
        if adj[a] >> v & 1 == 0 && !fan(adj, v, adj[a] & !1, 1 | 1 << a) {
            return false;
        }
    }
    // Otherwise some side never gains a vertex. Four disjoint paths from
    // there to the present set would need four ends.
    let mut near = adj[0];
    // Vertices with at least 1, 2, 3 and 4 neighbours in this set.
    let mut seen = [0; 4];
    let mut new = near;
    loop {
        for v in bits(new) {
            for i in (1..4).rev() {
                seen[i] |= seen[i - 1] & adj[v];
            }
            seen[0] |= adj[v];
        }
        near |= new;
        let far = all(adj.len()) & !(near | 1);
        if far == 0 {
            return true;
        }
        new = seen[3] & far;
        if new == 0 {
            let next = seen.iter().rev().map(|s| s & far).find(|&s| s != 0);
            let v = next.map_or(0, u32::trailing_zeros) as usize;
            if !fan(adj, v, near, 1) {
                return false;
            }
            new = 1 << v;
        }
    }
}

/// Three vertices whose removal disconnects a connected graph.
pub(super) fn triple(adj: &[u32]) -> Option<[usize; 3]> {
    if joined(adj) {
        return None;
    }
    let n = adj.len();
    for a in 0..n {
        for b in a + 1..n {
            for c in b + 1..n {
                let gone = 1 << a | 1 << b | 1 << c;
                let rest = all(n) & !gone;
                if reach(adj, rest & rest.wrapping_neg(), gone) != rest {
                    return Some([a, b, c]);
                }
            }
        }
    }
    None
}
