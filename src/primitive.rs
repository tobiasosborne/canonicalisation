//! Completed primitive, massless scalar φ⁴ graphs in four dimensions.
//!
//! Vertices are numbered from zero. Each edge occurs once, with either
//! orientation. Parallel copies are distinct occurrences. See
//! `docs/primitive.md` for the precise period identities and trust boundaries.

pub mod census;
mod moves;
mod quotient;
pub use moves::{Faces, Move, Product, Split, Twist};
pub use quotient::{Factorisation, Image, Link, Quotient, QuotientError, Route};

use std::fmt;

/// One undirected edge occurrence.
pub type Edge = (usize, usize);

/// Exhaustive checker's upper bound. Work is exponential in the order.
pub const MAX_VERTICES: usize = 24;

/// Failures of the input contract, distinct from a subdivergence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// The order is outside 3..=24.
    Order(usize),
    /// A quartic graph on n vertices must have exactly 2n edges.
    EdgeCount,
    /// A vertex is outside the graph.
    Vertex(usize),
    /// Tadpoles are excluded, even at order three.
    Loop(usize),
    /// The vertex does not have degree four.
    Degree(usize),
    /// A well-formed graph failed the primitive test.
    Subdivergence(Cut),
}

impl fmt::Display for Error {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Order(n) => write!(out, "expected 3..={MAX_VERTICES} vertices, got {n}"),
            Self::EdgeCount => out.write_str("wrong number of quartic edges"),
            Self::Vertex(v) => write!(out, "vertex {v} out of range"),
            Self::Loop(v) => write!(out, "tadpole at {v}"),
            Self::Degree(v) => write!(out, "vertex {v} is not quartic"),
            Self::Subdivergence(c) => write!(out, "cut of size {} at mask {}", c.width, c.side),
        }
    }
}

impl std::error::Error for Error {}

/// Witness of a nontrivial cut of size at most four.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cut {
    /// Bit i selects vertex i.
    pub side: u32,
    /// Number of crossing edge occurrences.
    pub width: usize,
}

fn validate(n: usize, edges: &[Edge]) -> Result<(), Error> {
    if !(3..=MAX_VERTICES).contains(&n) {
        return Err(Error::Order(n));
    }
    if edges.len() != 2 * n {
        return Err(Error::EdgeCount);
    }
    let mut degree = [0; MAX_VERTICES];
    for &(u, v) in edges {
        if u.max(v) >= n {
            return Err(Error::Vertex(u.max(v)));
        }
        if u == v {
            return Err(Error::Loop(u));
        }
        degree[u] += 1;
        degree[v] += 1;
    }
    if let Some(v) = degree[..n].iter().position(|&d| d != 4) {
        return Err(Error::Degree(v));
    }
    Ok(())
}

impl Cut {
    /// Check just this witness against the caller's original multigraph.
    pub fn verify(&self, n: usize, edges: &[Edge]) -> bool {
        validate(n, edges).is_ok()
            && self.side >> n == 0
            && (2..=n - 2).contains(&(self.side.count_ones() as usize))
            && self.width <= 4
            && self.width == width(edges, self.side)
    }
}

fn width(edges: &[Edge], side: u32) -> usize {
    edges
        .iter()
        .map(|&(u, v)| (((side >> u) ^ (side >> v)) & 1) as usize)
        .sum()
}

/// Exhaustive independent decision on a raw edge list. Returns `None` on
/// success, or one replayable obstruction. No connectivity promise is needed.
///
/// # Errors
/// Rejects unsupported orders, invalid endpoints, loops and nonquartic inputs.
pub fn obstruction(n: usize, edges: &[Edge]) -> Result<Option<Cut>, Error> {
    validate(n, edges)?;
    // Exactly one side omits n-1. Odd cuts are impossible by quarticity.
    for side in 1u32..1 << (n - 1) {
        if (2..=n - 2).contains(&(side.count_ones() as usize)) {
            let width = width(edges, side);
            if width <= 4 {
                return Ok(Some(Cut { side, width }));
            }
        }
    }
    Ok(None)
}

/// Rejects invalid inputs as well as graphs with a nontrivial small cut.
pub fn is_primitive(n: usize, edges: &[Edge]) -> bool {
    obstruction(n, edges) == Ok(None)
}

fn normalise(edges: &mut [Edge]) {
    for (u, v) in edges.iter_mut() {
        if *u > *v {
            std::mem::swap(u, v);
        }
    }
    edges.sort_unstable();
}

/// A completed primitive graph in the caller's numbering, with sorted edges.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct Completion {
    edges: Vec<Edge>,
}

/// Four indistinguishable legs attached to vertices of a decompletion.
/// Vertex numbers above the removed vertex have been shifted down by one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FourPoint {
    /// Number of internal vertices.
    pub vertices: usize,
    /// Internal propagators only.
    pub edges: Vec<Edge>,
    /// Endpoints with multiplicity, in no prescribed order.
    pub legs: [usize; 4],
}

impl FourPoint {
    /// Attach all four legs to a fresh vertex numbered `vertices`.
    ///
    /// # Errors
    /// Requires a valid primitive completion. Checks every leg independently.
    pub fn complete(&self) -> Result<Completion, Error> {
        if !(2..MAX_VERTICES).contains(&self.vertices) {
            return Err(Error::Order(self.vertices.saturating_add(1)));
        }
        if self.edges.len() != 2 * self.vertices - 2 {
            return Err(Error::EdgeCount);
        }
        for &(u, v) in &self.edges {
            if u.max(v) >= self.vertices {
                return Err(Error::Vertex(u.max(v)));
            }
        }
        let mut edges = self.edges.clone();
        edges.extend(self.legs.map(|v| (v, self.vertices)));
        Completion::new(self.vertices + 1, &edges)
    }
}

impl Completion {
    /// Validate a caller's edge list and check every nontrivial cut.
    ///
    /// # Errors
    /// Invalid graphs and failed primitive tests have distinct errors.
    pub fn new(n: usize, edges: &[Edge]) -> Result<Self, Error> {
        if let Some(cut) = obstruction(n, edges)? {
            return Err(Error::Subdivergence(cut));
        }
        let mut edges = edges.to_vec();
        normalise(&mut edges);
        Ok(Self { edges })
    }

    /// Number of vertices including the completion vertex.
    pub fn order(&self) -> usize {
        self.edges.len() / 2
    }

    /// First Betti number of any decompletion.
    pub fn loops(&self) -> usize {
        self.order() - 2
    }

    /// Sorted unordered edge occurrences.
    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }

    /// Delete one vertex and keep its incident half-edges as legs.
    pub fn decomplete(&self, root: usize) -> Option<FourPoint> {
        if root >= self.order() {
            return None;
        }
        let renumber = |v| v - usize::from(v > root);
        let mut legs = Vec::new();
        let mut edges = Vec::new();
        for &(u, v) in &self.edges {
            if u == root || v == root {
                legs.push(renumber(if u == root { v } else { u }));
            } else {
                edges.push((renumber(u), renumber(v)));
            }
        }
        legs.sort_unstable();
        Some(FourPoint {
            vertices: self.order() - 1,
            edges,
            legs: legs.try_into().unwrap(),
        })
    }

    /// Vertex orbits, hence isomorphism classes of decompletions with
    /// unlabelled legs. Uses the independent sparse labeller on simple graphs.
    pub fn roots(&self) -> Vec<Vec<usize>> {
        let n = self.order();
        if n == 3 {
            return vec![vec![0, 1, 2]];
        }
        let generators = crate::sparse::Graph::new(vec![0; n], self.edges())
            .unwrap()
            .canonicalise()
            .generators;
        let mut seen = vec![false; n];
        let mut classes = Vec::new();
        for v in 0..n {
            if seen[v] {
                continue;
            }
            let mut orbit = vec![v];
            seen[v] = true;
            let mut i = 0;
            while i < orbit.len() {
                for g in &generators {
                    let w = g[orbit[i]];
                    if !seen[w] {
                        seen[w] = true;
                        orbit.push(w);
                    }
                }
                i += 1;
            }
            orbit.sort_unstable();
            classes.push(orbit);
        }
        classes
    }
}
