//! Canonical labellings of simple undirected graphs with labelled vertex colours.
//!
//! Vertices are numbered from zero. All vertex maps are **pushforwards**.
//! The representative is specific to this algorithm. It need not minimise
//! the adjacency matrix or the tensor word lexicographically.

mod cfi;
mod coverage;
mod dimacs;
mod flags;
mod ir;
mod plane;
mod product;
mod tensor;

use crate::order::Order;
pub use coverage::{Coverage, Exhausted};
pub use dimacs::{parse_dimacs, write_labelling};
pub use flags::{Flag, FlagError};
use std::fmt;

/// Invalid sparse graph or vertex map.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// An endpoint is out of range.
    Endpoint(usize),
    /// An edge has equal endpoints.
    Loop(usize),
    /// An unordered pair occurs twice.
    Repeated(usize, usize),
    /// Expected a permutation of the vertices.
    Permutation,
}

impl fmt::Display for Error {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Endpoint(v) => write!(out, "invalid endpoint {v}"),
            Self::Loop(v) => write!(out, "loop at vertex {v}"),
            Self::Repeated(u, v) => write!(out, "repeated edge between {u} and {v}"),
            Self::Permutation => out.write_str("expected a permutation of the vertices"),
        }
    }
}

impl std::error::Error for Error {}

/// A finite graph with undirected edges, without loops or multiple edges.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Graph {
    colours: Vec<usize>,
    adj: Vec<Vec<usize>>,
}

/// All transports to one canonical graph. Compose any element of the
/// generated group with `image` (apply the group element first).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Labelling {
    /// The canonical number of each input vertex.
    pub image: Vec<usize>,
    /// Generators reported for the full automorphism group on the input vertices.
    pub generators: Vec<Vec<usize>>,
    /// The order reported for that group. A witness check confirms the
    /// generated subgroup. Only a coverage replay shows nothing is missing.
    pub order: Order,
}

fn inverse(p: &[usize]) -> Vec<usize> {
    let mut inv = vec![0; p.len()];
    for (x, &y) in p.iter().enumerate() {
        inv[y] = x;
    }
    inv
}

fn permutation(n: usize, p: &[usize]) -> bool {
    let mut seen = vec![false; n];
    n == p.len()
        && p.iter()
            .all(|&x| x < n && !std::mem::replace(&mut seen[x], true))
}

impl Graph {
    /// Constructs a graph on `0..colours.len()`. Supply each edge once.
    ///
    /// # Errors
    ///
    /// Rejects bad endpoints, loops and repeated edges.
    pub fn new(colours: Vec<usize>, edges: &[(usize, usize)]) -> Result<Self, Error> {
        let mut adj = vec![Vec::new(); colours.len()];
        for &(u, v) in edges {
            if u == v {
                return Err(Error::Loop(u));
            }
            adj.get_mut(u).ok_or(Error::Endpoint(u))?.push(v);
            adj.get_mut(v).ok_or(Error::Endpoint(v))?.push(u);
        }
        for (u, row) in adj.iter_mut().enumerate() {
            row.sort_unstable();
            if let Some(pair) = row.windows(2).find(|p| p[0] == p[1]) {
                return Err(Error::Repeated(u, pair[0]));
            }
        }
        Ok(Self { colours, adj })
    }

    /// The number of vertices.
    pub fn len(&self) -> usize {
        self.colours.len()
    }

    /// Whether there are no vertices.
    pub fn is_empty(&self) -> bool {
        self.colours.is_empty()
    }

    /// The numeric colour of each vertex.
    pub fn colours(&self) -> &[usize] {
        &self.colours
    }

    /// Sorted neighbours in vertex order.
    pub fn adjacency(&self) -> &[Vec<usize>] {
        &self.adj
    }

    /// Each edge once, smaller endpoint first.
    pub fn edges(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.adj.iter().enumerate().flat_map(|(u, row)| {
            row.iter()
                .copied()
                .filter(move |&v| u < v)
                .map(move |v| (u, v))
        })
    }

    /// Renumbers vertices by a pushforward.
    ///
    /// # Errors
    ///
    /// Returns an error unless `p` permutes the vertices.
    pub fn relabel(&self, p: &[usize]) -> Result<Self, Error> {
        if !permutation(self.len(), p) {
            return Err(Error::Permutation);
        }
        let mut colours = vec![0; self.len()];
        let mut adj = vec![Vec::new(); self.len()];
        for (u, &v) in p.iter().enumerate() {
            colours[v] = self.colours[u];
            adj[v] = self.adj[u].iter().map(|&x| p[x]).collect();
            adj[v].sort_unstable();
        }
        Ok(Self { colours, adj })
    }

    /// Checks bijectivity, colours and every incidence.
    pub fn is_automorphism(&self, p: &[usize]) -> bool {
        permutation(self.len(), p)
            && p.iter().enumerate().all(|(u, &v)| {
                self.colours[u] == self.colours[v]
                    && self.adj[u].len() == self.adj[v].len()
                    && self.adj[u]
                        .iter()
                        .all(|&x| self.adj[v].binary_search(&p[x]).is_ok())
            })
    }

    /// Canonicalises the graph, retaining the full group on its input.
    pub fn canonicalise(&self) -> Labelling {
        product::components(self).unwrap_or_else(|| self.connected())
    }

    fn connected(&self) -> Labelling {
        cfi::solve(self)
            .or_else(|| plane::solve(self))
            .or_else(|| product::twins(self))
            .unwrap_or_else(|| ir::solve(self))
    }
}

impl Labelling {
    /// Check the transporter, each input automorphism and the exact order
    /// of the subgroup they generate, by an independent stabiliser chain.
    /// This does not certify canonicality or exclude a larger group.
    pub fn check_witnesses(&self, graph: &Graph, representative: &Graph) -> bool {
        use crate::group::{Permutation, StabilizerChain};
        if graph.relabel(&self.image).as_ref() != Ok(representative)
            || !self.generators.iter().all(|p| graph.is_automorphism(p))
        {
            return false;
        }
        let perms: Vec<_> = self
            .generators
            .iter()
            .map(|p| Permutation::new(p.clone()).unwrap())
            .collect();
        let chain = StabilizerChain::build(graph.len(), &perms).unwrap();
        chain.order_factors().iter().copied().product::<Order>() == self.order
    }
}
