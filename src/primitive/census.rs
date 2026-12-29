//! Every completed primitive graph once, with its vertex symmetry.
//!
//! A completed primitive graph is a loopless quartic graph on at least three
//! vertices in which every cut by at most four edges isolates one vertex. It
//! has $L+2$ vertices if its decompletions have $L$ loops. Apart from the
//! double triangle on three vertices it is simple and has at least five.
//!
//! [`visit`] generates these graphs without storing or comparing them.
//! [`label`] sends any connected simple quartic graph to the numbering used
//! by [`visit`]. The upper triangle of the adjacency matrix, read by rows, is
//! the greatest among all numberings. [`crate::quartic`] uses the same
//! representative. [`small_cut`] returns a side of a forbidden cut.
//!
//! ```
//! use canonicalisation::primitive::census::{label, small_cut, visit};
//!
//! let mut orders = Vec::new();
//! visit(7, |edges, order| {
//!     assert_eq!(small_cut(7, edges), Ok(None));
//!     assert_eq!(label(7, edges).unwrap(), ((0..7).collect(), order));
//!     orders.push(order);
//! })?;
//! orders.sort();
//! assert_eq!(orders, [14, 48]);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```
//!
//! The search tree can be divided into any number of [`Part`]s that are
//! independent of each other. A [`Tally`] of a part counts graphs by
//! connectivity and symmetry, and tallies of all parts add up to the whole.

mod cells;
mod cuts;
mod generate;
mod label;

use cells::{all, bits};
use std::collections::BTreeMap;
use std::fmt;

/// Upper bound on the number of vertices. A complete census is out of reach
/// long before.
pub const MAX_VERTICES: usize = 32;

/// The row at which the search tree is divided.
const SPLIT: usize = 7;

/// Input outside the domain of the census.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// The number of vertices is not between 3 and [`MAX_VERTICES`].
    Vertices(usize),
    /// This edge, by position, has an endpoint outside the graph.
    Endpoint(usize),
    /// This edge joins a vertex to itself.
    Loop(usize),
    /// This edge repeats an earlier one. Only the double triangle on three
    /// vertices has a label in spite of its parallel edges.
    Parallel(usize),
    /// This vertex does not have degree four.
    Valence { vertex: usize, actual: usize },
    /// The graph is not connected.
    Disconnected,
    /// The index of a part must lie below the positive number of parts.
    Part { index: u64, count: u64 },
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Vertices(n) => {
                write!(f, "{n} vertices, expected between 3 and {MAX_VERTICES}")
            }
            Self::Endpoint(i) => write!(f, "edge {i} has an endpoint outside the graph"),
            Self::Loop(i) => write!(f, "edge {i} is a loop"),
            Self::Parallel(i) => write!(f, "edge {i} repeats an earlier edge"),
            Self::Valence { vertex, actual } => {
                write!(f, "vertex {vertex} has degree {actual}, expected four")
            }
            Self::Disconnected => write!(f, "the graph is not connected"),
            Self::Part { index, count } => write!(f, "there is no part {index} of {count}"),
        }
    }
}

impl std::error::Error for Error {}

/// One of `count` disjoint shares of the search tree, numbered from zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Part {
    pub index: u64,
    pub count: u64,
}

impl Part {
    /// The whole search tree.
    pub const WHOLE: Self = Self { index: 0, count: 1 };
}

const TRIANGLE: [(usize, usize); 6] = [(0, 1), (0, 1), (0, 2), (0, 2), (1, 2), (1, 2)];

// Neighbours, and the first edge that repeats an earlier one.
type Input = ([u32; MAX_VERTICES], Option<usize>);

fn read(n: usize, edges: &[(usize, usize)]) -> Result<Input, Error> {
    if !(3..=MAX_VERTICES).contains(&n) {
        return Err(Error::Vertices(n));
    }
    let (mut adj, mut degree) = ([0; MAX_VERTICES], [0; MAX_VERTICES]);
    let mut parallel = None;
    for (i, &(a, b)) in edges.iter().enumerate() {
        if a >= n || b >= n {
            return Err(Error::Endpoint(i));
        }
        if a == b {
            return Err(Error::Loop(i));
        }
        if adj[a] >> b & 1 != 0 {
            parallel = parallel.or(Some(i));
        }
        adj[a] |= 1 << b;
        adj[b] |= 1 << a;
        degree[a] += 1;
        degree[b] += 1;
    }
    match degree[..n].iter().position(|&d| d != 4) {
        Some(vertex) => Err(Error::Valence {
            vertex,
            actual: degree[vertex],
        }),
        None => Ok((adj, parallel)),
    }
}

/// The vertices joined to vertex 0.
fn component(adj: &[u32]) -> u32 {
    let (mut seen, mut todo) = (1, 1u32);
    while todo != 0 {
        let v = todo.trailing_zeros() as usize;
        todo = (todo & (todo - 1)) | (adj[v] & !seen);
        seen |= adj[v];
    }
    seen
}

// A connected graph without parallel edges, or the double triangle.
fn simple(n: usize, edges: &[(usize, usize)]) -> Result<[u32; MAX_VERTICES], Error> {
    let (adj, parallel) = read(n, edges)?;
    match parallel {
        Some(edge) if n > 3 => Err(Error::Parallel(edge)),
        _ if component(&adj[..n]) != all(n) => Err(Error::Disconnected),
        _ => Ok(adj),
    }
}

/// The position of each vertex in the numbering of [`visit`], and the order
/// of the vertex automorphism group. The order of the edges and of their
/// endpoints is irrelevant.
///
/// The time grows with the group order, which can reach $n2^{n/2}$.
///
/// # Errors
/// Accepts the double triangle and connected simple quartic graphs with at
/// most [`MAX_VERTICES`] vertices.
pub fn label(n: usize, edges: &[(usize, usize)]) -> Result<(Vec<usize>, u128), Error> {
    let adj = simple(n, edges)?;
    if n == 3 {
        return Ok((vec![0, 1, 2], 6));
    }
    let found = label::search(n, &adj);
    let mut position = vec![0; n];
    for (i, &v) in found.order[..n].iter().enumerate() {
        position[usize::from(v)] = i;
    }
    Ok((position, u128::from(found.count)))
}

/// The least vertex of each orbit of the automorphism group. The removal of
/// these vertices gives each decompletion once, with unlabelled legs.
///
/// # Errors
/// The domain is the same as for [`label`].
pub fn decompletions(n: usize, edges: &[(usize, usize)]) -> Result<Vec<usize>, Error> {
    let adj = simple(n, edges)?;
    if n == 3 {
        return Ok(vec![0]);
    }
    Ok(label::search(n, &adj).orbits(n).collect())
}

/// Three vertices whose removal disconnects the graph. A completed primitive
/// graph is a product exactly if there are such vertices.
///
/// # Errors
/// The domain is the same as for [`label`].
pub fn separating_triple(n: usize, edges: &[(usize, usize)]) -> Result<Option<[usize; 3]>, Error> {
    let adj = simple(n, edges)?;
    Ok(if n == 3 {
        None
    } else {
        cuts::triple(&adj[..n])
    })
}

/// One side of a cut by at most four edges that leaves at least two vertices
/// on both sides, or `None` if the graph is completed primitive. The input is
/// any quartic graph without loops. The work is quadratic in `n`.
///
/// # Errors
/// Rejects loops, other degrees and unsupported numbers of vertices.
pub fn small_cut(n: usize, edges: &[(usize, usize)]) -> Result<Option<Vec<usize>>, Error> {
    let (adj, parallel) = read(n, edges)?;
    if n == 3 {
        return Ok(None);
    }
    if let Some(i) = parallel {
        // Two of the eight ends at these vertices meet each other twice.
        let (a, b) = edges[i];
        return Ok(Some(vec![a.min(b), a.max(b)]));
    }
    let part = component(&adj[..n]);
    let side = if part == all(n) {
        cuts::cut(&adj[..n], 2)
    } else {
        Some(part)
    };
    Ok(side.map(|side| bits(side).collect()))
}

/// Visit each completed primitive graph on `n` vertices once, with the order
/// of its vertex automorphism group. The edges are those of the canonical
/// numbering in lexicographic order. The order of the graphs is unspecified.
///
/// # Errors
/// Returns [`Error::Vertices`] without a call to `emit`.
pub fn visit(n: usize, emit: impl FnMut(&[(usize, usize)], u128)) -> Result<(), Error> {
    visit_part(n, Part::WHOLE, emit)
}

/// Like [`visit`] for one share of the graphs. For fixed `n` and `count` the
/// shares are disjoint and together contain every graph.
///
/// # Errors
/// Returns [`Error::Vertices`] or [`Error::Part`] without a call to `emit`.
pub fn visit_part(
    n: usize,
    part: Part,
    mut emit: impl FnMut(&[(usize, usize)], u128),
) -> Result<(), Error> {
    let mut edges = Vec::new();
    connected(n, part, &mut |adj, order| {
        if cuts::cut(adj, 2).is_none() {
            edges.clear();
            for (v, &row) in adj.iter().enumerate() {
                edges.extend(bits(row & (!1 << v)).map(|w| (v, w)));
            }
            emit(&edges, u128::from(order));
        }
    })?;
    if n == 3 && part.index == 0 {
        emit(&TRIANGLE, 6);
    }
    Ok(())
}

// All connected simple quartic graphs.
fn connected(n: usize, part: Part, emit: &mut dyn FnMut(&[u32], u64)) -> Result<(), Error> {
    if !(3..=MAX_VERTICES).contains(&n) {
        return Err(Error::Vertices(n));
    }
    let Part { index, count } = part;
    if index >= count {
        return Err(Error::Part { index, count });
    }
    if n >= 5 {
        generate::connected(n, part, emit);
    }
    Ok(())
}

/// Numbers of isomorphism classes on a fixed number of vertices, of simple
/// graphs apart from the double triangle.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Tally {
    pub vertices: usize,
    /// Connected quartic graphs.
    pub connected: u64,
    /// Those without a cut vertex.
    pub biconnected: u64,
    /// Those without a cut by two edges.
    pub four_edge_connected: u64,
    /// Completed primitive graphs by the order of their vertex group.
    pub primitive: BTreeMap<u64, u64>,
    /// Completed primitive graphs that three vertices do not separate, if
    /// requested. The others are products.
    pub irreducible: Option<u64>,
    /// Orbits of vertices of the completed primitive graphs, if requested.
    /// These are the primitive four-point graphs with unlabelled legs.
    pub decompletions: Option<u64>,
}

impl Tally {
    /// Count one share of the graphs. With `detail` also compute the last two
    /// fields, at additional cost for every primitive graph.
    ///
    /// # Errors
    /// Returns [`Error::Vertices`] or [`Error::Part`].
    pub fn new(n: usize, part: Part, detail: bool) -> Result<Self, Error> {
        let mut tally = Self {
            vertices: n,
            irreducible: detail.then_some(0),
            decompletions: detail.then_some(0),
            ..Self::default()
        };
        connected(n, part, &mut |adj, order| tally.add(adj, order))?;
        if n == 3 && part.index == 0 {
            tally.primitive.insert(6, 1);
            for field in [&mut tally.irreducible, &mut tally.decompletions] {
                *field = field.map(|_| 1);
            }
        }
        Ok(tally)
    }

    fn add(&mut self, adj: &[u32], order: u64) {
        self.connected += 1;
        if cuts::cut(adj, 2).is_some() {
            // The other edges at a cut vertex form two pairs, and either
            // pair is a cut by two edges.
            let split = cuts::cut(adj, 1).is_some();
            self.four_edge_connected += u64::from(!split);
            self.biconnected += u64::from(!split || !cuts::articulated(adj));
            return;
        }
        self.four_edge_connected += 1;
        self.biconnected += 1;
        *self.primitive.entry(order).or_insert(0) += 1;
        if let Some(count) = &mut self.irreducible {
            *count += u64::from(cuts::triple(adj).is_none());
        }
        if let Some(count) = &mut self.decompletions {
            *count += if order == 1 {
                adj.len() as u64
            } else {
                label::search(
                    adj.len(),
                    &std::array::from_fn(|v| *adj.get(v).unwrap_or(&0)),
                )
                .orbits(adj.len())
                .count() as u64
            };
        }
    }

    /// Number of completed primitive graphs.
    pub fn graphs(&self) -> u64 {
        self.primitive.values().sum()
    }

    /// Number of completed primitive graphs on labelled vertices, the sum of
    /// $n!/|\mathrm{Aut}|$. For the double triangle this is one.
    pub fn labelled(&self) -> u128 {
        let factorial = (2..=self.vertices as u128).product::<u128>();
        let terms = self.primitive.iter();
        terms
            .map(|(&k, &c)| factorial / u128::from(k) * u128::from(c))
            .sum()
    }

    /// Add the graphs of another share. Optional fields survive only if both
    /// tallies have them.
    pub fn merge(&mut self, other: &Self) {
        self.connected += other.connected;
        self.biconnected += other.biconnected;
        self.four_edge_connected += other.four_edge_connected;
        for (&order, &count) in &other.primitive {
            *self.primitive.entry(order).or_insert(0) += count;
        }
        let sum = |a: Option<u64>, b: Option<u64>| Some(a? + b?);
        self.irreducible = sum(self.irreducible, other.irreducible);
        self.decompletions = sum(self.decompletions, other.decompletions);
    }
}
