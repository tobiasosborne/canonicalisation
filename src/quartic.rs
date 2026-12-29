//! Vacuum quartic multigraphs with all flag symmetries.
//!
//! Vertices have four consecutive flags. A mate word is a fixed-point-free
//! involution on those flags. Topologies forget the order at each vertex and
//! the vertex labels. The empty graph is a single topology with order one.

mod curvature;
mod graph;

pub use curvature::{BasisElement, CurvatureBasis, Expansion, Reduction, reduce};

pub use graph::{Topology, canonicalise, visit};

use std::fmt;

/// The explicit atlas uses fixed-width rows and masks. Counts have a
/// separate interface and do not require enumerating topologies.
pub const MAX_DEGREE: usize = 12;

/// Failure before enumeration or reduction begins.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// The requested number of vertices exceeds [`MAX_DEGREE`].
    Degree(usize),
    /// The number of flags must be divisible by four.
    Length(usize),
    /// This flag has an out-of-range, self or nonreciprocal mate.
    Mate(usize),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Degree(n) => write!(f, "explicit degree {n} exceeds {MAX_DEGREE}"),
            Self::Length(n) => write!(f, "{n} flags do not form quartets"),
            Self::Mate(i) => write!(f, "invalid mate at flag {i}"),
        }
    }
}

impl std::error::Error for Error {}
