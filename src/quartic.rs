//! Vacuum quartic multigraphs with all flag symmetries.
//!
//! Vertices have four consecutive flags. A mate word is a fixed-point-free
//! involution on those flags. Topologies forget the order at each vertex and
//! the vertex labels. The empty graph is a single topology with order one.
//!
//! [`Topology::curvature_basis`] constructs a rational basis in frequency
//! coordinates. [`CurvatureBasis::monomial_basis`] selects actual contractions
//! when an ordinary basis is preferred. See [`crate::quartic_counts`] for
//! counting without explicitly constructing the spaces.
//!
//! ```
//! use canonicalisation::quartic::reduce;
//!
//! let square = reduce(&[4, 5, 6, 7, 0, 1, 2, 3])?;
//! assert_eq!(square.topology.flag_order(), 48);
//! let ordinary = square.basis.monomial_basis()?;
//! assert_eq!(ordinary.masks(), &[0]);
//! let crossed = ordinary.coordinates(&[0, 1]).unwrap();
//! assert_eq!((crossed[0].numerator, crossed[0].denominator), (-1, 2));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

mod character;
mod curvature;
mod graph;
mod index;
mod monomial;
mod sparse;

pub use curvature::{BasisElement, CurvatureBasis, Expansion, Reduction, reduce};

pub use graph::{Topology, canonicalise, visit};
pub use index::{Atlas, AtlasReader, Key, Position, sample_rank};
pub use monomial::{Fraction, MAX_MONOMIAL_DEGREE, MonomialBasis, MonomialError, OrdinaryBasis};
pub use sparse::{Separation, Sparse};

use std::fmt;

/// The explicit atlas uses fixed-width rows and masks. Counts have a
/// separate interface and do not require enumerating topologies.
pub const MAX_DEGREE: usize = 12;

/// Validation or arithmetic failure in the explicit atlas.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// The requested number of vertices exceeds [`MAX_DEGREE`].
    Degree(usize),
    /// The number of flags must be divisible by four.
    Length(usize),
    /// This flag has an out-of-range, self or nonreciprocal mate.
    Mate(usize),
    /// The upper triangle (including its diagonal) has the wrong length.
    TriangleLength { expected: usize, actual: usize },
    /// Incident edge count plus a second contribution for loops is not four.
    Valence { vertex: usize, actual: usize },
    /// The triangle is valid but its labelling differs from the atlas.
    NoncanonicalTriangle,
    /// The packed endpoints do not describe a sorted quartic graph.
    InvalidKey,
    /// A rational weight must have positive denominator.
    Denominator,
    /// A sparse arithmetic intermediate did not fit in signed 128 bits.
    Overflow,
    /// The requested local basis index exceeds the block size.
    BasisPosition,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Degree(n) => write!(f, "explicit degree {n} exceeds {MAX_DEGREE}"),
            Self::Length(n) => write!(f, "{n} flags do not form quartets"),
            Self::Mate(i) => write!(f, "invalid mate at flag {i}"),
            Self::TriangleLength { expected, actual } => {
                write!(f, "expected {expected} triangle entries, got {actual}")
            }
            Self::Valence { vertex, actual } => {
                write!(f, "vertex {vertex} has valence {actual}, expected four")
            }
            Self::Denominator => write!(f, "expected a positive coefficient denominator"),
            Self::Overflow => write!(f, "sparse rational arithmetic overflow"),
            Self::BasisPosition => write!(f, "basis position out of range"),
            Self::InvalidKey => write!(f, "invalid packed quartic key"),
            Self::NoncanonicalTriangle => {
                write!(f, "triangle is outside the canonical atlas order")
            }
        }
    }
}

impl std::error::Error for Error {}
