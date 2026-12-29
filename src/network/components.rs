//! Canonical forms of large networks from their connected components.
//!
//! A symmetry of a network permutes its connected components. This module finds
//! the components of a flat network, canonicalises each kind of component once,
//! and combines the results without building the group on all ports.
//!
//! - [`Assembly`] stores a flat network and accepts single joins and cuts.
//! - [`Catalogue`] keeps canonical components for reuse.
//! - [`Analysis`] answers questions about the whole network.
//! - [`Composer`] joins analysed parts along marked cuts, using only their legs.
//!
//! Orders are kept as products in [`SymbolicOrder`]. Moves are listed by the
//! points they move in [`SparseMove`]. The connected search refines colours on
//! ports and needs no table of size degree times orbit length.
//!
//! The canonical form is the sorted list of canonical components. It is not the
//! least mate word of the whole network, which would interleave components.

mod analysis;
mod assembly;
mod catalogue;
mod compose;
mod count;
mod kinds;
mod moves;
mod refine;
pub mod replay;
mod search;
mod slots;

use std::fmt;

pub use analysis::{Analysis, CanonicalForm, ClassUse, ComponentSign};
pub use assembly::Assembly;
pub use catalogue::{Catalogue, CatalogueStats, Class};
pub use compose::{Composer, ComposerStats, LegSymmetry, Part, PartSign};
pub use count::SymbolicOrder;
pub use moves::SparseMove;

use super::Port;
use super::open::OpenError;
use crate::coset::CosetError;

/// The name of a cut whose wires are marked.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Cut(pub u32);

/// Invalid edits and failed analyses.
#[derive(Debug)]
pub enum ComponentError {
    /// Invalid kinds, types or legs.
    Open(OpenError),
    /// The canonical search failed or exhausted its budget.
    Search(CosetError),
    /// No kind has this name.
    UnknownKind { name: String },
    /// The factor does not exist.
    InvalidFactor { factor: usize },
    /// The port does not exist.
    InvalidPort { port: Port },
    /// The port is already joined, or both ends of a wire are the same port.
    NotOpen { port: Port },
    /// The port has no wire.
    NotJoined { port: Port },
    /// A part of a composition cannot have pinned legs.
    PinnedPart,
    /// The part belongs to another composer.
    ForeignPart,
    /// The marks of nested cuts no longer fit into 64 bits.
    TooManyCuts,
    /// There are 2³¹ or more ports, legs or factors.
    TooLarge,
}

impl fmt::Display for ComponentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Open(error) => error.fmt(f),
            Self::Search(error) => error.fmt(f),
            Self::UnknownKind { name } => write!(f, "unknown kind {name:?}"),
            Self::InvalidFactor { factor } => write!(f, "invalid factor {factor}"),
            Self::InvalidPort { port } => write!(f, "invalid port at {port}"),
            Self::NotOpen { port } => write!(f, "port at {port} has no free leg"),
            Self::NotJoined { port } => write!(f, "port at {port} has no wire"),
            Self::PinnedPart => f.write_str("a part cannot have pinned legs"),
            Self::ForeignPart => f.write_str("the part belongs to another composer"),
            Self::TooManyCuts => f.write_str("too many nested cuts"),
            Self::TooLarge => f.write_str("the network has 2^31 or more ports"),
        }
    }
}

impl std::error::Error for ComponentError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Open(error) => Some(error),
            Self::Search(error) => Some(error),
            _ => None,
        }
    }
}

impl From<OpenError> for ComponentError {
    fn from(error: OpenError) -> Self {
        Self::Open(error)
    }
}

impl From<CosetError> for ComponentError {
    fn from(error: CosetError) -> Self {
        Self::Search(error)
    }
}
