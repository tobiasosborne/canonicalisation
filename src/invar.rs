//! Scalars of the Riemann tensor and its covariant derivatives.
//!
//! A scalar is a complete contraction of curvatures `R(a,b,c,d;e,f)`. The
//! derivatives follow the semicolon from the innermost to the outermost. The
//! *case* `{0,1,3}` lists the numbers of derivatives of the factors, and a star
//! as in `{0,1}*` adds one totally antisymmetric form `E(a,b,c,d)`.
//!
//! The scalars of a case obey five kinds of relations, one for each [`Stage`]:
//!
//! 1. the signed symmetries of the slots and exchanges of equal factors,
//! 2. the cyclic identity `R(a,b,c,d) + R(a,c,d,b) + R(a,d,b,c) = 0`,
//! 3. the Bianchi identity `R(a,b,c,d;e) + R(a,b,d,e;c) + R(a,b,e,c;d) = 0`
//!    for the innermost derivative,
//! 4. commutators of two adjacent derivatives,
//! 5. antisymmetrisation over `d + 1` indices in dimension `d`.
//!
//! The first stage has a canonical form for each scalar, found by
//! [`Canoniser`]. The others are sparse linear equations. A [`Hierarchy`]
//! collects them, with the [`Source`] of each, and a [`Reduction`] solves them
//! by [`linear`](crate::linear) with exact arithmetic and certificates.
//!
//! ```
//! use canonicalisation::invar::{Evidence, Options, Reduction, Stage};
//!
//! let reduction = Reduction::new(&["1,1".parse()?], Options::default())?;
//! // The divergence of the Ricci tensor is half the slope of its trace.
//! let left = "Ric(a,b;b) S(;a)".parse()?;
//! let right = "1/2 S(;a) S(;a)".parse()?;
//! let answer = reduction.compare(&left, &right, Stage::Bianchi)?;
//! assert!(matches!(answer, Evidence::Equal(_)));
//! // The relations of the earlier stages do not imply this.
//! let answer = reduction.compare(&left, &right, Stage::Cyclic)?;
//! assert!(matches!(answer, Evidence::Different(_)));
//! # Ok::<(), canonicalisation::invar::Error>(())
//! ```
//!
//! # Commutators
//!
//! The commutator of two derivatives has terms with one more curvature. So a
//! case such as `{0,1,3}` leads to others, here `{0,0,1,1}`, and an exact
//! system contains all of them ([`Case::closure`]). With
//! [`Options::remainder`] switched off those terms are dropped. The equations
//! then hold only up to products of more curvatures. They give the same number
//! of independent scalars, but they do not prove an identity.
//!
//! # Independent evidence
//!
//! Three other parts share no relations with this calculation. [`scalars`] and
//! [`connected_scalars`] count independent scalars by characters of symmetric
//! groups. [`Census`] weighs the orbits of slot symmetries against the number
//! of all contractions. [`Geometry`] evaluates scalars on explicit metrics,
//! which every true identity has to respect.

mod case;
mod contraction;
mod counts;
mod enumerate;
mod expression;
mod geometry;
mod marked;
mod modular;
mod reduction;
mod relation;
mod system;
mod word;

use std::fmt;

pub use case::{Case, MAX_SLOTS};
pub use contraction::{Canonical, Canoniser, Connected, Contraction, Monomial, Transport};
pub use counts::{connected_scalars, scalars};
pub use enumerate::Census;
pub use expression::Expression;
pub use geometry::{Geometry, MAX_COMPONENTS};
pub use reduction::{Evidence, Reduction};
pub use relation::{Identity, Relation, Source};
pub use system::{Hierarchy, Options, Row, Stage};

/// Modulus of the component and scalar values returned by [`Geometry`].
pub const METRIC_MODULUS: u64 = modular::PRIME;

/// Invalid input or a calculation beyond a fixed limit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// A case needs at least one curvature.
    NoCurvature,
    /// An odd number of slots has no complete contraction.
    OddSlots(usize),
    /// More than [`MAX_SLOTS`] slots.
    TooManySlots,
    /// A curvature factor lists fewer than four indices.
    ShortFactor(usize),
    /// This name does not occur exactly twice.
    Unpaired(u8),
    /// The identity cannot be applied to this word.
    Source(String),
    /// Dimension identities mix products with connected scalars.
    ProductsRequired,
    /// A geometry needs a positive dimension and at most [`MAX_COMPONENTS`]
    /// components for each tensor.
    Components,
    /// The relations of this stage were not collected.
    Stage(Stage),
    /// This scalar does not belong to any of the cases.
    Unknown(String),
    /// The dimension identities have another rank than characters predict.
    ///
    /// The rank is computed modulo a prime, which could divide a determinant.
    Modular,
    /// Unreadable notation.
    Syntax(String),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoCurvature => f.write_str("expected at least one curvature"),
            Self::OddSlots(n) => write!(f, "{n} slots cannot be contracted in pairs"),
            Self::TooManySlots => write!(f, "more than {MAX_SLOTS} slots"),
            Self::ShortFactor(n) => {
                write!(f, "a curvature with {n} indices, expected four or more")
            }
            Self::Unpaired(name) => write!(f, "name {name} does not occur exactly twice"),
            Self::ProductsRequired => f.write_str("dimension identities need products of scalars"),
            Self::Components => f.write_str("the tensors have no or too many components"),
            Self::Stage(stage) => write!(f, "no relations for the stage {stage}"),
            Self::Unknown(scalar) => write!(f, "{scalar} belongs to none of the cases"),
            Self::Modular => {
                f.write_str("unexpected rank of the dimension identities modulo the working prime")
            }
            Self::Source(text) | Self::Syntax(text) => f.write_str(text),
        }
    }
}

impl std::error::Error for Error {}
