//! Exact fusion systems, their gauge freedom and the toric-code twist defect.
//!
//! A [`FusionRing`] lists the simple objects and multiplicity-free fusion
//! rules. A [`FusionSystem`] adds the F-symbols. [`FusionSystem::verify`]
//! evaluates every scalar pentagon in an exact field.
//!
//! # Conventions
//!
//! Label `0` is the unit. The symbol `F^{abc}_d[e, f]` maps the tree
//! `((a b)→e c)→d` to `(a (b c)→f)→d`. A gauge change rescales the basis
//! vector of each vertex `a b → c` by a nonzero scalar `Γ^{ab}_c`, so
//!
//! ```text
//! F'^{abc}_d[e, f] = Γ^{ab}_e Γ^{ec}_d F^{abc}_d[e, f] / (Γ^{bc}_f Γ^{af}_d)
//! ```
//!
//! These are equations (10) and (51) of Barkeshli, Bonderson, Cheng and
//! Wang, [arXiv:1410.4540](https://arxiv.org/abs/1410.4540).
//!
//! # Scope
//!
//! This module covers fusion and associativity only. Braiding of defects, the
//! symmetry action on fusion spaces and fractionalisation phases are extra
//! data with extra equations. See the written proofs in `docs/proofs/fusion.md`.
//!
//! # Example
//!
//! ```
//! use canonicalisation::fusion::models::{Indicator, ising};
//!
//! let bare = ising(Indicator::Positive);
//! assert!(bare.verify()?.is_consistent());
//!
//! // Stacking the nontrivial Z₂ SPT flips the indicator of the defect.
//! let odd = bare.ring().grading(&[false, false, true])?;
//! let stacked = bare.stack_spt(&odd)?;
//! assert_eq!(stacked, ising(Indicator::Negative));
//! assert!(!bare.equivalence(&stacked)?.is_equivalent());
//! # Ok::<(), canonicalisation::fusion::FusionError>(())
//! ```

pub mod count;
pub mod fibre;
pub mod gauge;
pub mod models;
pub mod ring;
pub mod scalar;
pub mod system;

use std::fmt;

pub use gauge::{Equivalence, Gauge};
pub use ring::FusionRing;
pub use scalar::{Complex, Rational, Scalar, ScalarError, Surd};
pub use system::{FusionSystem, Indicator};

/// Malformed fusion data, or an exact calculation that could not finish.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FusionError {
    /// A label is outside the simple objects of the ring.
    LabelOutOfBounds {
        /// The invalid label.
        label: usize,
        /// The number of simple objects.
        rank: usize,
    },
    /// A ring needs at least its unit.
    EmptyRing,
    /// A product is empty.
    EmptyProduct {
        /// The factors.
        factors: [usize; 2],
    },
    /// A channel occurs twice. Fusion multiplicities above one are unsupported.
    Multiplicity {
        /// The factors followed by the repeated channel.
        vertex: [usize; 3],
    },
    /// Fusion with label `0` changes a label.
    UnitLaw {
        /// The label that is not preserved.
        label: usize,
    },
    /// Three labels fuse to different totals in the two orders.
    NonAssociative {
        /// The three factors.
        factors: [usize; 3],
    },
    /// A label lacks a unique two-sided dual.
    NoDual {
        /// The label without a dual.
        label: usize,
    },
    /// A list has the wrong number of entries.
    WrongLength {
        /// The required number of entries.
        expected: usize,
        /// The supplied number of entries.
        actual: usize,
    },
    /// The proposed parity fails to add under fusion.
    NotAGrading {
        /// An admissible vertex violating additivity.
        vertex: [usize; 3],
    },
    /// The proposed relabelling fails to preserve the fusion rules.
    NotAnAutomorphism,
    /// The chosen labels are not closed under fusion or omit the unit.
    NotASubring,
    /// The bilinear form is not a symmetric invertible bit matrix.
    InvalidForm,
    /// A vertex or F-symbol index violates the fusion rules.
    Inadmissible,
    /// Gauge factors must be nonzero.
    ZeroGauge {
        /// The vertex with factor zero.
        vertex: [usize; 3],
    },
    /// The operands belong to different fusion rings.
    RingMismatch,
    /// The gauge lattice has a torsion class the implementation cannot resolve.
    UnsupportedTorsion {
        /// The order of the unresolved root.
        degree: u64,
    },
    /// The normal form needs the square root of a value without one in the field.
    MissingSquareRoot {
        /// The value of the gauge monomial, as text.
        value: String,
    },
    /// Exact arithmetic failed.
    Scalar(ScalarError),
    /// An exact integer count exceeds its machine representation.
    CountOverflow,
}

impl fmt::Display for FusionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LabelOutOfBounds { label, rank } => {
                write!(f, "label {label} is outside 0..{rank}")
            }
            Self::EmptyRing => f.write_str("a fusion ring needs a unit"),
            Self::EmptyProduct { factors: [a, b] } => {
                write!(f, "labels {a} and {b} have an empty product")
            }
            Self::Multiplicity { vertex: [a, b, c] } => {
                write!(f, "channel {c} repeats in the product of {a} and {b}")
            }
            Self::UnitLaw { label } => {
                write!(f, "fusion with label 0 does not preserve label {label}")
            }
            Self::NonAssociative { factors: [a, b, c] } => {
                write!(f, "fusion of {a}, {b} and {c} is not associative")
            }
            Self::NoDual { label } => write!(f, "label {label} lacks a unique two-sided dual"),
            Self::WrongLength { expected, actual } => {
                write!(f, "expected {expected} entries, got {actual}")
            }
            Self::NotAGrading { vertex: [a, b, c] } => {
                write!(f, "parity does not add at the vertex {a}, {b} -> {c}")
            }
            Self::NotAnAutomorphism => f.write_str("relabelling does not preserve fusion"),
            Self::NotASubring => f.write_str("labels do not form a fusion subring"),
            Self::InvalidForm => f.write_str("form is not symmetric and invertible"),
            Self::Inadmissible => f.write_str("index violates the fusion rules"),
            Self::ZeroGauge { vertex: [a, b, c] } => {
                write!(f, "gauge factor at the vertex {a}, {b} -> {c} is zero")
            }
            Self::RingMismatch => f.write_str("operands belong to different fusion rings"),
            Self::UnsupportedTorsion { degree } => {
                write!(f, "gauge lattice has an unresolved root of degree {degree}")
            }
            Self::MissingSquareRoot { value } => {
                write!(f, "{value} has no square root in the scalar field")
            }
            Self::Scalar(error) => error.fmt(f),
            Self::CountOverflow => f.write_str("fusion-space count exceeds machine integers"),
        }
    }
}

impl std::error::Error for FusionError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Scalar(error) => Some(error),
            _ => None,
        }
    }
}

impl From<ScalarError> for FusionError {
    fn from(error: ScalarError) -> Self {
        Self::Scalar(error)
    }
}
