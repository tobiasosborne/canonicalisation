//! Exact coherence of crossed braided categories and toric code duality defects.
//!
//! A symmetry-enriched topological phase in two space dimensions is described
//! by anyons, symmetry defects and an action of the symmetry group. In skeletal
//! form this is a finite table of F, R, U and eta symbols. [`CrossedData::verify`]
//! decides all of their coherence equations over Z[1/2, zeta], where zeta is a
//! primitive sixteenth root of unity.
//!
//! [`models::toric_duality`] gives both theories in which an order-two
//! symmetry exchanges the electric and magnetic anyons of the toric code.
//!
//! ```
//! use canonicalisation::crossed::models::{Signs, toric_duality};
//!
//! let theory = toric_duality(Signs { schur: true, ..Signs::default() });
//! assert!(theory.verify().holds());
//! ```

mod data;
mod fusion;
mod gauging;
mod laws;
pub mod models;
mod modular;
mod number;

use std::fmt;

pub use data::CrossedData;
pub use fusion::{CrossedFusion, Group};
pub use gauging::{GaugedCharge, ModularData, gauge};
pub use laws::{Failure, Law, Report, Tally};
pub use modular::CrossedModular;
pub use number::{Number, Phase};

/// A structural rule for the group, grading, action or fusion table.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Shape {
    /// Tables have inconsistent sizes or are empty.
    TableSize,
    /// A label lies outside its table.
    LabelRange,
    /// Element 0 is not the group identity.
    GroupIdentity,
    /// The group product is not associative.
    GroupAssociativity,
    /// A group element has no inverse.
    GroupInverse,
    /// A channel occurs twice.
    Multiplicity,
    /// Charge 0 is not a strict unit of grade 0.
    FusionUnit,
    /// The permutations do not form a group action.
    Action,
    /// The action does not conjugate grades.
    ActionGrading,
    /// The action does not preserve fusion.
    ActionFusion,
    /// A charge lacks a unique two-sided dual.
    Duality,
    /// The grade of a channel is not the product of its input grades.
    Grading,
    /// Fusion does not support a crossed braiding.
    CrossedCommutativity,
    /// Total multiplicities depend on the order of fusion.
    FusionAssociativity,
}

/// A malformed table or an unsupported operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CrossedError {
    /// A structural rule fails at these labels.
    Structure { rule: Shape, labels: Vec<usize> },
    /// These labels are out of range or forbidden by fusion.
    Inadmissible { labels: Vec<usize> },
    /// An F entry exceeds the size bound for exact checking.
    EntryTooLarge { labels: [usize; 6] },
    /// A gauge transformation changes a strict unit at this charge.
    UnitGauge { charge: usize },
    /// The new names are not a permutation fixing the vacuum.
    Relabelling,
    /// A layer lacks exactly one charge per element of the same group.
    Layer,
    /// The torus sectors of a nonabelian group are not implemented.
    NonabelianGroup,
    /// A quantum dimension is missing, too large or inconsistent with F.
    Dimension { charge: Option<usize> },
    /// The squared total dimension of grade zero is not a power of two.
    TotalDimension,
    /// Gauging requires a group of order two and characters with values among
    /// the sixteenth roots of unity.
    GaugingUnsupported,
    /// An averaged trace is not a nonnegative integer.
    GaugingTrace,
}

impl CrossedError {
    fn structure(rule: Shape, labels: &[usize]) -> Self {
        Self::Structure {
            rule,
            labels: labels.to_vec(),
        }
    }
}

impl fmt::Display for CrossedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Structure { rule, labels } => write!(f, "{rule:?} fails at labels {labels:?}"),
            Self::Inadmissible { labels } => write!(f, "labels {labels:?} are not admissible"),
            Self::EntryTooLarge { labels } => {
                write!(
                    f,
                    "the F entry at {labels:?} exceeds 16-bit numerators or shift"
                )
            }
            Self::UnitGauge { charge } => {
                write!(
                    f,
                    "the gauge transformation changes a unit at charge {charge}"
                )
            }
            Self::Relabelling => f.write_str("charge names must be a permutation fixing 0"),
            Self::Layer => f.write_str("the layer needs one charge per element of the same group"),
            Self::NonabelianGroup => f.write_str("torus sectors require an abelian group"),
            Self::Dimension { charge: None } => f.write_str("expected one dimension per charge"),
            Self::Dimension { charge: Some(a) } => {
                write!(f, "the dimension of charge {a} is inconsistent with F")
            }
            Self::TotalDimension => {
                f.write_str("the squared total dimension of grade zero must be a power of two")
            }
            Self::GaugingUnsupported => {
                f.write_str("gauging requires a group of order two with sixteenth root characters")
            }
            Self::GaugingTrace => {
                f.write_str("a vertex space has no integral dimension of invariants")
            }
        }
    }
}

impl std::error::Error for CrossedError {}
