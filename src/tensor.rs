//! Exact canonical forms of signed tensor monomials.
//!
//! A monomial is a product of tensors with an index in every slot. Some
//! names are fixed, the others occur twice and are summed over. The same
//! product can be written in many ways. Slots can be exchanged within the
//! symmetry of each tensor, factors commute or anticommute, dummy indices
//! can be renamed, and a metric can exchange the ends of a contraction. Each
//! step may change the sign. [`Space::canonicalise`] finds the least
//! notation, its sign, a route to it and all symmetries that remain. The
//! sign is zero exactly if these rules alone make the monomial vanish.
//!
//! [`Algebra`] accepts and prints ordinary notation. [`Space`] takes the
//! numeric form also used by `tensor-v1` files. [`Space::certify`] returns
//! evidence that a reader can check against that file.
//!
//! ```
//! use canonicalisation::Sign;
//! use canonicalisation::tensor::{Algebra, Grade, Metric, symmetry};
//!
//! let mut algebra = Algebra::new();
//! algebra.index_type("V", Metric::Symmetric)?;
//! algebra.tensor("F", &["V", "V"], symmetry::antisymmetric(2), Grade::Even)?;
//! algebra.tensor("p", &["V"], Vec::new(), Grade::Even)?;
//!
//! let term = algebra.canonicalise("p(b) F(b, a) F(a, c) p(c)", 1_000)?;
//! assert_eq!(term.to_string(), "-F(d0, d1) F(d0, d2) p(d1) p(d2)");
//!
//! let term = algebra.canonicalise("F(a, b) p(a) p(b)", 1_000)?;
//! assert_eq!(term.sign(), Sign::Zero);
//! # Ok::<(), canonicalisation::tensor::TensorError>(())
//! ```

mod algebra;
mod compile;
mod group;
mod protocol;
mod search;
mod solve;
mod sparse;
pub mod symmetry;

use std::fmt;

use crate::blocks::SlotMove;
use crate::coset::CosetError;
use crate::{PermutationDomain, validate_permutation};

use group::SlotGroup;

pub use algebra::{Algebra, Term};
pub use compile::{Compiled, Layout};
pub use protocol::{Document, parse_document, write_answer, write_document};
pub use solve::{Canonical, Certified, Method, Symmetry, Transport};
pub use sparse::{SparseCanonical, SparseError};

/// The largest number of permutation entries in a compiled action.
///
/// The action lists dense generators, so it grows with the square of the
/// number of slots. Larger monomials are refused before allocating them.
pub const MAX_ACTION_ENTRIES: usize = 1 << 26;

/// The largest number of slot permutations of one tensor that are listed.
const MAX_LISTED: usize = 128;

/// How the two ends of a contraction in one index type may be exchanged.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Metric {
    /// A symmetric metric. Either end can be written first.
    Symmetric,
    /// An antisymmetric metric, as for spinors. Exchanging the upper and the
    /// lower end changes the sign.
    Antisymmetric,
    /// No metric. An upper end stays an upper end.
    None,
}

impl Metric {
    /// Returns whether the ends can be exchanged, and then whether this
    /// changes the sign.
    fn exchange(self) -> Option<bool> {
        match self {
            Self::Symmetric => Some(false),
            Self::Antisymmetric => Some(true),
            Self::None => None,
        }
    }
}

/// Two factors anticommute if both are odd. All others commute.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Grade {
    /// Commutes with every factor.
    Even,
    /// Changes sign when it passes another odd factor.
    Odd,
}

/// The declaration shared by all occurrences of one tensor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TensorKind {
    /// The index type of each slot.
    pub slots: Vec<usize>,
    /// Generators of the slot symmetry, with position pullbacks. A new slot
    /// `i` has the index of the old slot `positions[i]`.
    pub moves: Vec<SlotMove>,
    /// The sign rule for exchanging this factor with others.
    pub grade: Grade,
    /// Whether this factor keeps its place among all ordered factors, as an
    /// operator or a gamma matrix does. It still passes the other factors.
    pub ordered: bool,
}

impl TensorKind {
    /// A tensor that can be moved freely within a product.
    pub fn new(slots: Vec<usize>, moves: Vec<SlotMove>, grade: Grade) -> Self {
        Self {
            slots,
            moves,
            grade,
            ordered: false,
        }
    }

    /// The same tensor as an operator whose order in the product matters.
    #[must_use]
    pub fn ordered(mut self) -> Self {
        self.ordered = true;
        self
    }

    fn is_odd(&self) -> bool {
        self.grade == Grade::Odd
    }
}

/// An index name that no rule renames.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Name {
    /// The index type.
    pub index_type: usize,
    /// Whether this is a definite component such as a time index. It may then
    /// occur any number of times. A free index occurs exactly once.
    pub component: bool,
}

/// The index types, tensors and fixed names of a calculation.
///
/// Types, kinds and names are referred to by their place in these lists. The
/// same lists have to be used for all monomials that are to be compared.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Declarations {
    /// The metric convention of each index type.
    pub types: Vec<Metric>,
    /// The tensors.
    pub kinds: Vec<TensorKind>,
    /// Free indices and components.
    pub names: Vec<Name>,
}

/// One tensor in a product, with a label in every slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Factor {
    /// Place of the tensor in [`Declarations::kinds`].
    pub kind: usize,
    /// The label in each slot. See [`Monomial`] for their meaning.
    pub labels: Vec<usize>,
}

/// A product of tensors in the order in which it is written.
///
/// Labels are numbers. The names come first, in the order of
/// [`Declarations::names`]. They are followed by two consecutive labels for
/// each contracted pair, first all pairs of type 0, then those of type 1, and
/// so on. The first label of a pair is its upper end. Every pair is used, so
/// each of its ends occurs in exactly one slot.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Monomial {
    /// The number of contracted pairs of each index type.
    pub pairs: Vec<usize>,
    /// The factors from left to right.
    pub factors: Vec<Factor>,
}

/// Invalid declarations or monomials, and searches that did not finish.
#[derive(Debug)]
pub enum TensorError {
    /// A slot, name or pair count refers to a type that is not declared.
    UnknownType(usize),
    /// A slot move of this kind is not a permutation of its slots.
    InvalidMove {
        /// The tensor kind.
        kind: usize,
        /// The place of the move in its list.
        index: usize,
    },
    /// A slot move of this kind exchanges slots of different types.
    MixedTypes {
        /// The tensor kind.
        kind: usize,
        /// The place of the move in its list.
        index: usize,
    },
    /// The monomial does not give one pair count for each index type.
    PairCounts {
        /// The number of index types.
        expected: usize,
        /// The number of counts.
        actual: usize,
    },
    /// A factor refers to a tensor that is not declared.
    UnknownKind {
        /// The factor, counted from zero.
        factor: usize,
        /// The unknown tensor.
        kind: usize,
    },
    /// A factor has the wrong number of indices.
    Rank {
        /// The factor, counted from zero.
        factor: usize,
        /// The number of slots.
        expected: usize,
        /// The number of indices.
        actual: usize,
    },
    /// A label is out of range or has another type than its slot.
    Label {
        /// The factor, counted from zero.
        factor: usize,
        /// The slot in that factor.
        slot: usize,
    },
    /// A free index or an end of a pair does not occur exactly once.
    Occurrences {
        /// The label.
        label: usize,
        /// How often it occurs.
        count: usize,
    },
    /// A product or name given to [`Algebra`] could not be understood.
    Notation(String),
    /// The compiled action has more than [`MAX_ACTION_ENTRIES`] entries.
    TooLarge,
    /// The search failed or exceeded its budget.
    Search(CosetError),
}

impl fmt::Display for TensorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownType(index) => write!(f, "index type {index} is not declared"),
            Self::InvalidMove { kind, index } => {
                write!(
                    f,
                    "move {index} of tensor {kind} does not permute its slots"
                )
            }
            Self::MixedTypes { kind, index } => {
                write!(f, "move {index} of tensor {kind} mixes index types")
            }
            Self::PairCounts { expected, actual } => {
                write!(f, "{actual} pair counts given for {expected} index types")
            }
            Self::UnknownKind { factor, kind } => {
                write!(f, "factor {factor} is the undeclared tensor {kind}")
            }
            Self::Rank {
                factor,
                expected,
                actual,
            } => write!(
                f,
                "factor {factor} has {actual} indices for {expected} slots"
            ),
            Self::Label { factor, slot } => {
                write!(f, "slot {slot} of factor {factor} has an unsuitable label")
            }
            Self::Occurrences { label, count } => {
                write!(f, "label {label} occurs {count} times instead of once")
            }
            Self::Notation(message) => f.write_str(message),
            Self::TooLarge => write!(
                f,
                "the compiled action has more than {MAX_ACTION_ENTRIES} entries"
            ),
            Self::Search(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for TensorError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Search(error) => Some(error),
            _ => None,
        }
    }
}

impl From<CosetError> for TensorError {
    fn from(error: CosetError) -> Self {
        Self::Search(error)
    }
}

/// Checked declarations, ready for any number of monomials.
#[derive(Clone, Debug)]
pub struct Space {
    declarations: Declarations,
    /// The slot group of each kind, unless it is too large to list.
    groups: Vec<Option<SlotGroup>>,
}

impl Space {
    /// Checks the declarations.
    ///
    /// # Errors
    ///
    /// Rejects undeclared index types, and slot moves that are not
    /// permutations or that exchange slots of different types.
    pub fn new(declarations: Declarations) -> Result<Self, TensorError> {
        let known = |index: usize| {
            if index < declarations.types.len() {
                Ok(())
            } else {
                Err(TensorError::UnknownType(index))
            }
        };
        for (kind, tensor) in declarations.kinds.iter().enumerate() {
            for &index in &tensor.slots {
                known(index)?;
            }
            for (index, slot_move) in tensor.moves.iter().enumerate() {
                let valid = validate_permutation(
                    &slot_move.positions,
                    tensor.slots.len(),
                    index,
                    PermutationDomain::Positions,
                );
                if valid.is_err() {
                    return Err(TensorError::InvalidMove { kind, index });
                }
                let sources = slot_move.positions.iter().map(|&slot| tensor.slots[slot]);
                if !sources.eq(tensor.slots.iter().copied()) {
                    return Err(TensorError::MixedTypes { kind, index });
                }
            }
        }
        for name in &declarations.names {
            known(name.index_type)?;
        }
        Ok(Self {
            groups: declarations.kinds.iter().map(SlotGroup::new).collect(),
            declarations,
        })
    }

    /// Returns the declarations.
    pub fn declarations(&self) -> &Declarations {
        &self.declarations
    }
}
