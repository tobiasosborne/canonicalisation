//! Exact braiding and measurement of many toric code duality defects.
//!
//! Take `2m` duality defects of one species. Their fusion space has dimension
//! `2^(m-1)` for each total charge. This module stores one signed partner for
//! each defect instead of a vector of amplitudes. That is enough for every
//! state reached from paired defects by exchanges and by measurements of the
//! joint channel of two defects.
//!
//! [`Exchange`] reads the local data from an actual table of F and R symbols.
//! [`DefectState`] evolves states, [`Braid`] composes the exchanges themselves
//! and [`Trace`] records a calculation for an independent checker.
//!
//! ```
//! use canonicalisation::crossed::models::Signs;
//! use canonicalisation::defect::{Channel, Crossing, DefectState, Dyadic, Exchange, Species};
//!
//! let exchange = Exchange::new(Signs::default(), Species::Plus);
//! let mut state = DefectState::vacuum(exchange, 4)?;
//! // Two exchanges of the middle defects move a fermion between the pairs.
//! state.cross(Crossing::positive(1))?;
//! assert_eq!(state.channel(0, 1)?, None);
//! state.cross(Crossing::positive(1))?;
//! assert_eq!(state.channel(0, 1)?, Some(Channel::Fermion));
//! assert_eq!(state.channel(2, 3)?, Some(Channel::Fermion));
//! // The channel of defects 1 and 2 is now undecided.
//! assert_eq!(state.project(1, 2, Channel::Vacuum)?, Dyadic::HALF);
//! # Ok::<(), canonicalisation::defect::DefectError>(())
//! ```
//!
//! # Conventions
//!
//! Defects are numbered from 0 in a line. Channel 0 is the vacuum and channel 1
//! is the fermion `psi`. The basis state with channels `b_j` fuses defects
//! `2j` and `2j + 1` to `b_j`. Write `P_ij = -i g_i g_j` for `i < j`, with
//! Majorana operators `g_2j = Z..Z X_j` and `g_2j+1 = Z..Z Y_j`. Then
//! `P_ij = 1` in the vacuum channel and `P_ij = -1` in the fermion channel.
//! For neighbours this is the direct fusion channel. For other pairs it is the
//! channel found after defect `j` moves next to `i` by exchanges `B^x`, where
//! `x` is the [chirality](Exchange::chirality).
//!
//! States are rays. Nothing here depends on the phase of a state vector.

mod braid;
mod exchange;
mod state;
mod trace;

use std::fmt;
use std::ops::{BitXor, Mul};

pub use braid::{Braid, Crossing};
pub use exchange::{Exchange, Species};
pub use state::{DefectState, Measurement, Overlap};
pub use trace::{Operation, Recorder, Trace, TraceError};

/// The largest number of defects in one state.
///
/// A partner and its sign share 32 bits.
pub const MAX_DEFECTS: usize = 1 << 31;

/// The fusion channel of two defects of the same species, or of an even set.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Channel {
    /// The vacuum, written 0.
    #[default]
    Vacuum,
    /// The fermion `psi`, written 1.
    Fermion,
}

impl Channel {
    /// Returns the channel of a bit.
    pub const fn new(fermion: bool) -> Self {
        if fermion { Self::Fermion } else { Self::Vacuum }
    }

    /// Whether this is the fermion channel.
    pub const fn is_fermion(self) -> bool {
        matches!(self, Self::Fermion)
    }
}

/// Fuses two channels. Two fermions fuse to the vacuum.
impl BitXor for Channel {
    type Output = Self;

    fn bitxor(self, other: Self) -> Self {
        Self::new(self != other)
    }
}

impl std::iter::Sum for Channel {
    /// Returns the total charge.
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::Vacuum, BitXor::bitxor)
    }
}

impl fmt::Display for Channel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(if self.is_fermion() { "1" } else { "0" })
    }
}

/// An exact probability, either zero or a power of one half.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Dyadic(Option<u64>);

impl Dyadic {
    /// An impossible event.
    pub const ZERO: Self = Self(None);
    /// A certain event.
    pub const ONE: Self = Self(Some(0));
    /// A fair coin.
    pub const HALF: Self = Self(Some(1));

    /// Constructs `2^-halvings`.
    pub const fn new(halvings: u64) -> Self {
        Self(Some(halvings))
    }

    /// Returns `k` when the probability is `2^-k`, and `None` when it is zero.
    pub const fn halvings(self) -> Option<u64> {
        self.0
    }

    /// Whether the probability is zero.
    pub const fn is_zero(self) -> bool {
        self.0.is_none()
    }
}

/// Multiplies probabilities.
///
/// # Panics
///
/// Panics if the exponent exceeds `u64`.
impl Mul for Dyadic {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        match (self.0, other.0) {
            (Some(a), Some(b)) => Self::new(a.checked_add(b).expect("probability underflow")),
            _ => Self::ZERO,
        }
    }
}

impl PartialOrd for Dyadic {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Dyadic {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // More halvings mean a smaller probability. Zero is the least.
        self.0
            .map(std::cmp::Reverse)
            .cmp(&other.0.map(std::cmp::Reverse))
    }
}

impl fmt::Display for Dyadic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            None => f.write_str("0"),
            Some(0) => f.write_str("1"),
            Some(k) => write!(f, "2^-{k}"),
        }
    }
}

/// A malformed request, unsupported data or an impossible outcome.
///
/// No method changes a state when it returns an error.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DefectError {
    /// The number of defects is odd or exceeds [`MAX_DEFECTS`].
    Count { count: usize },
    /// A defect lies outside `0..count`.
    Range { defect: usize, count: usize },
    /// A crossing at `at` needs defects `at` and `at + 1`.
    Crossing { at: usize, count: usize },
    /// A defect was named twice, or a list was not increasing at this defect.
    Repeated { defect: usize },
    /// No pair contains this defect.
    Unpaired { defect: usize },
    /// A charge of the form `1` or `psi` needs an even number of defects.
    OddSet { size: usize },
    /// The operands have different numbers of defects.
    Size { left: usize, right: usize },
    /// The operands use different local exchange data.
    Exchange,
    /// The requested outcome has probability zero.
    Impossible { first: usize, second: usize },
    /// This defect has its partner on the other side of the cut.
    Split { defect: usize },
    /// The fusion rules do not contain an Ising defect with these labels.
    Fusion { defect: usize, fermion: usize },
    /// The F entry `[a, b, c, d, e, f]` differs from the required value.
    FEntry { labels: [usize; 6] },
    /// The two R entries of the defect do not differ by `i` or `-i`.
    RRatio,
}

impl fmt::Display for DefectError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Count { count } => {
                write!(
                    f,
                    "{count} defects given, expected an even number up to 2^31"
                )
            }
            Self::Range { defect, count } => write!(f, "defect {defect} is outside 0..{count}"),
            Self::Crossing { at, count } => {
                write!(f, "no crossing at {at} among {count} defects")
            }
            Self::Repeated { defect } => {
                write!(f, "defect {defect} is repeated or out of order")
            }
            Self::Unpaired { defect } => write!(f, "defect {defect} has no partner"),
            Self::OddSet { size } => write!(f, "a set of {size} defects has no definite grade"),
            Self::Size { left, right } => {
                write!(f, "operands have {left} and {right} defects")
            }
            Self::Exchange => f.write_str("operands have different exchange data"),
            Self::Impossible { first, second } => write!(
                f,
                "the requested channel of defects {first} and {second} has probability zero"
            ),
            Self::Split { defect } => {
                write!(f, "defect {defect} has its partner across the cut")
            }
            Self::Fusion { defect, fermion } => write!(
                f,
                "charges {defect} and {fermion} do not have Ising fusion rules"
            ),
            Self::FEntry { labels } => {
                write!(f, "the F entry at {labels:?} is not in the Ising gauge")
            }
            Self::RRatio => f.write_str("the R entries of the defect do not differ by i or -i"),
        }
    }
}

impl std::error::Error for DefectError {}

/// A defect with a sign, packed as `2 * defect + negative`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Signed(u32);

impl Signed {
    /// The caller has checked that `defect < MAX_DEFECTS`.
    const fn new(defect: usize, negative: bool) -> Self {
        Self((defect as u32) << 1 | negative as u32)
    }

    const fn defect(self) -> usize {
        (self.0 >> 1) as usize
    }

    const fn negative(self) -> bool {
        self.0 & 1 == 1
    }

    /// Multiplies the sign by -1 if `negative`.
    const fn flip(self, negative: bool) -> Self {
        Self(self.0 ^ negative as u32)
    }
}

fn check_count(count: usize) -> Result<(), DefectError> {
    if count % 2 == 1 || count > MAX_DEFECTS {
        return Err(DefectError::Count { count });
    }
    Ok(())
}
