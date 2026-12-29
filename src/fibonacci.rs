//! Exact Fibonacci and Yang–Lee systems, their braidings and link invariants.
//!
//! One nontrivial object `τ` obeys `τ² = 1 + τ`. Up to a change of vertex
//! bases, a consistent F-table over a field is determined by the number
//! `a = F^{τττ}_{τ;11} F^{τ1τ}_{1;ττ}`, and `a` ranges over the roots of
//! `a² + a = 1`. Over Q(√5) there are two roots.
//!
//! - `a = 1/φ` is the [Fibonacci](Species::Fibonacci) system.
//! - `a = -φ` is the [Yang–Lee](Species::YangLee) system.
//!
//! The automorphism `√5 ↦ -√5` of the field exchanges them. It is not a gauge
//! change, and [`FusionSystem::equivalence`] separates them.
//!
//! # Bases and positivity
//!
//! The table returned by [`system`] has the entries
//!
//! ```text
//! F^{τττ}_τ = [[a,  1],
//!              [a, -a]]      channels 1, τ
//! ```
//!
//! with every other symbol equal to one. It is not a unitary matrix for either
//! species. For Fibonacci this is a feature of the basis. [`metric`] supplies
//! positive lengths for the vertices in which the table is an isometry. The
//! orthonormal basis needs `√(1/φ)`, which lies outside Q(√5). [`unitary`]
//! gives that table over [`Radical`]. For Yang–Lee no basis is orthonormal, even over
//! the complex numbers, because `a` is gauge invariant and `a² > 1`.
//!
//! # Modules
//!
//! [`field`] holds the number fields, [`metric`] the positivity certificates,
//! [`braiding`] the hexagon equations, [`modular`] the torus data and [`links`]
//! the braid group and the Jones polynomial at a fifth root of unity.
//! Structured proofs are in `docs/proofs/fibonacci.md`.
//!
//! # Example
//!
//! ```
//! use canonicalisation::fibonacci::{self, Species};
//!
//! let fibonacci = fibonacci::system(Species::Fibonacci);
//! let yang_lee = fibonacci::system(Species::YangLee);
//! assert_eq!(fibonacci.verify()?.equations(), 50);
//! assert!(fibonacci.verify()?.is_consistent());
//!
//! // Galois conjugation relates the tables. No gauge change does.
//! assert_eq!(fibonacci::galois_conjugate(&fibonacci)?, yang_lee);
//! assert!(!fibonacci.equivalence(&yang_lee)?.is_equivalent());
//! # Ok::<(), fibonacci::FibonacciError>(())
//! ```

pub mod braiding;
pub mod field;
pub mod links;
pub mod metric;
pub mod modular;

use std::fmt;
use std::sync::Arc;

use crate::fusion::ring::{Move, same_ring};
use crate::fusion::{
    Equivalence, FusionError, FusionRing, FusionSystem, Gauge, Scalar, ScalarError,
};

pub use braiding::{BraidedSystem, braided};
pub use field::{Golden, Pentagonal, Radical};
pub use links::BraidWord;
pub use metric::Metric;
pub use modular::ModularData;

/// The label of the unit.
pub const ONE: usize = 0;
/// The label of the nontrivial object.
pub const TAU: usize = 1;

/// Data that violate a hypothesis, or a calculation that could not finish.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FibonacciError {
    /// Malformed fusion data or failed exact arithmetic.
    Fusion(FusionError),
    /// The F-symbols violate a pentagon or form a singular matrix.
    InconsistentFusion,
    /// The R-symbols violate a hexagon or vanish.
    InconsistentBraiding,
    /// Twists or links are incompatible with the supplied braiding.
    ModularMismatch,
    /// A braiding needs `a b` and `b a` to have the same channels.
    Noncommutative {
        /// The factors.
        factors: [usize; 2],
    },
    /// A quantum dimension is zero or fails the fusion rules.
    InvalidDimension {
        /// The object.
        label: usize,
    },
    /// Some link number with the unit is zero, so fusion cannot be recovered.
    SingularLink {
        /// The object.
        label: usize,
    },
    /// A crossing does not join two neighbouring strands of the braid.
    InvalidCrossing {
        /// The position in the word.
        position: usize,
        /// The supplied crossing.
        crossing: i32,
    },
    /// The space of fusion paths is larger than the caller permits.
    PathBudgetExceeded {
        /// The permitted number of paths.
        budget: usize,
    },
    /// The path table or dense matrix cannot be indexed on this machine.
    CapacityExceeded,
}

impl fmt::Display for FibonacciError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fusion(error) => error.fmt(f),
            Self::InconsistentFusion => f.write_str("F-symbols are not a fusion category"),
            Self::InconsistentBraiding => f.write_str("R-symbols are not a braiding"),
            Self::ModularMismatch => f.write_str("modular data do not match the braiding"),
            Self::Noncommutative { factors: [a, b] } => {
                write!(f, "labels {a} and {b} do not commute under fusion")
            }
            Self::InvalidDimension { label } => {
                write!(f, "label {label} has an invalid quantum dimension")
            }
            Self::SingularLink { label } => {
                write!(f, "label {label} has zero link number with the unit")
            }
            Self::InvalidCrossing { position, crossing } => {
                write!(
                    f,
                    "crossing {crossing} at position {position} is out of range"
                )
            }
            Self::PathBudgetExceeded { budget } => {
                write!(f, "fusion paths exceed the budget of {budget}")
            }
            Self::CapacityExceeded => {
                f.write_str("path or matrix storage exceeds machine capacity")
            }
        }
    }
}

impl std::error::Error for FibonacciError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Fusion(error) => Some(error),
            _ => None,
        }
    }
}

impl From<FusionError> for FibonacciError {
    fn from(error: FusionError) -> Self {
        Self::Fusion(error)
    }
}

impl From<ScalarError> for FibonacciError {
    fn from(error: ScalarError) -> Self {
        Self::Fusion(error.into())
    }
}

/// The two gauge classes over Q(√5).
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Species {
    /// The class with `a = 1/φ`. It has a positive metric.
    Fibonacci,
    /// The class with `a = -φ`. It has no positive metric.
    YangLee,
}

impl Species {
    /// Both classes.
    pub const ALL: [Self; 2] = [Self::Fibonacci, Self::YangLee];

    /// Returns the gauge invariant `a`.
    pub const fn parameter(self) -> Golden {
        use crate::fusion::Rational;
        match self {
            Self::Fibonacci => Golden::INVERSE_PHI,
            Self::YangLee => Golden::new(Rational::ZERO, Rational::integer(-1)),
        }
    }

    /// Returns the image under `√5 ↦ -√5`.
    pub const fn conjugate(self) -> Self {
        match self {
            Self::Fibonacci => Self::YangLee,
            Self::YangLee => Self::Fibonacci,
        }
    }

    /// Returns the quantum dimension `d = 1/a`, which satisfies `d² = 1 + d`.
    ///
    /// It equals `φ` for Fibonacci and `-1/φ` for Yang–Lee.
    pub fn dimension(self) -> Golden {
        // a(a + 1) = 1, so the inverse is a + 1.
        self.parameter()
            .try_add(&Golden::one())
            .expect("small coordinates")
    }
}

impl fmt::Display for Species {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Fibonacci => "Fibonacci",
            Self::YangLee => "Yang–Lee",
        })
    }
}

/// Returns the fusion rules `τ² = 1 + τ`.
pub fn ring() -> Arc<FusionRing> {
    let ring = FusionRing::new(["1", "τ"], |a, b| match a + b {
        2 => vec![ONE, TAU],
        sum => vec![sum],
    });
    Arc::new(ring.expect("the Fibonacci fusion rules are valid"))
}

/// Returns the normal-form table of one species over Q(√5).
pub fn system(species: Species) -> FusionSystem<Golden> {
    table(&species.parameter())
}

/// Returns the normal-form table with invariant `a`, or `None` unless `a² + a = 1`.
///
/// The field is arbitrary. In characteristic five there is one table.
///
/// # Errors
///
/// Reports overflow while testing the equation.
pub fn family<S: Scalar>(a: &S) -> Result<Option<FusionSystem<S>>, FibonacciError> {
    let consistent = a.try_mul(a)?.try_add(a)?.is_one();
    Ok(consistent.then(|| table(a)))
}

fn table<S: Scalar>(a: &S) -> FusionSystem<S> {
    FusionSystem::new(ring(), |m| match (m.a & m.b & m.c & m.d, m.e, m.f) {
        (TAU, _, ONE) => a.clone(),
        (TAU, TAU, TAU) => a.negated(),
        _ => S::one(),
    })
}

/// Returns the symmetric unitary Fibonacci table over Q(√5, √(1/φ)).
///
/// Its block is `F^{τττ}_τ = [[1/φ, √(1/φ)], [√(1/φ), -1/φ]]`. It is gauge
/// equivalent to [`system`]`(Fibonacci)` after enlarging the field. No table
/// with entries in Q(√5) in this class is unitary.
pub fn unitary() -> FusionSystem<Radical> {
    let root = Radical::new(Golden::zero(), Golden::one());
    let embedded = system(Species::Fibonacci).map_symbols(|&value| Radical::embed(value));
    FusionSystem::new(Arc::clone(embedded.ring()), |m| {
        if m.a & m.b & m.c & m.d == TAU && m.e != m.f {
            root
        } else {
            *embedded.symbol(m).expect("coordinates of the same ring")
        }
    })
}

/// Applies the field automorphism `√5 ↦ -√5` to every F-symbol.
///
/// The image satisfies the same pentagons. For a consistent table on the
/// Fibonacci fusion rules it lies in the other gauge class.
///
/// # Errors
///
/// Reports overflow.
pub fn galois_conjugate(
    system: &FusionSystem<Golden>,
) -> Result<FusionSystem<Golden>, FibonacciError> {
    let symbols = system.symbols().iter().map(Golden::exchange);
    let mut symbols = symbols.collect::<Result<Vec<_>, _>>()?.into_iter();
    Ok(FusionSystem::new(Arc::clone(system.ring()), |_| {
        symbols.next().expect("one value for each coordinate")
    }))
}

/// The gauge class of a consistent table, with a gauge to its normal form.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Classification<S: Scalar> {
    /// The invariant `a = F^{τττ}_{τ;11} F^{τ1τ}_{1;ττ}`, a root of `a² + a = 1`.
    pub parameter: S,
    /// A gauge taking the input to [`family`]`(parameter)`.
    pub gauge: Gauge<S>,
}

impl<S: Scalar> Classification<S> {
    /// Checks the invariant and the gauge against the original table.
    ///
    /// No solver is used. Together with the equation for the parameter, an
    /// accepted gauge implies every pentagon of the input.
    ///
    /// # Errors
    ///
    /// Reports overflow or data on another fusion ring.
    pub fn verify(&self, system: &FusionSystem<S>) -> Result<bool, FibonacciError> {
        let Some(normal) = family(&self.parameter)? else {
            return Ok(false);
        };
        Ok(system.transform(&self.gauge)? == normal)
    }
}

impl Classification<Golden> {
    /// Returns the class, or `None` if the public parameter is not a root.
    pub fn species(&self) -> Option<Species> {
        let mut all = Species::ALL.into_iter();
        all.find(|species| species.parameter() == self.parameter)
    }
}

/// Verifies a table on the Fibonacci fusion rules and finds its gauge class.
///
/// Two consistent tables over a field are gauge equivalent if and only if
/// their parameters agree.
///
/// # Errors
///
/// The table must use the fusion rules of [`ring`] and satisfy every pentagon.
/// Overflow makes the answer inconclusive.
pub fn classify<S: Scalar>(system: &FusionSystem<S>) -> Result<Classification<S>, FibonacciError> {
    if !same_ring(system.ring(), &ring()) {
        return Err(FusionError::RingMismatch.into());
    }
    if !system.verify()?.is_consistent() {
        return Err(FibonacciError::InconsistentFusion);
    }
    let parameter = system
        .indicator_scalar(TAU)?
        .ok_or(FusionError::NoDual { label: TAU })?;
    let normal = family(&parameter)?.ok_or(FibonacciError::InconsistentFusion)?;
    match system.equivalence(&normal)? {
        Equivalence::Equivalent(gauge) => Ok(Classification { parameter, gauge }),
        Equivalence::Distinct(_) => unreachable!("the pentagon determines the gauge class"),
    }
}

/// Returns the coordinate of `F^{τττ}_{τ;ef}`.
#[rustfmt::skip]
pub const fn tau_move(e: usize, f: usize) -> Move {
    Move { a: TAU, b: TAU, c: TAU, d: TAU, e, f }
}
