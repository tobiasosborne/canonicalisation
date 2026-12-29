//! Obstructions to realising a fusion system by vector spaces.
//!
//! A fibre functor assigns a nonzero finite-dimensional vector space to each
//! object and turns fusion into the ordinary tensor product, with trivial
//! associativity. The dimensions must then be positive integers that multiply
//! according to the fusion rules. An invertible object of order two must also
//! have indicator one.
//!
//! These conditions are necessary. Passing them does not construct a functor.

use std::fmt;

use super::FusionError;
use super::ring::FusionRing;
use super::scalar::Scalar;
use super::system::FusionSystem;

/// A proof that no fibre functor exists.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FibreObstruction {
    /// The object times its dual is a sum of `square` invertible objects, so
    /// its dimension would satisfy `n² = square`. No integer does.
    Dimension {
        /// The object.
        label: usize,
        /// The number of invertible summands.
        square: usize,
    },
    /// No assignment of positive integers respects all fusion rules.
    NoIntegralDimensions,
    /// The object squares to the unit but the gauge invariant
    /// `F^{aaa}_a F^{a0a}_0` differs from one.
    Indicator {
        /// The object.
        label: usize,
    },
}

impl fmt::Display for FibreObstruction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Dimension { label, square } => {
                write!(f, "label {label} would need dimension n with n² = {square}")
            }
            Self::NoIntegralDimensions => {
                f.write_str("the fusion rules have no positive integral dimensions")
            }
            Self::Indicator { label } => {
                write!(f, "label {label} has order two and a nontrivial associator")
            }
        }
    }
}

impl FusionRing {
    /// Returns the positive integers `n` with `n_a n_b = Σ_c N_{ab}^c n_c`.
    ///
    /// Such a list is unique if it exists. The search is exhaustive because
    /// `n_a` is at most the largest number of channels of `a b` over all `b`.
    pub fn integral_dimensions(&self) -> Option<Vec<usize>> {
        let bounds: Vec<usize> = (0..self.rank())
            .map(|a| (0..self.rank()).map(|b| self.fuse(a, b).len()).max())
            .map(|bound| bound.unwrap_or(0))
            .collect();
        let mut dimensions = Vec::with_capacity(self.rank());
        self.extend_dimensions(&bounds, &mut dimensions)
            .then_some(dimensions)
    }

    fn extend_dimensions(&self, bounds: &[usize], dimensions: &mut Vec<usize>) -> bool {
        let next = dimensions.len();
        let Some(&bound) = bounds.get(next) else {
            return true;
        };
        for value in 1..=bound {
            dimensions.push(value);
            // Channels are sorted, so the last one decides whether a product
            // involves only assigned labels.
            let consistent = (0..=next).all(|a| {
                (0..=next).all(|b| {
                    let channels = self.fuse(a, b);
                    let known = channels.last().is_some_and(|&c| c <= next);
                    let total: usize = channels.iter().filter_map(|&c| dimensions.get(c)).sum();
                    let product = dimensions[a] * dimensions[b];
                    if known {
                        product == total
                    } else {
                        product > total
                    }
                })
            });
            if consistent && self.extend_dimensions(bounds, dimensions) {
                return true;
            }
            dimensions.pop();
        }
        false
    }

    /// Returns an obstruction visible from the fusion rules alone.
    ///
    /// `None` means exactly that positive integral dimensions exist.
    pub fn dimension_obstruction(&self) -> Option<FibreObstruction> {
        for label in 0..self.rank() {
            let channels = self.fuse(label, self.dual(label));
            let square = channels.len();
            let root = square.isqrt();
            if root * root != square && channels.iter().all(|&c| self.is_invertible(c)) {
                return Some(FibreObstruction::Dimension { label, square });
            }
        }
        match self.integral_dimensions() {
            Some(_) => None,
            None => Some(FibreObstruction::NoIntegralDimensions),
        }
    }
}

impl<S: Scalar> FusionSystem<S> {
    /// Looks for an obstruction in the dimensions and order-two associators.
    ///
    /// `None` leaves the existence of a fibre functor undecided.
    ///
    /// # Errors
    ///
    /// Reports overflow while evaluating an indicator.
    pub fn fibre_obstruction(&self) -> Result<Option<FibreObstruction>, FusionError> {
        if let Some(obstruction) = self.ring().dimension_obstruction() {
            return Ok(Some(obstruction));
        }
        for label in 0..self.ring().rank() {
            if self.ring().fuse(label, label) != [0] {
                continue;
            }
            if let Some(value) = self.indicator_scalar(label)? {
                if !value.is_one() {
                    return Ok(Some(FibreObstruction::Indicator { label }));
                }
            }
        }
        Ok(None)
    }
}
