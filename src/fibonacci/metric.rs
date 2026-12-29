//! Lengths of vertex basis vectors in which a fusion system is an isometry.
//!
//! Give the basis vector of each vertex `a b → c` a nonzero real square length
//! `h^{ab}_c`. A tree has the product of the lengths of its vertices. The
//! F-moves preserve these inner products when, in every block,
//!
//! ```text
//! Σ_f F[e, f] h^{bc}_f h^{af}_d F[e', f]* = δ_{e e'} h^{ab}_e h^{ec}_d
//! ```
//!
//! If every length is positive, dividing each vector by the root of its length
//! gives a unitary table over the real or complex numbers. The certificate
//! itself needs no square roots.

use std::sync::Arc;

use crate::fusion::ring::{Vertex, same_ring};
use crate::fusion::{FusionError, FusionRing, FusionSystem, Scalar};

use super::{Classification, FibonacciError, Golden, TAU, classify};

/// One nonzero real square length for each vertex of a fusion ring.
#[derive(Clone, Debug)]
pub struct Metric<S> {
    ring: Arc<FusionRing>,
    lengths: Vec<S>,
}

impl<S: Scalar> Metric<S> {
    /// Evaluates `length` at every vertex `[a, b, c]`.
    ///
    /// # Errors
    ///
    /// Every length must be nonzero.
    pub fn new(
        ring: Arc<FusionRing>,
        length: impl FnMut(Vertex) -> S,
    ) -> Result<Self, FibonacciError> {
        let lengths: Vec<S> = ring.vertices().iter().copied().map(length).collect();
        match lengths.iter().position(S::is_zero) {
            Some(index) => Err(FusionError::ZeroGauge {
                vertex: ring.vertices()[index],
            }
            .into()),
            None => Ok(Self { ring, lengths }),
        }
    }

    /// Returns the lengths in the order of [`FusionRing::vertices`].
    pub fn lengths(&self) -> &[S] {
        &self.lengths
    }

    /// Returns one length, or `None` for an inadmissible vertex.
    pub fn length(&self, vertex: Vertex) -> Option<&S> {
        self.ring.vertex_index(vertex).map(|i| &self.lengths[i])
    }

    fn tree(&self, first: Vertex, second: Vertex) -> Result<S, FibonacciError> {
        match (self.length(first), self.length(second)) {
            (Some(x), Some(y)) => Ok(x.try_mul(y)?),
            _ => Err(FusionError::Inadmissible.into()),
        }
    }

    /// Returns whether all lengths are real and every F-move is an isometry.
    ///
    /// Positivity is a separate question. See [`Self::is_positive`].
    ///
    /// # Errors
    ///
    /// Reports overflow or a system on another fusion ring.
    pub fn preserved_by(&self, system: &FusionSystem<S>) -> Result<bool, FibonacciError> {
        if !same_ring(&self.ring, system.ring()) {
            return Err(FusionError::RingMismatch.into());
        }
        for x in &self.lengths {
            if x.try_conjugate()? != *x {
                return Ok(false);
            }
        }
        for block in self.ring.blocks() {
            let [a, b, c, d] = block.legs;
            let matrix = system.matrix(block.legs).ok_or(FusionError::Inadmissible)?;
            for (row, &e) in matrix.iter().zip(&block.left) {
                for (other, &z) in matrix.iter().zip(&block.left) {
                    let mut product = S::zero();
                    for ((x, y), &f) in row.iter().zip(other).zip(&block.right) {
                        let term = x.try_mul(&y.try_conjugate()?)?;
                        let length = self.tree([b, c, f], [a, f, d])?;
                        product = product.try_add(&term.try_mul(&length)?)?;
                    }
                    let expected = if e == z {
                        self.tree([a, b, e], [e, c, d])?
                    } else {
                        S::zero()
                    };
                    if product != expected {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }
}

impl Metric<Golden> {
    /// Returns whether every length is positive in the real embedding.
    ///
    /// # Errors
    ///
    /// Reports overflow while comparing with zero.
    pub fn is_positive(&self) -> Result<bool, FibonacciError> {
        for length in &self.lengths {
            if length.signum()? <= 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Whether some basis over the real numbers makes a system orthogonal.
#[derive(Clone, Debug)]
pub enum Positivity {
    /// The F-moves preserve these positive lengths.
    Positive(Metric<Golden>),
    /// The gauge-invariant entry `a = F^{τττ}_{τ;11} F^{τ1τ}_{1;ττ}` has `a² > 1`.
    /// An entry of a unitary matrix has modulus at most one.
    ///
    /// The metric is preserved but takes both signs.
    Indefinite {
        /// The value of the invariant.
        entry: Golden,
        /// A preserved metric with lengths of both signs.
        metric: Metric<Golden>,
    },
}

/// Finds a preserved metric and decides whether a positive one exists.
///
/// In the normal form with invariant `a` the lengths are one except for
/// `h^{ττ}_1 = 1/a`. They are transported to the basis of the input. A positive
/// metric exists exactly when `a > 0`.
///
/// # Errors
///
/// Requires a consistent table on the Fibonacci fusion rules, as for
/// [`classify`]. Reports overflow.
pub fn positivity(system: &FusionSystem<Golden>) -> Result<Positivity, FibonacciError> {
    let Classification { parameter, gauge } = classify(system)?;
    let cup = parameter.try_inverse()?;
    let mut lengths = Vec::with_capacity(gauge.factors().len());
    for (&vertex, factor) in system.ring().vertices().iter().zip(gauge.factors()) {
        // The gauge multiplies each vector by its factor to reach the normal form.
        let normal = if vertex == [TAU, TAU, 0] {
            cup
        } else {
            Golden::one()
        };
        lengths.push(normal.try_div(&factor.try_mul(factor)?)?);
    }
    let metric = Metric {
        ring: Arc::clone(system.ring()),
        lengths,
    };
    Ok(if metric.is_positive()? {
        Positivity::Positive(metric)
    } else {
        Positivity::Indefinite {
            entry: parameter,
            metric,
        }
    })
}
