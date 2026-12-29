//! Finite rational linear combinations in the direct sum over diagrams.
//! Every update is staged before touching the map. A rejected coefficient,
//! malformed matching or overflow cannot leave a partial sum in the caller.

use super::{Error, Fraction, Position, reduce};
use std::collections::BTreeMap;

const ZERO: Fraction = Fraction {
    numerator: 0,
    denominator: 1,
};

fn divisor(a: i128, b: i128) -> i128 {
    debug_assert!(b > 0);
    let (mut x, mut y) = (a.unsigned_abs(), b as u128);
    while y != 0 {
        (x, y) = (y, x % y);
    }
    // gcd(a,b) divides the positive signed denominator b.
    x as i128
}

fn rational(num: i128, den: i128) -> Result<Fraction, Error> {
    if den <= 0 {
        return Err(Error::Denominator);
    }
    let g = divisor(num, den);
    Ok(Fraction {
        numerator: num / g,
        denominator: den / g,
    })
}

fn product(a: Fraction, b: Fraction) -> Result<Fraction, Error> {
    let u = divisor(a.numerator, b.denominator);
    let v = divisor(b.numerator, a.denominator);
    rational(
        (a.numerator / u)
            .checked_mul(b.numerator / v)
            .ok_or(Error::Overflow)?,
        (a.denominator / v)
            .checked_mul(b.denominator / u)
            .ok_or(Error::Overflow)?,
    )
}

fn sum(a: Fraction, b: Fraction) -> Result<Fraction, Error> {
    let g = divisor(a.denominator, b.denominator);
    let x = a.denominator / g;
    let y = b.denominator / g;
    let left = a.numerator.checked_mul(y).ok_or(Error::Overflow)?;
    let right = b.numerator.checked_mul(x).ok_or(Error::Overflow)?;
    let num = left.checked_add(right).ok_or(Error::Overflow)?;
    let h = divisor(num, g);
    rational(
        num / h,
        x.checked_mul(b.denominator / h).ok_or(Error::Overflow)?,
    )
}

/// A finite sum of stable metric curvature contractions with rational
/// coefficients. Diagrams of different degrees may coexist. No global
/// directory is required. Equality is exact modulo the curvature relations.
///
/// ```
/// use canonicalisation::quartic::{Fraction, Sparse};
/// let mut value = Sparse::default();
/// value.add(Fraction { numerator: 2, denominator: 1 }, &[4,7,5,6,0,2,3,1])?;
/// assert!(value.separate(&Sparse::default()).is_some());
/// value.add(Fraction { numerator: 1, denominator: 1 }, &[4,5,6,7,0,1,2,3])?;
/// assert!(value.is_zero());
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Sparse {
    entries: BTreeMap<Position, Fraction>,
}

/// A nonzero difference witnessed by two distinct reduced coefficients.
/// Recheck against the two expressions with [`Self::verify`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Separation {
    pub position: Position,
    pub left: Fraction,
    pub right: Fraction,
}

impl Separation {
    /// Confirm the claimed values and their inequality. This checks an
    /// individual witness, irrespective of how it was found.
    pub fn verify(&self, left: &Sparse, right: &Sparse) -> bool {
        self.left != self.right
            && left.coefficient(self.position) == self.left
            && right.coefficient(self.position) == self.right
    }
}

impl Sparse {
    /// The zero polynomial has no stored coefficients.
    pub fn is_zero(&self) -> bool {
        self.entries.is_empty()
    }

    /// Coefficient in the compact rational basis. All absent positions,
    /// including out-of-range ones, return the fraction zero over one.
    pub fn coefficient(&self, position: Position) -> Fraction {
        self.entries.get(&position).copied().unwrap_or(ZERO)
    }

    /// Nonzero reduced fractions in degree, graph and local basis order.
    pub fn terms(&self) -> impl ExactSizeIterator<Item = (Position, Fraction)> + '_ {
        self.entries.iter().map(|(&p, &q)| (p, q))
    }

    /// Find the first distinguishing coefficient. Returns `None` precisely
    /// for equal polynomials, even when the input terms were different.
    pub fn separate(&self, other: &Self) -> Option<Separation> {
        let first = |a: &Self, b: &Self| {
            a.terms()
                .find_map(|(p, q)| (b.coefficient(p) != q).then_some(p))
        };
        let position = first(self, other)
            .into_iter()
            .chain(first(other, self))
            .min()?;
        Some(Separation {
            position,
            left: self.coefficient(position),
            right: other.coefficient(position),
        })
    }

    // Incoming positions are unique and valid by construction.
    fn apply(
        &mut self,
        scale: Fraction,
        terms: impl Iterator<Item = (Position, Fraction)>,
    ) -> Result<(), Error> {
        let scale = rational(scale.numerator, scale.denominator)?;
        let mut changes = Vec::new();
        for (p, value) in terms {
            let q = sum(self.coefficient(p), product(scale, value)?)?;
            changes.push((p, q));
        }
        for (p, q) in changes {
            if q.numerator == 0 {
                self.entries.remove(&p);
            } else {
                self.entries.insert(p, q);
            }
        }
        Ok(())
    }

    /// Add a scaled raw mate word. Even zero-weight inputs are validated.
    ///
    /// # Errors
    /// On invalid mates, a nonpositive denominator or signed 128-bit
    /// arithmetic overflow, returns an error and leaves the sum unchanged.
    pub fn add(&mut self, scale: Fraction, mates: &[usize]) -> Result<(), Error> {
        let reduction = reduce(mates)?;
        let key = reduction.topology.key();
        let terms = reduction
            .coordinates
            .into_iter()
            .enumerate()
            .filter_map(|(local, value)| {
                (value != 0).then_some((
                    Position { key, local },
                    Fraction {
                        numerator: i128::from(value),
                        denominator: 1,
                    },
                ))
            });
        self.apply(scale, terms)
    }

    /// Add a scaled basis element directly.
    ///
    /// # Errors
    /// Rejects invalid positions, nonpositive denominators and coefficient
    /// overflow. A failed operation leaves the sum unchanged.
    pub fn add_basis(&mut self, scale: Fraction, position: Position) -> Result<(), Error> {
        if position.local >= position.key.topology().curvature_dimension() {
            return Err(Error::BasisPosition);
        }
        self.apply(
            scale,
            std::iter::once((
                position,
                Fraction {
                    numerator: 1,
                    denominator: 1,
                },
            )),
        )
    }

    /// Add a scaled polynomial, retaining only its nonzero contributions.
    ///
    /// # Errors
    /// A nonpositive denominator or coefficient overflow leaves the sum unchanged.
    pub fn add_scaled(&mut self, scale: Fraction, other: &Self) -> Result<(), Error> {
        self.apply(scale, other.terms())
    }
}
