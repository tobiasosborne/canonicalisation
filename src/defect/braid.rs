//! Braid operators as signed permutations of Majorana operators.

use super::{Channel, DefectError, Exchange, Signed, check_count};
use crate::crossed::Phase;

/// An exchange of defects `at` and `at + 1`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Crossing {
    /// Position of the first defect.
    pub at: usize,
    /// Whether this is the clockwise exchange, the inverse of the R move.
    pub inverse: bool,
}

impl Crossing {
    /// The exchange `B_at` given by the R symbols.
    pub const fn positive(at: usize) -> Self {
        Self { at, inverse: false }
    }

    /// The inverse of `B_at`.
    pub const fn negative(at: usize) -> Self {
        Self { at, inverse: true }
    }

    /// Returns the inverse exchange.
    #[must_use]
    pub const fn inverted(self) -> Self {
        Self {
            inverse: !self.inverse,
            ..self
        }
    }

    pub(super) fn check(self, count: usize) -> Result<(), DefectError> {
        // `at + 1 < count` without overflow.
        if count < 2 || self.at > count - 2 {
            return Err(DefectError::Crossing { at: self.at, count });
        }
        Ok(())
    }
}

/// The action of a braid on the operators of the fusion space.
///
/// The operator `W` of the braid satisfies `W^-1 g_j W = s g_o`, where `o` is
/// the position from which defect `j` came. The braid stores `o` and the sign
/// `s` for every `j`, which fixes `W` up to a phase. The product of the scalar
/// factors of all exchanges is stored as well. What remains unknown is the sign
/// of the product of the factors `(1 + x g_i g_i+1) / sqrt(2)`.
///
/// Appending an exchange takes constant time. Composition, inversion and any
/// power take time linear in the number of defects.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Braid {
    exchange: Exchange,
    origins: Vec<Signed>,
    scalar: Phase,
}

impl Braid {
    /// Returns the trivial braid on `count` defects.
    ///
    /// # Errors
    ///
    /// The count must be even and at most [`MAX_DEFECTS`](super::MAX_DEFECTS).
    pub fn identity(exchange: Exchange, count: usize) -> Result<Self, DefectError> {
        check_count(count)?;
        Ok(Self {
            exchange,
            origins: (0..count).map(|j| Signed::new(j, false)).collect(),
            scalar: Phase::ONE,
        })
    }

    /// Composes exchanges in the order in which they are performed.
    ///
    /// # Errors
    ///
    /// The count must be valid and every exchange must have two neighbours.
    pub fn from_crossings(
        exchange: Exchange,
        count: usize,
        crossings: impl IntoIterator<Item = Crossing>,
    ) -> Result<Self, DefectError> {
        let mut braid = Self::identity(exchange, count)?;
        for crossing in crossings {
            braid.append(crossing)?;
        }
        Ok(braid)
    }

    /// Performs one more exchange after this braid.
    ///
    /// # Errors
    ///
    /// The position must have a right neighbour.
    pub fn append(&mut self, crossing: Crossing) -> Result<(), DefectError> {
        crossing.check(self.count())?;
        let i = crossing.at;
        let negative = self.exchange.reversed() != crossing.inverse;
        let (left, right) = (self.origins[i], self.origins[i + 1]);
        self.origins[i] = right.flip(negative);
        self.origins[i + 1] = left.flip(!negative);
        let scalar = self.exchange.scalar();
        self.scalar = self.scalar
            * if crossing.inverse {
                scalar.inverse()
            } else {
                scalar
            };
        Ok(())
    }

    /// Returns the local exchange data.
    pub fn exchange(&self) -> Exchange {
        self.exchange
    }

    /// Returns the number of defects.
    pub fn count(&self) -> usize {
        self.origins.len()
    }

    /// Returns `(o, negative)` with `W^-1 g_position W = (-1)^negative g_o`.
    ///
    /// # Panics
    ///
    /// Panics if the position is out of range.
    pub fn origin(&self, position: usize) -> (usize, bool) {
        let origin = self.origins[position];
        (origin.defect(), origin.negative())
    }

    /// Returns the product of [`Exchange::scalar`] over all exchanges, with
    /// inverses for clockwise ones.
    pub fn scalar(&self) -> Phase {
        self.scalar
    }

    /// Performs `next` after this braid.
    ///
    /// # Errors
    ///
    /// Both braids need the same count and exchange data.
    pub fn then(&self, next: &Self) -> Result<Self, DefectError> {
        self.compatible(next)?;
        let origins = next.origins.iter();
        Ok(Self {
            exchange: self.exchange,
            origins: origins
                .map(|step| self.origins[step.defect()].flip(step.negative()))
                .collect(),
            scalar: self.scalar * next.scalar,
        })
    }

    /// Returns the inverse braid.
    #[must_use]
    pub fn inverse(&self) -> Self {
        let mut origins = self.origins.clone();
        for (j, origin) in self.origins.iter().enumerate() {
            origins[origin.defect()] = Signed::new(j, origin.negative());
        }
        Self {
            origins,
            scalar: self.scalar.inverse(),
            ..*self
        }
    }

    /// Repeats this braid. A negative exponent repeats the inverse.
    ///
    /// The running time does not depend on the exponent. Going once around a
    /// cycle of positions multiplies every operator on it by the same sign, so
    /// only the exponent modulo the cycle length has to be followed.
    #[must_use]
    pub fn power(&self, exponent: i128) -> Self {
        if exponent < 0 {
            return self.inverse().repeat(exponent.unsigned_abs());
        }
        self.repeat(exponent.unsigned_abs())
    }

    fn repeat(&self, exponent: u128) -> Self {
        let mut origins = self.origins.clone();
        let mut seen = vec![false; self.count()];
        // signs[k] is the sign collected on the first k steps of the cycle.
        let (mut cycle, mut signs) = (Vec::new(), Vec::new());
        for start in 0..self.count() {
            if seen[start] {
                continue;
            }
            cycle.clear();
            signs.clear();
            let (mut position, mut sign) = (start, false);
            while !seen[position] {
                seen[position] = true;
                cycle.push(position);
                signs.push(sign);
                sign ^= self.origins[position].negative();
                position = self.origins[position].defect();
            }
            let length = cycle.len() as u128;
            let turns = sign && exponent / length % 2 == 1;
            let steps = (exponent % length) as usize;
            for (k, &position) in cycle.iter().enumerate() {
                let (target, wrap) = if steps < cycle.len() - k {
                    (k + steps, false)
                } else {
                    (steps - (cycle.len() - k), sign)
                };
                let negative = signs[k] ^ signs[target] ^ wrap ^ turns;
                origins[position] = Signed::new(cycle[target], negative);
            }
        }
        Self {
            origins,
            scalar: self.scalar.pow((exponent % 16) as i32),
            ..*self
        }
    }

    /// Returns a neighbouring pair on which two braids act differently.
    ///
    /// `None` means that the braids act by the same operator up to a phase on
    /// the states with total charge `total`. With `Some(i)` they send the
    /// channel operator `P_i,i+1` to different operators there. Two defects
    /// span one state, so every braid of two defects is a phase. With four
    /// defects the operators `P_01` and `P_23` agree up to the total charge.
    ///
    /// # Errors
    ///
    /// Both braids need the same count and exchange data.
    pub fn difference(&self, other: &Self, total: Channel) -> Result<Option<usize>, DefectError> {
        self.compatible(other)?;
        let count = self.count();
        if count <= 2 {
            return Ok(None);
        }
        Ok((0..count - 1)
            .find(|&i| self.channel_operator(i, total) != other.channel_operator(i, total)))
    }

    /// Returns `W^-1 P_i,i+1 W` as an increasing pair and a sign.
    fn channel_operator(&self, i: usize, total: Channel) -> (usize, usize, bool) {
        let (a, b) = (self.origins[i], self.origins[i + 1]);
        let negative = a.negative() ^ b.negative() ^ (a.defect() > b.defect());
        let (a, b) = (a.defect().min(b.defect()), a.defect().max(b.defect()));
        if self.count() != 4 || a == 0 {
            return (a, b, negative);
        }
        // P_01 P_23 = P_12 P_03 = -P_02 P_13 is the total sign. Name each
        // operator by the pair that contains defect 0.
        let partner = 6 - a - b;
        let crossed = partner == 2;
        (0, partner, negative ^ crossed ^ total.is_fermion())
    }

    pub(super) fn origins(&self) -> &[Signed] {
        &self.origins
    }

    pub(super) fn compatible(&self, other: &Self) -> Result<(), DefectError> {
        compatible(
            (self.exchange, self.count()),
            (other.exchange, other.count()),
        )
    }
}

pub(super) fn compatible(
    left: (Exchange, usize),
    right: (Exchange, usize),
) -> Result<(), DefectError> {
    if left.0 != right.0 {
        return Err(DefectError::Exchange);
    }
    if left.1 != right.1 {
        return Err(DefectError::Size {
            left: left.1,
            right: right.1,
        });
    }
    Ok(())
}
