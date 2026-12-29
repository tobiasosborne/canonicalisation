//! Exact dimensions of fusion spaces with many objects.
//!
//! The dimension of the space `x₁ ⋯ xₙ → c` counts fusion trees. It is found by
//! multiplying fusion matrices. A common power of two is stripped after every
//! step. For Ising-type fusion rules the remaining entries stay bounded, so a
//! word of a million defects needs constant memory and small integers.

use std::fmt;

use crate::order::Order;

use super::FusionError;
use super::ring::FusionRing;

/// The exact count `odd * 2^exponent`, with `odd` odd or the count zero.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DyadicCount {
    odd: u128,
    exponent: u64,
}

impl DyadicCount {
    /// Constructs and reduces `factor * 2^exponent`.
    fn new(factor: u128, exponent: u64) -> Result<Self, FusionError> {
        if factor == 0 {
            return Ok(Self {
                odd: 0,
                exponent: 0,
            });
        }
        let shift = factor.trailing_zeros();
        Ok(Self {
            odd: factor >> shift,
            exponent: exponent
                .checked_add(shift.into())
                .ok_or(FusionError::CountOverflow)?,
        })
    }

    /// Returns the odd factor, or zero for an empty space.
    pub const fn odd(&self) -> u128 {
        self.odd
    }

    /// Returns the exponent of two, or zero for an empty space.
    pub const fn exponent(&self) -> u64 {
        self.exponent
    }

    /// Returns the number of qubits when the space is a tensor product of them.
    pub fn qubits(&self) -> Option<u64> {
        (self.odd == 1).then_some(self.exponent)
    }

    /// Returns the count if it fits in 128 bits.
    pub fn value(&self) -> Option<u128> {
        let shift = u32::try_from(self.exponent).ok()?;
        1_u128.checked_shl(shift)?.checked_mul(self.odd)
    }

    /// Expands the count to an exact decimal number.
    ///
    /// The cost is quadratic in the number of digits.
    pub fn to_order(&self) -> Order {
        const BITS: u32 = 30;
        let mut order = Order::zero();
        for chunk in (0..u128::BITS.div_ceil(BITS)).rev() {
            order *= 1 << BITS;
            let mut digit = Order::one();
            digit *= (self.odd >> (chunk * BITS)) as usize & ((1 << BITS) - 1);
            order += &digit;
        }
        let step = u64::from(BITS);
        for _ in 0..self.exponent / step {
            order *= 1 << BITS;
        }
        order *= 1 << (self.exponent % step);
        order
    }
}

impl fmt::Display for DyadicCount {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.odd, self.exponent) {
            (odd, 0) => write!(f, "{odd}"),
            (1, exponent) => write!(f, "2^{exponent}"),
            (odd, exponent) => write!(f, "{odd}·2^{exponent}"),
        }
    }
}

/// The dimension of a fusion space for every total charge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChannelCounts {
    factors: Vec<u128>,
    exponent: u64,
}

impl ChannelCounts {
    fn unit(rank: usize) -> Self {
        let mut factors = vec![0; rank];
        factors[0] = 1;
        Self {
            factors,
            exponent: 0,
        }
    }

    /// Returns the count for one total charge.
    ///
    /// # Errors
    ///
    /// The label must exist and the exponent must fit in 64 bits.
    pub fn get(&self, total: usize) -> Result<DyadicCount, FusionError> {
        let factor = self
            .factors
            .get(total)
            .ok_or(FusionError::LabelOutOfBounds {
                label: total,
                rank: self.factors.len(),
            })?;
        DyadicCount::new(*factor, self.exponent)
    }
}

/// Divides a nonzero list by the largest common power of two.
fn strip(factors: &mut [u128], exponent: &mut u64) -> Result<(), FusionError> {
    let shift = factors.iter().fold(0, |bits, x| bits | x).trailing_zeros();
    // The unit laws keep every fusion matrix nonzero.
    debug_assert!(shift < u128::BITS);
    for factor in factors {
        *factor >>= shift;
    }
    *exponent = exponent
        .checked_add(shift.into())
        .ok_or(FusionError::CountOverflow)?;
    Ok(())
}

impl FusionRing {
    /// Counts fusion trees for an ordered list of objects and every total.
    ///
    /// The empty word has one tree with trivial total. The input is streamed
    /// and only one list of `rank` integers is kept.
    ///
    /// # Errors
    ///
    /// Requires valid labels. Returns [`FusionError::CountOverflow`] if a count
    /// divided by the common power of two exceeds 128 bits.
    pub fn count_channels(
        &self,
        word: impl IntoIterator<Item = usize>,
    ) -> Result<ChannelCounts, FusionError> {
        let mut counts = ChannelCounts::unit(self.rank());
        let mut next = vec![0_u128; self.rank()];
        for label in word {
            self.check_label(label)?;
            next.fill(0);
            for (total, &count) in counts.factors.iter().enumerate() {
                if count == 0 {
                    continue;
                }
                for &channel in self.fuse(total, label) {
                    next[channel] = next[channel]
                        .checked_add(count)
                        .ok_or(FusionError::CountOverflow)?;
                }
            }
            strip(&mut next, &mut counts.exponent)?;
            std::mem::swap(&mut counts.factors, &mut next);
        }
        Ok(counts)
    }

    /// Counts fusion trees for many copies of one object by repeated squaring.
    ///
    /// The number of matrix products is logarithmic in `copies`.
    ///
    /// # Errors
    ///
    /// Requires a valid label. Returns [`FusionError::CountOverflow`] under the
    /// conditions of [`Self::count_channels`], also for intermediate powers.
    pub fn count_copies(&self, label: usize, copies: u64) -> Result<ChannelCounts, FusionError> {
        self.check_label(label)?;
        let rank = self.rank();
        let mut counts = ChannelCounts::unit(rank);
        let mut square = vec![0_u128; rank * rank];
        for row in 0..rank {
            for &column in self.fuse(row, label) {
                square[row * rank + column] = 1;
            }
        }
        let mut scale = 0;
        let mut remaining = copies;
        while remaining != 0 {
            if remaining & 1 == 1 {
                let mut factors = multiply(&counts.factors, &square, rank)?;
                counts.exponent = counts
                    .exponent
                    .checked_add(scale)
                    .ok_or(FusionError::CountOverflow)?;
                strip(&mut factors, &mut counts.exponent)?;
                counts.factors = factors;
            }
            remaining >>= 1;
            if remaining != 0 {
                square = multiply(&square, &square, rank)?;
                scale = scale.checked_mul(2).ok_or(FusionError::CountOverflow)?;
                strip(&mut square, &mut scale)?;
            }
        }
        Ok(counts)
    }
}

/// Multiplies a row-major matrix with `rank` columns by a square matrix.
fn multiply(left: &[u128], right: &[u128], rank: usize) -> Result<Vec<u128>, FusionError> {
    let mut product = Vec::with_capacity(left.len());
    for row in left.chunks_exact(rank) {
        for column in 0..rank {
            let mut total = 0_u128;
            for (x, y) in row.iter().zip(right.iter().skip(column).step_by(rank)) {
                total = x
                    .checked_mul(*y)
                    .and_then(|term| total.checked_add(term))
                    .ok_or(FusionError::CountOverflow)?;
            }
            product.push(total);
        }
    }
    Ok(product)
}
