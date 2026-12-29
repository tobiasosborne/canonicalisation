//! The local exchange of two defects, read from F and R symbols.

use super::DefectError;
use crate::crossed::models::{PSI, SIGMA_MINUS, SIGMA_PLUS, Signs, VACUUM, toric_duality};
use crate::crossed::{CrossedData, Number, Phase};

/// One of the two duality defects of the toric code.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum Species {
    /// The defect `sigma+`.
    #[default]
    Plus,
    /// The defect `sigma-`, equal to `e x sigma+`.
    Minus,
}

impl Species {
    /// Returns the charge label in [`crate::crossed::models`].
    pub const fn label(self) -> usize {
        match self {
            Self::Plus => SIGMA_PLUS,
            Self::Minus => SIGMA_MINUS,
        }
    }
}

/// The two phases with which neighbouring defects exchange.
///
/// Let `r_0` and `r_1` be the R entries in the vacuum and fermion channels.
/// They satisfy `r_1 = -i x r_0` for a sign `x`, the chirality. A counterclockwise
/// exchange of defects `i` and `i + 1` acts on the fusion space as
/// `B_i = c (1 + x g_i g_i+1) / sqrt(2)` for the constant
/// [`scalar`](Self::scalar) `c`. These operators satisfy the braid relations
/// exactly. The formula holds for even and odd `i`.
///
/// Equality compares both phases and hence the exact operators.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Exchange {
    vacuum: Phase,
    fermion: Phase,
}

impl Exchange {
    /// Reads the exchange of one species from [`toric_duality`].
    ///
    /// The chirality is the product of the species sign and `s_psi`. The
    /// other two signs change at most the constant.
    pub fn new(signs: Signs, species: Species) -> Self {
        Self::from_data(&toric_duality(signs), species.label(), PSI)
            .expect("the published defects have Ising fusion and F symbols")
    }

    /// Reads the exchange of any Ising defect or anyon from skeletal data.
    ///
    /// `defect` and `fermion` are charge labels. Only the entries needed to
    /// move between the paired basis and the channel of two neighbours are
    /// inspected. This does not check that the data are coherent, for which
    /// use [`CrossedData::verify`].
    ///
    /// # Errors
    ///
    /// The defect must fuse with itself to the vacuum and the fermion, and
    /// absorb the fermion on both sides. The F entries for `(a, b, c)` and
    /// `(a, defect, defect)` must be one when `a, b, c` are the vacuum or the
    /// fermion. Three defects need `F[b, c] = k (-1)^(bc) / sqrt(2)` with one
    /// sign `k`. A vertex gauge can violate these conditions without changing
    /// the theory. Such data are rejected. Finally the two R entries must
    /// differ by `i` or `-i`.
    pub fn from_data(
        data: &CrossedData,
        defect: usize,
        fermion: usize,
    ) -> Result<Self, DefectError> {
        let fusion = data.fusion();
        let count = fusion.charge_count();
        let mut pair = [VACUUM, fermion];
        pair.sort_unstable();
        let ising = defect < count
            && fermion < count
            && defect != fermion
            && fermion != VACUUM
            && defect != VACUUM
            && fusion.channels(defect, defect) == pair
            && fusion.channels(fermion, fermion) == [VACUUM]
            && fusion.channels(fermion, defect) == [defect]
            && fusion.channels(defect, fermion) == [defect];
        if !ising {
            return Err(DefectError::Fusion { defect, fermion });
        }
        let charge = [VACUUM, fermion];
        let require = |labels: [usize; 6], value: Number| {
            if data.f(labels) == value {
                Ok(())
            } else {
                Err(DefectError::FEntry { labels })
            }
        };
        let schur =
            data.f([defect, defect, defect, defect, VACUUM, VACUUM]) * Number::sqrt_two_power(1);
        if schur != Number::ONE && schur != -Number::ONE {
            let labels = [defect, defect, defect, defect, VACUUM, VACUUM];
            return Err(DefectError::FEntry { labels });
        }
        for a in 0..2 {
            for b in 0..2 {
                let ab = charge[a ^ b];
                let sign = Phase::sign(a & b == 1);
                require(
                    [charge[a], defect, defect, ab, defect, charge[b]],
                    Number::ONE,
                )?;
                require(
                    [defect, defect, defect, defect, charge[a], charge[b]],
                    Number::sqrt_two_power(-1) * schur * sign,
                )?;
                for c in 0..2 {
                    let labels = [a, b, c, a ^ b ^ c, a ^ b, b ^ c].map(|bit| charge[bit]);
                    require(labels, Number::ONE)?;
                }
            }
        }
        let [vacuum, fermion] = charge.map(|c| data.r(defect, defect, c));
        let ratio = fermion * vacuum.inverse();
        if ratio != Phase::I && ratio != Phase::I.inverse() {
            return Err(DefectError::RRatio);
        }
        Ok(Self { vacuum, fermion })
    }

    /// Returns the R entries in the vacuum and fermion channels.
    pub const fn phases(&self) -> [Phase; 2] {
        [self.vacuum, self.fermion]
    }

    /// Returns the sign `x` in `r_1 = -i x r_0`, as `1` or `-1`.
    pub fn chirality(&self) -> i32 {
        if self.reversed() { -1 } else { 1 }
    }

    /// Whether the chirality is negative.
    pub(super) fn reversed(&self) -> bool {
        self.fermion * self.vacuum.inverse() == Phase::I
    }

    /// Returns `c` in `B_i = c (1 + x g_i g_i+1) / sqrt(2)`.
    ///
    /// For defects of a crossed theory this phase depends on the choice of
    /// symmetry gauge. The conjugation action of `B_i` does not.
    pub fn scalar(&self) -> Phase {
        self.vacuum * Phase::new(-2 * self.chirality())
    }
}
