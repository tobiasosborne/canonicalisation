//! Generators of common slot symmetries.

use crate::blocks::SlotMove;

/// All exchanges of `rank` slots, with sign plus.
pub fn symmetric(rank: usize) -> Vec<SlotMove> {
    exchanges(rank, false)
}

/// All exchanges of `rank` slots, with sign minus.
pub fn antisymmetric(rank: usize) -> Vec<SlotMove> {
    exchanges(rank, true)
}

fn exchanges(rank: usize, negative: bool) -> Vec<SlotMove> {
    (1..rank)
        .map(|slot| {
            let mut positions: Vec<_> = (0..rank).collect();
            positions.swap(slot - 1, slot);
            SlotMove {
                negative,
                positions,
            }
        })
        .collect()
}

/// Rotations of `rank` slots, as in the trace of a product of matrices.
pub fn cyclic(rank: usize) -> Vec<SlotMove> {
    (rank > 1)
        .then(|| SlotMove {
            negative: false,
            positions: (1..=rank).map(|slot| slot % rank).collect(),
        })
        .into_iter()
        .collect()
}

/// The exchange symmetries of a curvature tensor. Each pair of slots is
/// antisymmetric and the two pairs can be exchanged. The cyclic identity
/// relates three terms, so it is not among them.
pub fn riemann() -> Vec<SlotMove> {
    [
        (true, [1, 0, 2, 3]),
        (true, [0, 1, 3, 2]),
        (false, [2, 3, 0, 1]),
    ]
    .into_iter()
    .map(|(negative, positions)| SlotMove {
        negative,
        positions: positions.to_vec(),
    })
    .collect()
}
