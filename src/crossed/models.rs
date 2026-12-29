//! Toric code defect theories and the order-two layer that relates them.

use super::{CrossedData, CrossedError, CrossedFusion, CrossedModular, Group, Number, Phase};

/// The vacuum of the toric code.
pub const VACUUM: usize = 0;
/// The electric boson.
pub const E: usize = 1;
/// The magnetic boson.
pub const M: usize = 2;
/// The fermion `e x m`.
pub const PSI: usize = 3;
/// The defect with positive label.
pub const SIGMA_PLUS: usize = 4;
/// The defect with negative label, equal to `e x sigma+`.
pub const SIGMA_MINUS: usize = 5;

/// Names of the six charges in label order.
pub const NAMES: [&str; 6] = ["1", "e", "m", "psi", "s+", "s-"];

/// Independent signs in the [published solution][paper] for e-m duality.
///
/// A field is true when the corresponding sign is negative. Only the
/// Frobenius-Schur sign distinguishes inequivalent theories. The other two
/// are removed by [`duality_gauge`] and [`duality_relabelling`].
///
/// [paper]: https://arxiv.org/abs/1410.4540
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct Signs {
    /// The Frobenius-Schur indicator of both defects.
    pub schur: bool,
    /// The sign `s_e`.
    pub electric: bool,
    /// The sign `s_psi`.
    pub fermion: bool,
}

impl Signs {
    /// Lists all eight choices.
    pub fn all() -> [Self; 8] {
        std::array::from_fn(|i| Self {
            schur: i & 4 != 0,
            electric: i & 2 != 0,
            fermion: i & 1 != 0,
        })
    }
}

const fn electric(a: usize) -> usize {
    a & 1
}

const fn magnetic(a: usize) -> usize {
    a >> 1 & 1
}

/// The label of `sigma+` or `sigma-`, as the sign exponent `+1` or `-1`.
const fn side(sigma: usize) -> i32 {
    if sigma == SIGMA_PLUS { 1 } else { -1 }
}

/// Phase one or minus one according to the parity of `bits`.
fn parity(bits: usize) -> Phase {
    Phase::sign(bits % 2 == 1)
}

/// The chosen square root of the topological spin of an anyon.
fn root_spin(a: usize) -> Phase {
    if a == PSI { Phase::I } else { Phase::ONE }
}

/// Fusion rules of the toric code with its two e-m duality defects.
///
/// Charges 0 to 3 are `1, e, m, psi` and charges 4 and 5 are the defects.
/// The nontrivial symmetry exchanges `e` with `m` and fixes the other four.
pub fn duality_fusion() -> CrossedFusion {
    let fuse = |a: usize, b: usize| match (a < 4, b < 4) {
        (true, true) => vec![a ^ b],
        // e and m exchange the defects. The fermion fixes both.
        (true, false) => vec![4 + ((b - 4) ^ (electric(a) ^ magnetic(a)))],
        (false, true) => vec![4 + ((a - 4) ^ (electric(b) ^ magnetic(b)))],
        (false, false) if a == b => vec![VACUUM, PSI],
        (false, false) => vec![E, M],
    };
    CrossedFusion::new(
        Group::cyclic(2),
        vec![0, 0, 0, 0, 1, 1],
        vec![
            (0..6).collect(),
            vec![VACUUM, M, E, PSI, SIGMA_PLUS, SIGMA_MINUS],
        ],
        (0..6)
            .map(|a| (0..6).map(|b| fuse(a, b)).collect())
            .collect(),
    )
    .expect("the duality fusion rules are consistent")
}

/// The full skeletal data for e-m duality in the toric code.
///
/// Barkeshli, Bonderson, Cheng and Wang solve the coherence equations by the
/// product of an Ising category with Vec(Z_2), where `e` generates Vec(Z_2).
/// The anyons keep `R^{ab} = (-1)^{a_e b_m}`. All eta symbols are one.
pub fn toric_duality(signs: Signs) -> CrossedData {
    let schur = Phase::sign(signs.schur);
    let sign_e = Phase::sign(signs.electric);
    // Exponent sign of s_psi and the basic defect phase t.
    let fermion = if signs.fermion { -1 } else { 1 };
    let root_schur = if signs.schur { Phase::I } else { Phase::ONE };
    let t = root_schur * Phase::new(fermion);

    let f = |[a, b, c, d, e, f]: [usize; 6]| match (a < 4, b < 4, c < 4) {
        (true, false, true) => parity(magnetic(a) * magnetic(c)).into(),
        (false, true, false) => parity(magnetic(b) * magnetic(d)).into(),
        (false, false, false) => {
            Number::sqrt_two_power(-1) * (schur * parity(magnetic(e) * magnetic(f)))
        }
        _ => Number::ONE,
    };
    let r = |a: usize, b: usize, c: usize| match (a < 4, b < 4) {
        (true, true) => parity(electric(a) * magnetic(b)),
        (true, false) => root_spin(a),
        (false, true) => {
            let bits = electric(b) + magnetic(b);
            sign_e.pow(bits as i32) * Phase::I.pow(side(a) * fermion * magnetic(b) as i32)
        }
        (false, false) => {
            let power = if magnetic(c) == 0 { 1 } else { -3 };
            let swap = if a == b { Phase::ONE } else { sign_e };
            swap * t.pow(side(a) * power)
        }
    };
    let u = |k: usize, a: usize, b: usize, c: usize| {
        if k == 0 || a == VACUUM || b == VACUUM {
            return Phase::ONE;
        }
        // The invertible charge at a mixed vertex, or the channel of two defects.
        let (anyon, orientation) = match (a < 4, b < 4) {
            (true, true) => {
                let spins = root_spin(a) * root_spin(b) * root_spin(c).inverse();
                return spins * parity(magnetic(a) * electric(b));
            }
            (true, false) => (a, side(b)),
            (false, true) => (b, -side(a)),
            (false, false) => (c, side(a)),
        };
        let quarter = Phase::new(2 * orientation * fermion);
        match anyon {
            VACUUM => Phase::ONE,
            E => schur * sign_e * quarter,
            M => schur * sign_e * quarter.inverse(),
            // The sign of the defect times s_psi, for each order of the inputs.
            _ => Phase::sign((orientation * fermion < 0) != (b < 4)),
        }
    };
    CrossedData::new(duality_fusion(), f, r, u, |_, _, _| Phase::ONE)
        .expect("the published entries are small")
}

/// The duality theory with its quantum dimensions, 1 for anyons and sqrt(2) for defects.
pub fn toric_duality_sectors(signs: Signs) -> CrossedModular {
    let root = Number::sqrt_two_power(1);
    let one = Number::ONE;
    CrossedModular::new(toric_duality(signs), vec![one, one, one, one, root, root])
        .expect("the defects have dimension sqrt(2)")
}

/// The vertex phases that reverse `s_e` in [`toric_duality`].
pub fn duality_gauge(a: usize, b: usize, c: usize) -> Phase {
    let negative = matches!(
        (a, b, c),
        (SIGMA_PLUS, PSI, _)
            | (SIGMA_MINUS, PSI, _)
            | (PSI, SIGMA_PLUS, _)
            | (PSI, SIGMA_MINUS, _)
            | (E, SIGMA_PLUS, _)
            | (E, SIGMA_MINUS, _)
            | (SIGMA_PLUS, M, _)
            | (SIGMA_MINUS, M, _)
            | (SIGMA_MINUS, SIGMA_PLUS, E)
            | (SIGMA_PLUS, SIGMA_MINUS, M)
            | (SIGMA_MINUS, SIGMA_MINUS, VACUUM)
            | (SIGMA_PLUS, SIGMA_PLUS, PSI)
    );
    Phase::sign(negative)
}

/// The relabelling that exchanges the defects. With the symmetry gauge phase
/// equal to the Frobenius-Schur sign on both defects, it reverses `s_psi`.
pub const fn duality_relabelling() -> [usize; 6] {
    [VACUUM, E, M, PSI, SIGMA_MINUS, SIGMA_PLUS]
}

/// The bosonic order-two layer with one defect in each grade.
///
/// The nontrivial layer has `F^{111} = -1` and `R^{11} = -i`.
pub fn order_two_layer(nontrivial: bool) -> CrossedData {
    let fusion = CrossedFusion::new(
        Group::cyclic(2),
        vec![0, 1],
        vec![vec![0, 1]; 2],
        vec![vec![vec![0], vec![1]], vec![vec![1], vec![0]]],
    )
    .expect("the group of order two grades itself");
    let twisted = |labels: &[usize]| nontrivial && labels.iter().all(|&a| a == 1);
    CrossedData::new(
        fusion,
        |[a, b, c, ..]| Phase::sign(twisted(&[a, b, c])).into(),
        |a, b, _| {
            if twisted(&[a, b]) {
                Phase::I.inverse()
            } else {
                Phase::ONE
            }
        },
        |_, _, _, _| Phase::ONE,
        |_, _, _| Phase::ONE,
    )
    .expect("the layer entries are phases")
}

/// The toric code with an order-two symmetry that fixes every anyon.
///
/// Defects are labelled `4 + a` for an anyon `a` and fuse by
/// `a_1 x b_1 = a b w`, where `w` is the fractionalisation anyon. The bit
/// `twisted` selects one of the two associators for each `w`. With `w = psi`
/// the all-defect associator is `-i` or `i`, and eta is nontrivial.
///
/// # Errors
///
/// `w` must be one of the four anyons.
pub fn toric_unpermuted(w: usize, twisted: bool) -> Result<CrossedData, CrossedError> {
    if w > PSI {
        return Err(CrossedError::Inadmissible { labels: vec![w] });
    }
    let (anyon, grade) = (|a: usize| a & 3, |a: usize| a >> 2);
    let cocycle = |g: usize, h: usize| if g & h == 1 { w } else { VACUUM };
    let braid = |a: usize, b: usize| parity(electric(a) * magnetic(b));
    let flux = |g: usize, h: usize, k: usize| {
        if g & h & k == 0 {
            return Phase::ONE;
        }
        let base = if w == PSI {
            Phase::I.inverse()
        } else {
            Phase::ONE
        };
        base * Phase::sign(twisted)
    };
    let fuse =
        |a: usize, b: usize| (anyon(a) ^ anyon(b) ^ cocycle(grade(a), grade(b))) + ((a ^ b) & 4);
    let fusion = CrossedFusion::new(
        Group::cyclic(2),
        (0..8).map(grade).collect(),
        vec![(0..8).collect(); 2],
        (0..8)
            .map(|a| (0..8).map(|b| vec![fuse(a, b)]).collect())
            .collect(),
    )?;
    CrossedData::new(
        fusion,
        |[a, b, c, ..]| {
            let braid = braid(cocycle(grade(a), grade(b)), anyon(c));
            (flux(grade(a), grade(b), grade(c)) * braid.inverse()).into()
        },
        |a, b, _| braid(anyon(a), anyon(b)),
        |k, a, b, _| flux(grade(a), grade(b), k).inverse(),
        |x, g, h| {
            let w = cocycle(g, h);
            let monodromy = braid(anyon(x), w) * braid(w, anyon(x));
            monodromy * flux(g, h, grade(x)).inverse()
        },
    )
}
