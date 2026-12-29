//! Exact conversions between pointed, fusion and crossed data.
//!
//! These forget information. Comparing the outputs can rule out a proposed
//! equivalence preserving that information. Equality of outputs alone does
//! not establish equivalence of the crossed theories. None of the conversions
//! certifies the full source data. Use [`CrossedData::verify`] for that.

use crate::crossed::{self, CrossedData, Number};
use crate::fusion::ring::Move;
use crate::fusion::{
    Complex, FusionError, FusionRing, FusionSystem, Rational, Scalar, ScalarError, Surd,
};
use crate::pointed::{self, Associator, Group, Module, Phase};
use std::sync::Arc;

/// Indices into the crossed toric-code model in the order used by
/// [`toric_twist`](crate::fusion::models::toric_twist). Pass to [`FusionSystem::restrict`].
pub const TORIC_FUSION_ORDER: [usize; 6] = {
    use crossed::models::{E, M, PSI, SIGMA_MINUS, SIGMA_PLUS, VACUUM};
    [VACUUM, PSI, SIGMA_PLUS, E, M, SIGMA_MINUS]
};

/// Rejected conversion. An unsupported scalar is never rounded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    Pointed(pointed::Error),
    Fusion(FusionError),
    NotPointedLayer,
    NotAnEighthRoot(Phase),
    OutsideField(Move),
    InvalidGrading,
}

impl From<pointed::Error> for Error {
    fn from(value: pointed::Error) -> Self {
        Self::Pointed(value)
    }
}

impl From<FusionError> for Error {
    fn from(value: FusionError) -> Self {
        Self::Fusion(value)
    }
}

impl From<ScalarError> for Error {
    fn from(value: ScalarError) -> Self {
        Self::Fusion(value.into())
    }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "category conversion error: {self:?}")
    }
}

impl std::error::Error for Error {}

fn group(data: &CrossedData) -> Result<Group, Error> {
    let g = data.fusion().group();
    let rows = (0..g.order()).map(|a| (0..g.order()).map(|b| g.product(a, b)).collect());
    Ok(Group::new(rows.collect())?)
}

fn turn(p: crossed::Phase) -> Phase {
    Phase::new(p.exponent().into(), 16).expect("positive denominator")
}

/// Extract the action-groupoid projective class of the fractionalisation
/// phases η. The right action is x·g = ρ(g⁻¹)x. This rechecks the cocycle
/// and units. Its independent arrow gauges can forget constraints from U and R.
pub fn symmetry_module(data: &CrossedData) -> Result<Module, Error> {
    let g = group(data)?;
    let f = data.fusion();
    let n = g.order();
    let mut action = Vec::new();
    let mut phases = Vec::new();
    for x in 0..f.charge_count() {
        action.push((0..n).map(|a| f.pull(a, x)).collect());
        for a in 0..n {
            phases.extend((0..n).map(|b| turn(data.eta(x, a, b))));
        }
    }
    Ok(g.action(action)?.module(&g.untwisted()?, phases)?)
}

/// Forget the braiding and action of a layer with one charge per group
/// element. Read the F-symbols in grade order and check the pointed pentagon.
pub fn layer_associator(data: &CrossedData) -> Result<Associator, Error> {
    let group = group(data)?;
    let f = data.fusion();
    let n = group.order();
    if f.charge_count() != n {
        return Err(Error::NotPointedLayer);
    }
    let mut labels = vec![None; n];
    for a in 0..n {
        if labels[f.grade(a)].replace(a).is_some() {
            return Err(Error::NotPointedLayer);
        }
    }
    let labels: Vec<_> = labels.into_iter().flatten().collect();
    let mut phases = Vec::new();
    for &a in &labels {
        for &b in &labels {
            let e = f.channels(a, b)[0];
            for &c in &labels {
                let v = data.f([a, b, c, f.channels(e, c)[0], e, f.channels(b, c)[0]]);
                phases.push(turn(v.phase().ok_or(Error::NotPointedLayer)?));
            }
        }
    }
    Ok(group.associator(phases)?)
}

type Value = Complex<Surd>;

// A bounded crossed F entry is a dyadic sum of z^k, 0 ≤ k < 8.
// Even powers span Q(√2,i), with z² = (1+i)/√2 and z⁶ = (-1+i)/√2.
fn embed(v: Number, index: Move) -> Result<Value, Error> {
    let [a, 0, b, 0, c, 0, d, 0] = v.coefficients() else {
        return Err(Error::OutsideField(index));
    };
    let den = 1i128 << v.shift();
    Ok(Value {
        re: Surd::new(Rational::new(a, den)?, Rational::new(b - d, 2 * den)?),
        im: Surd::new(Rational::new(c, den)?, Rational::new(b + d, 2 * den)?),
    })
}

/// Forget all data except channels and F in the original charge order.
/// Reject entries outside Q(√2,i). The output can be gauge-compared or
/// independently checked using [`FusionSystem::verify`].
pub fn underlying(data: &CrossedData) -> Result<FusionSystem<Value>, Error> {
    let f = data.fusion();
    let names = (0..f.charge_count()).map(|i| i.to_string());
    let ring = Arc::new(FusionRing::new(names, |a, b| f.channels(a, b).to_vec())?);
    let mut entries = Vec::with_capacity(ring.moves().len());
    for &m @ Move { a, b, c, d, e, f } in ring.moves() {
        entries.push(embed(data.f([a, b, c, d, e, f]), m)?);
    }
    Ok(FusionSystem::from_symbols(ring, entries))
}

/// Pull a pointed 3-cocycle back along a checked grading of any
/// multiplicity-free fusion system and multiply each associator block by it.
/// Every phase used must lie in the eighth roots of unity.
pub fn twist(
    system: &FusionSystem<Value>,
    grades: &[usize],
    layer: &Associator,
) -> Result<FusionSystem<Value>, Error> {
    let g = layer.group();
    let n = g.order();
    let ring = system.ring();
    if grades.len() != ring.rank()
        || grades.first() != Some(&0)
        || grades.iter().any(|&a| a >= n)
        || ring
            .vertices()
            .iter()
            .any(|&[a, b, c]| g.product(grades[a], grades[b]) != Some(grades[c]))
    {
        return Err(Error::InvalidGrading);
    }
    let mut entries = Vec::with_capacity(ring.moves().len());
    for (&m, value) in ring.moves().iter().zip(system.symbols()) {
        let i = (grades[m.a] * n + grades[m.b]) * n + grades[m.c];
        let phase = layer.phases()[i];
        let (p, q) = phase.fraction();
        if 8 % q != 0 {
            return Err(Error::NotAnEighthRoot(phase));
        }
        let factor = Number::from(crossed::Phase::new((16 * p / q) as i32));
        entries.push(value.try_mul(&embed(factor, m)?)?);
    }
    Ok(FusionSystem::from_symbols(Arc::clone(ring), entries))
}
