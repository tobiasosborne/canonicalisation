//! Vertex gauge changes, a complete normal form and inequivalence certificates.
//!
//! The declared gauge group consists of one nonzero scalar for each vertex.
//! It acts on every F-symbol by a Laurent monomial. [`GaugeLattice`] brings
//! the integer matrix of exponents to diagonal form by unimodular row and
//! column operations. The pivots use actual F-symbols, so fixing the gauge
//! sets those symbols to one. The remaining rows are gauge-invariant monomials.
//!
//! A pivot of degree `g > 1` records torsion. It can be set to one only when
//! a monomial has a `g`-th root in the scalar field. The six-object toric-code
//! defect ring has one pivot of degree two. Equivalence over Q(√2) is thus
//! finer than equivalence over the complex numbers.

use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;

use super::FusionError;
use super::ring::{FusionRing, Move, Relabelling, Vertex, same_ring};
use super::scalar::{Scalar, ScalarError};
use super::system::FusionSystem;

/// One nonzero scalar for each vertex of a fusion ring.
#[derive(Clone, Debug)]
pub struct Gauge<S> {
    ring: Arc<FusionRing>,
    factors: Vec<S>,
}

impl<S: Scalar> PartialEq for Gauge<S> {
    fn eq(&self, other: &Self) -> bool {
        same_ring(&self.ring, &other.ring) && self.factors == other.factors
    }
}

impl<S: Scalar> Eq for Gauge<S> {}

impl<S: Scalar> Gauge<S> {
    /// Evaluates `factor` at every vertex `[a, b, c]`.
    ///
    /// # Errors
    ///
    /// Every factor must be nonzero.
    pub fn new(
        ring: Arc<FusionRing>,
        factor: impl FnMut(Vertex) -> S,
    ) -> Result<Self, FusionError> {
        let factors: Vec<S> = ring.vertices().iter().copied().map(factor).collect();
        match factors.iter().position(S::is_zero) {
            Some(index) => Err(FusionError::ZeroGauge {
                vertex: ring.vertices()[index],
            }),
            None => Ok(Self { ring, factors }),
        }
    }

    /// Returns the identity gauge change.
    pub fn identity(ring: Arc<FusionRing>) -> Self {
        let factors = vec![S::one(); ring.vertices().len()];
        Self { ring, factors }
    }

    /// Returns the natural isomorphism `Γ^{ab}_c = γ_a γ_b / γ_c`.
    ///
    /// It fixes every F-symbol of every system on the ring.
    ///
    /// # Errors
    ///
    /// Requires one nonzero scalar for each label.
    pub fn natural(ring: Arc<FusionRing>, scalars: &[S]) -> Result<Self, FusionError> {
        if scalars.len() != ring.rank() {
            return Err(FusionError::WrongLength {
                expected: ring.rank(),
                actual: scalars.len(),
            });
        }
        let factors = ring
            .vertices()
            .iter()
            .map(|&[a, b, c]| scalars[a].try_mul(&scalars[b])?.try_div(&scalars[c]))
            .collect::<Result<_, ScalarError>>()?;
        Ok(Self { ring, factors })
    }

    /// Returns the fusion rules.
    pub fn ring(&self) -> &Arc<FusionRing> {
        &self.ring
    }

    /// Returns all factors in the order of [`FusionRing::vertices`].
    pub fn factors(&self) -> &[S] {
        &self.factors
    }

    /// Returns the factor at a vertex, or `None` if it is inadmissible.
    pub fn factor(&self, vertex: Vertex) -> Option<&S> {
        self.ring.vertex_index(vertex).map(|i| &self.factors[i])
    }

    /// Returns the gauge change that applies `self`, then `next`.
    ///
    /// # Errors
    ///
    /// Both gauges must belong to the same fusion ring.
    pub fn then(&self, next: &Self) -> Result<Self, FusionError> {
        if !same_ring(&self.ring, &next.ring) {
            return Err(FusionError::RingMismatch);
        }
        let factors = self
            .factors
            .iter()
            .zip(&next.factors)
            .map(|(x, y)| x.try_mul(y))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            ring: Arc::clone(&self.ring),
            factors,
        })
    }

    /// Returns the inverse gauge change.
    ///
    /// # Errors
    ///
    /// Reports overflow while inverting a factor.
    pub fn inverse(&self) -> Result<Self, FusionError> {
        let factors = self
            .factors
            .iter()
            .map(S::try_inverse)
            .collect::<Result<_, _>>()?;
        Ok(Self {
            ring: Arc::clone(&self.ring),
            factors,
        })
    }
}

/// A Laurent monomial in the F-symbols, with exponents keyed by move index.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Monomial {
    exponents: BTreeMap<usize, i64>,
}

impl Monomial {
    fn symbol(index: usize) -> Self {
        Self {
            exponents: BTreeMap::from([(index, 1)]),
        }
    }

    /// Constructs a monomial from F-symbol coordinates and exponents.
    ///
    /// Repeated coordinates add their exponents.
    ///
    /// # Errors
    ///
    /// Every coordinate must be admissible.
    pub fn new(
        ring: &FusionRing,
        factors: impl IntoIterator<Item = (Move, i64)>,
    ) -> Result<Self, FusionError> {
        let mut monomial = Self::default();
        for (symbol, exponent) in factors {
            let index = ring.move_index(symbol).ok_or(FusionError::Inadmissible)?;
            let inverse = exponent.checked_neg().ok_or(ScalarError::Overflow)?;
            monomial.divide_power(&Self::symbol(index), inverse)?;
        }
        Ok(monomial)
    }

    /// Returns the nonzero exponents. Keys index [`FusionRing::moves`].
    pub fn exponents(&self) -> &BTreeMap<usize, i64> {
        &self.exponents
    }

    /// Divides by the given power of another monomial.
    fn divide_power(&mut self, other: &Self, power: i64) -> Result<(), FusionError> {
        for (&index, &exponent) in &other.exponents {
            let entry = self.exponents.entry(index).or_insert(0);
            *entry = exponent
                .checked_mul(power)
                .and_then(|shift| entry.checked_sub(shift))
                .ok_or(ScalarError::Overflow)?;
            if *entry == 0 {
                self.exponents.remove(&index);
            }
        }
        Ok(())
    }

    /// Returns the exponent of each vertex factor when a gauge acts on this
    /// monomial. All exponents vanish exactly when the monomial is invariant.
    ///
    /// # Errors
    ///
    /// Reports an unknown move index or integer overflow.
    pub fn weight(&self, ring: &FusionRing) -> Result<Vec<i64>, FusionError> {
        let mut weight = vec![0_i64; ring.vertices().len()];
        for (&index, &exponent) in &self.exponents {
            for (vertex, sign) in weights(ring, index)? {
                weight[vertex] = exponent
                    .checked_mul(sign)
                    .and_then(|shift| weight[vertex].checked_add(shift))
                    .ok_or(ScalarError::Overflow)?;
            }
        }
        Ok(weight)
    }

    /// Evaluates the monomial on a system.
    ///
    /// # Errors
    ///
    /// Reports an unknown move index, a negative power of zero or overflow.
    pub fn evaluate<S: Scalar>(&self, system: &FusionSystem<S>) -> Result<S, FusionError> {
        let mut value = S::one();
        for (&index, &exponent) in &self.exponents {
            let symbol = system
                .symbols()
                .get(index)
                .ok_or(FusionError::Inadmissible)?;
            value = value.try_mul(&symbol.try_pow(exponent)?)?;
        }
        Ok(value)
    }
}

/// The signed vertex exponents by which a gauge multiplies one F-symbol.
fn weights(ring: &FusionRing, index: usize) -> Result<[(usize, i64); 4], FusionError> {
    let symbol = ring.moves().get(index).ok_or(FusionError::Inadmissible)?;
    let [ab, ec, bc, af] = symbol.vertices().map(|v| ring.vertex_index(v));
    match (ab, ec, bc, af) {
        (Some(ab), Some(ec), Some(bc), Some(af)) => Ok([(ab, 1), (ec, 1), (bc, -1), (af, -1)]),
        _ => Err(FusionError::Inadmissible),
    }
}

/// A gauge-fixed coordinate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Pivot {
    /// The F-symbol set to one, as an index into [`FusionRing::moves`].
    pub symbol: usize,
    /// The gauge scales [`Self::monomial`] by exactly the `degree`-th powers.
    pub degree: u64,
    /// The F-symbol times powers of earlier pivots.
    pub monomial: Monomial,
    /// The matching column of the unimodular change of gauge coordinates.
    column: usize,
}

/// Diagonal form of the gauge action on the nonzero F-symbols of a system.
///
/// It depends only on the fusion ring and on which F-symbols vanish.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GaugeLattice {
    ring: Arc<FusionRing>,
    support: Vec<bool>,
    pivots: Vec<Pivot>,
    invariants: Vec<Monomial>,
    basis: Vec<Vec<i64>>,
}

impl GaugeLattice {
    /// Diagonalises the gauge action on the nonzero symbols of a system.
    ///
    /// Symbols with a unit leg come first, then smaller matrices, then
    /// lexicographic order. The first symbol of least residual degree becomes
    /// the next pivot.
    ///
    /// # Errors
    ///
    /// Returns [`FusionError::UnsupportedTorsion`] if no single symbol
    /// generates a torsion factor, or reports integer overflow.
    pub fn new<S: Scalar>(system: &FusionSystem<S>) -> Result<Self, FusionError> {
        let ring = &**system.ring();
        let overflow = FusionError::Scalar(ScalarError::Overflow);
        let support: Vec<bool> = system.symbols().iter().map(|s| !s.is_zero()).collect();
        let mut order = Vec::with_capacity(support.len());
        for block in ring.blocks() {
            let unit = block.legs[..3].contains(&0);
            for row in 0..block.dimension() {
                for column in 0..block.dimension() {
                    let entry = block.entry(row, column);
                    if support[entry] {
                        order.push((!unit, block.dimension(), entry));
                    }
                }
            }
        }
        order.sort_unstable();

        let width = ring.vertices().len();
        let mut rows = Vec::with_capacity(order.len());
        for &(_, _, index) in &order {
            let mut exponents = vec![0_i64; width];
            for (vertex, sign) in weights(ring, index)? {
                exponents[vertex] += sign;
            }
            rows.push(Row {
                symbol: index,
                exponents,
                monomial: Monomial::symbol(index),
            });
        }

        let mut basis: Vec<Vec<i64>> = (0..width)
            .map(|row| (0..width).map(|c| i64::from(row == c)).collect())
            .collect();
        let mut pivots: Vec<Pivot> = Vec::new();
        while let Some((position, degree)) = least_degree(&rows) {
            // Euclid's algorithm on columns leaves one positive entry in the row.
            let column = loop {
                let row = &rows[position].exponents;
                let nonzero = (0..width).filter(|&c| row[c] != 0);
                let Some(pivot) = nonzero.clone().min_by_key(|&c| row[c].unsigned_abs()) else {
                    unreachable!("a pivot row has a nonzero exponent");
                };
                let quotients: Vec<(usize, i64)> = nonzero
                    .filter(|&c| c != pivot)
                    .map(|c| Some((c, row[c].checked_div_euclid(row[pivot])?)))
                    .collect::<Option<_>>()
                    .ok_or_else(|| overflow.clone())?;
                if quotients.is_empty() {
                    break pivot;
                }
                let matrix = rows.iter_mut().map(|row| &mut row.exponents);
                for exponents in matrix.chain(&mut basis) {
                    for &(c, quotient) in &quotients {
                        exponents[c] = quotient
                            .checked_mul(exponents[pivot])
                            .and_then(|shift| exponents[c].checked_sub(shift))
                            .ok_or(ScalarError::Overflow)?;
                    }
                }
            };
            let mut row = rows.remove(position);
            if row.exponents[column] < 0 {
                let matrix = rows.iter_mut().map(|row| &mut row.exponents);
                for exponents in matrix.chain(&mut basis).chain([&mut row.exponents]) {
                    exponents[column] = exponents[column]
                        .checked_neg()
                        .ok_or_else(|| overflow.clone())?;
                }
            }
            // Positive, so the divisions below cannot overflow.
            let divisor = row.exponents[column];
            debug_assert_eq!(divisor.unsigned_abs(), degree);
            for other in &mut rows {
                if other.exponents[column] % divisor != 0 {
                    return Err(FusionError::UnsupportedTorsion { degree });
                }
                let quotient = other.exponents[column] / divisor;
                if quotient != 0 {
                    other.monomial.divide_power(&row.monomial, quotient)?;
                    other.exponents[column] = 0;
                }
            }
            pivots.push(Pivot {
                symbol: row.symbol,
                degree,
                monomial: row.monomial,
                column,
            });
        }
        Ok(Self {
            ring: Arc::clone(system.ring()),
            support,
            pivots,
            invariants: rows.into_iter().map(|row| row.monomial).collect(),
            basis,
        })
    }

    /// Returns the fusion rules.
    pub fn ring(&self) -> &Arc<FusionRing> {
        &self.ring
    }

    /// Returns the gauge-fixed coordinates in elimination order.
    pub fn pivots(&self) -> &[Pivot] {
        &self.pivots
    }

    /// Returns a basis of the gauge-invariant Laurent monomials.
    pub fn invariants(&self) -> &[Monomial] {
        &self.invariants
    }

    /// Returns the dimension of the gauge torus acting effectively.
    pub fn rank(&self) -> usize {
        self.pivots.len()
    }

    /// Returns the dimension of the stabiliser of the F-symbols.
    pub fn stabiliser_rank(&self) -> usize {
        self.basis.len() - self.pivots.len()
    }

    /// Returns the pivot degrees above one.
    pub fn torsion(&self) -> Vec<u64> {
        self.pivots
            .iter()
            .map(|pivot| pivot.degree)
            .filter(|&degree| degree > 1)
            .collect()
    }

    /// Returns one sign gauge for each pivot of even degree.
    ///
    /// Each fixes every F-symbol. Together with the connected stabiliser they
    /// generate all stabilising gauges when every degree is at most two.
    pub fn sign_stabilisers<S: Scalar>(&self) -> Vec<Gauge<S>> {
        self.pivots
            .iter()
            .filter(|pivot| pivot.degree % 2 == 0)
            .map(|pivot| Gauge {
                ring: Arc::clone(&self.ring),
                factors: self
                    .basis
                    .iter()
                    .map(|row| {
                        if row[pivot.column] % 2 == 0 {
                            S::one()
                        } else {
                            S::one().negated()
                        }
                    })
                    .collect(),
            })
            .collect()
    }

    /// Converts one scalar for each pivot into vertex factors.
    fn gauge<S: Scalar>(&self, scalars: &[S]) -> Result<Gauge<S>, FusionError> {
        let factors = self
            .basis
            .iter()
            .map(|row| {
                let mut factor = S::one();
                for (pivot, scalar) in self.pivots.iter().zip(scalars) {
                    if row[pivot.column] != 0 {
                        factor = factor.try_mul(&scalar.try_pow(row[pivot.column])?)?;
                    }
                }
                Ok(factor)
            })
            .collect::<Result<_, ScalarError>>()?;
        Ok(Gauge {
            ring: Arc::clone(&self.ring),
            factors,
        })
    }
}

/// An unprocessed F-symbol row, its residual exponents and its monomial.
struct Row {
    symbol: usize,
    exponents: Vec<i64>,
    monomial: Monomial,
}

/// Returns the first nonzero row of least gcd and that gcd.
fn least_degree(rows: &[Row]) -> Option<(usize, u64)> {
    let mut best: Option<(usize, u64)> = None;
    for (position, row) in rows.iter().enumerate() {
        let degree = row.exponents.iter().fold(0_u64, |mut a, &exponent| {
            let mut b = exponent.unsigned_abs();
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        });
        if degree != 0 && best.is_none_or(|(_, least)| degree < least) {
            best = Some((position, degree));
            if degree == 1 {
                break;
            }
        }
    }
    best
}

/// The root of `value` of the given degree, or `None` if the field has none.
fn root<S: Scalar>(value: &S, degree: u64) -> Result<Option<S>, FusionError> {
    if value.is_one() {
        return Ok(Some(S::one()));
    }
    match degree {
        1 => Ok(Some(value.clone())),
        2 => Ok(value.square_root()?),
        _ => Err(FusionError::UnsupportedTorsion { degree }),
    }
}

/// A gauge normal form together with the gauge change that reaches it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Canonical<S: Scalar> {
    /// The unique representative whose pivot symbols all equal one.
    pub system: FusionSystem<S>,
    /// A gauge taking the input to [`Self::system`].
    pub gauge: Gauge<S>,
}

/// A checkable reason why two systems lie in different gauge orbits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Separation<S> {
    /// One system vanishes at this F-symbol and the other does not.
    Support {
        /// Index into [`FusionRing::moves`].
        symbol: usize,
    },
    /// A gauge-invariant monomial takes two values.
    Invariant {
        /// The invariant.
        monomial: Monomial,
        /// Its value on the first system.
        left: S,
        /// Its value on the second system.
        right: S,
    },
    /// Every gauge rescales this monomial by a square, but the ratio of the
    /// second value to the first has no square root in the field.
    SquareClass {
        /// The monomial.
        monomial: Monomial,
        /// The ratio without a square root.
        ratio: S,
    },
}

/// The answer to a gauge equivalence question, with a witness either way.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Equivalence<S: Scalar> {
    /// This gauge takes the first system to the second.
    Equivalent(Gauge<S>),
    /// No gauge over the scalar field relates the systems.
    Distinct(Separation<S>),
}

impl<S: Scalar> Equivalence<S> {
    /// Returns whether a gauge change relates the systems.
    pub fn is_equivalent(&self) -> bool {
        matches!(self, Self::Equivalent(_))
    }
}

/// The answer to an equivalence question allowing declared relabellings.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RelabelledEquivalence<S: Scalar> {
    /// Relabelling the first system and then applying the gauge gives the second.
    Equivalent {
        /// Position in the declared list.
        relabelling: usize,
        /// The gauge change after relabelling.
        gauge: Gauge<S>,
    },
    /// One separation for each declared relabelling, in order.
    Distinct(Vec<Separation<S>>),
}

impl<S: Scalar> FusionSystem<S> {
    /// Applies a gauge change to every F-symbol.
    ///
    /// # Errors
    ///
    /// The gauge must belong to the same fusion ring.
    pub fn transform(&self, gauge: &Gauge<S>) -> Result<Self, FusionError> {
        if !same_ring(self.ring(), &gauge.ring) {
            return Err(FusionError::RingMismatch);
        }
        let mut symbols = Vec::with_capacity(self.symbols().len());
        for (index, value) in self.symbols().iter().enumerate() {
            let [ab, ec, bc, af] =
                weights(self.ring(), index)?.map(|(vertex, _)| &gauge.factors[vertex]);
            let source = ab.try_mul(ec)?;
            let target = bc.try_mul(af)?;
            symbols.push(value.try_mul(&source.try_div(&target)?)?);
        }
        Ok(Self::from_symbols(Arc::clone(self.ring()), symbols))
    }

    /// Finds the unique gauge representative whose pivot symbols equal one.
    ///
    /// Two systems on which this succeeds are gauge equivalent over the scalar
    /// field if and only if their normal forms are equal. The argument does
    /// not use the pentagon.
    ///
    /// # Errors
    ///
    /// Returns [`FusionError::MissingSquareRoot`] if the gauge orbit contains
    /// no such representative over this field. [`Self::equivalence`] still
    /// decides equivalence in that case.
    pub fn canonicalise(&self) -> Result<Canonical<S>, FusionError> {
        let lattice = GaugeLattice::new(self)?;
        let mut scalars = Vec::with_capacity(lattice.rank());
        for pivot in lattice.pivots() {
            let target = pivot.monomial.evaluate(self)?.try_inverse()?;
            let scalar =
                root(&target, pivot.degree)?.ok_or_else(|| FusionError::MissingSquareRoot {
                    value: target.to_string(),
                })?;
            scalars.push(scalar);
        }
        let gauge = lattice.gauge(&scalars)?;
        let system = self.transform(&gauge)?;
        Ok(Canonical { system, gauge })
    }

    /// Decides gauge equivalence over the scalar field.
    ///
    /// Either answer carries a witness. Check a gauge with [`Self::transform`]
    /// and an invariant with [`Monomial::weight`] and [`Monomial::evaluate`].
    ///
    /// # Errors
    ///
    /// Both systems must share a fusion ring. Overflow or unsupported torsion
    /// makes the answer inconclusive.
    pub fn equivalence(&self, other: &Self) -> Result<Equivalence<S>, FusionError> {
        if !same_ring(self.ring(), other.ring()) {
            return Err(FusionError::RingMismatch);
        }
        let lattice = GaugeLattice::new(self)?;
        let vanishing = other.symbols().iter().map(S::is_zero);
        if let Some(symbol) = vanishing
            .zip(&lattice.support)
            .position(|(zero, &nonzero)| zero == nonzero)
        {
            return Ok(Equivalence::Distinct(Separation::Support { symbol }));
        }
        for monomial in lattice.invariants() {
            let left = monomial.evaluate(self)?;
            let right = monomial.evaluate(other)?;
            if left != right {
                return Ok(Equivalence::Distinct(Separation::Invariant {
                    monomial: monomial.clone(),
                    left,
                    right,
                }));
            }
        }
        let mut scalars = Vec::with_capacity(lattice.rank());
        for pivot in lattice.pivots() {
            let left = pivot.monomial.evaluate(self)?;
            let ratio = pivot.monomial.evaluate(other)?.try_div(&left)?;
            match root(&ratio, pivot.degree)? {
                Some(scalar) => scalars.push(scalar),
                None => {
                    return Ok(Equivalence::Distinct(Separation::SquareClass {
                        monomial: pivot.monomial.clone(),
                        ratio,
                    }));
                }
            }
        }
        let gauge = lattice.gauge(&scalars)?;
        assert!(
            self.transform(&gauge)? == *other,
            "equal invariants must determine the gauge orbit"
        );
        Ok(Equivalence::Equivalent(gauge))
    }

    /// Decides equivalence up to a declared list of relabellings.
    ///
    /// The first relabelling in the list that works is returned.
    ///
    /// # Errors
    ///
    /// Requires valid relabellings and the conditions of [`Self::equivalence`].
    pub fn equivalence_up_to(
        &self,
        other: &Self,
        relabellings: &[Relabelling],
    ) -> Result<RelabelledEquivalence<S>, FusionError> {
        let mut separations = Vec::with_capacity(relabellings.len());
        for (relabelling, image) in relabellings.iter().enumerate() {
            match self.relabel(image)?.equivalence(other)? {
                Equivalence::Equivalent(gauge) => {
                    return Ok(RelabelledEquivalence::Equivalent { relabelling, gauge });
                }
                Equivalence::Distinct(separation) => separations.push(separation),
            }
        }
        Ok(RelabelledEquivalence::Distinct(separations))
    }
}

impl<S: Scalar> fmt::Display for Equivalence<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Equivalent(_) => f.write_str("equivalent"),
            Self::Distinct(Separation::Support { symbol }) => {
                write!(f, "distinct supports at symbol {symbol}")
            }
            Self::Distinct(Separation::Invariant { left, right, .. }) => {
                write!(f, "distinct, with invariant {left} against {right}")
            }
            Self::Distinct(Separation::SquareClass { ratio, .. }) => {
                write!(f, "distinct, since {ratio} is not a square")
            }
        }
    }
}

impl<S: Scalar> Canonical<S> {
    /// Check reachability and the pivot convention. This reconstructs the
    /// integer pivots from the input support without solving for any roots.
    pub fn verify(&self, input: &FusionSystem<S>) -> Result<bool, FusionError> {
        if !same_ring(input.ring(), self.gauge.ring())
            || input.transform(&self.gauge)? != self.system
        {
            return Ok(false);
        }
        let lattice = GaugeLattice::new(input)?;
        Ok(lattice
            .pivots()
            .iter()
            .all(|p| self.system.symbols()[p.symbol].is_one()))
    }
}

impl<S: Scalar> Separation<S> {
    /// Check a negative witness on the two original F tables. No lattice
    /// construction or gauge search is used. A monomial must live on common
    /// nonzero support. Evidence for different supports can name a single entry.
    pub fn verify(&self, a: &FusionSystem<S>, b: &FusionSystem<S>) -> Result<bool, FusionError> {
        if !same_ring(a.ring(), b.ring()) {
            return Err(FusionError::RingMismatch);
        }
        let m = match self {
            Self::Support { symbol } => {
                return Ok(a
                    .symbols()
                    .get(*symbol)
                    .is_some_and(|x| x.is_zero() != b.symbols()[*symbol].is_zero()));
            }
            Self::Invariant { monomial, .. } | Self::SquareClass { monomial, .. } => monomial,
        };
        if !m.exponents().keys().all(|&i| {
            a.symbols()
                .get(i)
                .is_some_and(|x| !x.is_zero() && !b.symbols()[i].is_zero())
        }) {
            return Ok(false);
        }
        let weight = m.weight(a.ring())?;
        match self {
            Self::Invariant { left, right, .. } => Ok(left != right
                && weight.iter().all(|&w| w == 0)
                && &m.evaluate(a)? == left
                && &m.evaluate(b)? == right),
            Self::SquareClass { ratio, .. } => Ok(weight.iter().all(|&w| w % 2 == 0)
                && &m.evaluate(b)?.try_div(&m.evaluate(a)?)? == ratio
                && ratio.square_root()?.is_none()),
            Self::Support { .. } => unreachable!("support checked before monomials"),
        }
    }
}

impl<S: Scalar> Equivalence<S> {
    /// Replay either answer directly on the original data. In particular,
    /// a distinct result cannot pass just by naming a different value.
    pub fn verify(&self, a: &FusionSystem<S>, b: &FusionSystem<S>) -> Result<bool, FusionError> {
        if !same_ring(a.ring(), b.ring()) {
            return Err(FusionError::RingMismatch);
        }
        match self {
            Self::Equivalent(g) => Ok(same_ring(a.ring(), g.ring()) && &a.transform(g)? == b),
            Self::Distinct(proof) => proof.verify(a, b),
        }
    }
}

impl<S: Scalar> RelabelledEquivalence<S> {
    /// A positive result needs one declared relabelling. A negative result
    /// needs a valid separation for every declared relabelling in order.
    pub fn verify(
        &self,
        a: &FusionSystem<S>,
        b: &FusionSystem<S>,
        names: &[Relabelling],
    ) -> Result<bool, FusionError> {
        if !same_ring(a.ring(), b.ring()) {
            return Err(FusionError::RingMismatch);
        }
        match self {
            Self::Equivalent { relabelling, gauge } => {
                let Some(image) = names.get(*relabelling) else {
                    return Ok(false);
                };
                Ok(same_ring(a.ring(), gauge.ring()) && &a.relabel(image)?.transform(gauge)? == b)
            }
            Self::Distinct(proofs) => {
                if proofs.len() != names.len() {
                    return Ok(false);
                }
                for (proof, image) in proofs.iter().zip(names) {
                    if !proof.verify(&a.relabel(image)?, b)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }
}
