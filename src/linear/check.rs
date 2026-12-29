//! A checker for quotients that shares no elimination code with the solver.
//!
//! It needs the caller's equations and the certificate. Trust rests on this
//! file, on the arithmetic of [`Integer`] and [`Rational`]
//! and on the storage of [`System`]. The argument is in
//! [the proof](../../docs/proofs/linear-native.md).

use super::system::{Row, check_columns, clear_denominators};
use super::{Integer, Rational, System, Vector};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::fmt;

/// The statement that a column equals a combination of smaller columns.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Rule {
    /// The eliminated column.
    pub column: usize,
    /// Its value in terms of columns that are still free.
    pub value: Vector,
}

/// Evidence for the quotient after every stage of a [`System`].
///
/// The rules show that the free columns are independent in the quotient. The
/// pivots show that there are enough independent equations for all rules.
/// See [`verify`] for the exact conditions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Certificate {
    /// The rules that each stage adds, by ascending column.
    pub stages: Vec<Vec<Rule>>,
    /// The modulus for the independence check, at least 2 and below `2^31`.
    pub modulus: u32,
    /// Independent equations as pairs `(row, column)` in elimination order.
    ///
    /// Each stage has as many pivots as rules, all in rows of that stage.
    pub pivots: Vec<(usize, usize)>,
}

impl Certificate {
    /// A certificate without stages.
    pub(super) fn empty() -> Self {
        Self {
            stages: Vec::new(),
            modulus: i32::MAX as u32,
            pivots: Vec::new(),
        }
    }
}

/// The first condition of [`verify`] that a certificate violates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rejection {
    /// The certificate describes another number of stages.
    Stages {
        /// Stages of the system.
        expected: usize,
        /// Stages of the certificate.
        actual: usize,
    },
    /// A rule is out of order, repeats a column or has an illegal term.
    Rule {
        /// Zero-based stage of the rule.
        stage: usize,
        /// Column that the rule eliminates.
        column: usize,
    },
    /// The number of pivots differs from the number of rules.
    Pivots {
        /// Number of rules.
        expected: usize,
        /// Number of pivots.
        actual: usize,
    },
    /// The modulus is outside `2..2^31`.
    Modulus(u32),
    /// An equation has an entry outside the columns.
    Column {
        /// Index of the equation.
        row: usize,
        /// Offending column.
        column: usize,
    },
    /// A compact proof refers to a row that does not exist.
    Row {
        /// Offending row.
        row: usize,
        /// Number of rows.
        rows: usize,
    },
    /// The rules do not reduce an equation to zero.
    Equation {
        /// Index of the equation.
        row: usize,
    },
    /// A pivot row is repeated or belongs to another stage, or its entry in
    /// the pivot column is not a unit after elimination.
    Pivot {
        /// Zero-based position in the list of pivots.
        position: usize,
    },
}

impl fmt::Display for Rejection {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Stages { expected, actual } => {
                write!(out, "certificate has {actual} stages, expected {expected}")
            }
            Self::Rule { stage, column } => {
                write!(out, "malformed rule for column {column} in stage {stage}")
            }
            Self::Pivots { expected, actual } => {
                write!(out, "certificate has {actual} pivots, expected {expected}")
            }
            Self::Modulus(modulus) => write!(out, "modulus {modulus} is outside 2..2^31"),
            Self::Column { row, column } => {
                write!(out, "equation {row} has the invalid column {column}")
            }
            Self::Row { row, rows } => write!(out, "row {row} is outside 0..{rows}"),
            Self::Equation { row } => write!(out, "equation {row} does not reduce to zero"),
            Self::Pivot { position } => write!(out, "pivot {position} is not independent"),
        }
    }
}

impl std::error::Error for Rejection {}

/// Checks a certificate against the equations it is about.
///
/// The conditions, for every stage `k`, are as follows.
///
/// 1. Each rule rewrites its column in smaller columns that no rule of the
///    stages up to `k` eliminates. No column has two rules.
/// 2. The rules of the stages up to `k` reduce every equation of stage `k`
///    to zero.
/// 3. Stage `k` has as many pivots as rules, in distinct equations of that
///    stage. Elimination modulo `modulus`, in the given order, finds a unit
///    at every pivot.
///
/// Then the equations up to stage `k` span exactly the vectors that these
/// rules reduce to zero, and the remaining columns are a basis of the
/// quotient. The returned ranks count the independent equations up to each
/// stage.
///
/// # Errors
///
/// Returns a violated condition.
pub fn verify(system: &System, certificate: &Certificate) -> Result<Vec<usize>, Rejection> {
    let stages = system.stages();
    if stages.len() != certificate.stages.len() {
        return Err(Rejection::Stages {
            expected: stages.len(),
            actual: certificate.stages.len(),
        });
    }
    let mut checker = Checker::new(system.columns(), certificate)?;
    for rows in stages {
        for row in rows {
            checker.view(system.view(row))?;
        }
        checker.end_stage()?;
    }
    checker.finish()
}

/// The checks of [`verify`] for equations that arrive one at a time.
///
/// Only the rules, the pivot rows of the current stage and their eliminated
/// forms are kept in memory. Nothing is verified before [`finish`](Self::finish)
/// succeeds.
///
/// ```
/// use canonicalisation::linear::{Checker, System, Vector};
///
/// let rows = [[(0, 1), (2, 1)], [(1, 1), (2, 1)], [(0, 1), (1, -1)]].map(Vector::new);
/// let mut system = System::new(3);
/// for row in &rows {
///     system.push(row)?;
/// }
/// let quotient = system.solve();
///
/// let mut checker = Checker::new(3, quotient.certificate())?;
/// for row in &rows {
///     checker.row(row)?;
/// }
/// checker.end_stage()?;
/// assert_eq!(checker.finish()?, [2]);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct Checker<'a> {
    certificate: &'a Certificate,
    kernel: Kernel,
    elimination: Elimination,
    // Pivot rows of the current stage that have not arrived.
    wanted: HashMap<usize, usize>,
    held: Vec<Option<Vec<(usize, u32)>>>,
    row: usize,
    ranks: Vec<usize>,
}

const NONE: u32 = u32::MAX;

/// A rule `column = values / denominator`.
struct Cleared {
    stage: usize,
    columns: Vec<u32>,
    values: Vec<Integer>,
    denominator: Integer,
}

/// Well-formed rules, which define a projection to the free columns.
pub(super) struct Kernel {
    // Column to index in `rules`, or NONE.
    lookup: Vec<u32>,
    rules: Vec<Cleared>,
    small: Fold<i128>,
    // Allocated when a value leaves 128 bits.
    large: Option<Fold<Integer>>,
}

impl Kernel {
    pub(super) fn new(columns: usize, stages: &[Vec<Rule>]) -> Result<Self, Rejection> {
        let mut lookup = vec![NONE; columns];
        let mut rules = Vec::new();
        for (stage, list) in stages.iter().enumerate() {
            let mut previous = None;
            for rule in list {
                let bad = Rejection::Rule {
                    stage,
                    column: rule.column,
                };
                let slot = lookup.get_mut(rule.column).ok_or(bad.clone())?;
                let smaller = |term: (usize, &_)| term.0 < rule.column;
                if *slot != NONE
                    || previous >= Some(rule.column)
                    || !rule.value.leading().is_none_or(smaller)
                {
                    return Err(bad);
                }
                previous = Some(rule.column);
                *slot = rules.len() as u32;
                let (values, denominator) = clear_denominators(&rule.value);
                rules.push(Cleared {
                    stage,
                    columns: rule.value.terms().iter().map(|t| t.0 as u32).collect(),
                    values,
                    denominator,
                });
            }
            // Targets are free after this stage, hence after all earlier ones.
            for rule in list {
                if rule.value.terms().iter().any(|t| lookup[t.0] != NONE) {
                    return Err(Rejection::Rule {
                        stage,
                        column: rule.column,
                    });
                }
            }
        }
        Ok(Self {
            lookup,
            rules,
            small: Fold::new(columns),
            large: None,
        })
    }

    /// Whether the rules of the stages up to `stage` reduce a row to zero.
    pub(super) fn vanishes(&mut self, row: Row<'_>, stage: usize) -> bool {
        let active = |c: usize| {
            self.rules
                .get(self.lookup[c] as usize)
                .filter(|rule| rule.stage <= stage)
        };
        // A nonzero factor does not matter, so denominators are dropped.
        self.small.vanishes(row, active).unwrap_or_else(|| {
            let columns = self.lookup.len();
            let large = self.large.get_or_insert_with(|| Fold::new(columns));
            large.vanishes(row, active).unwrap_or(false)
        })
    }
}

impl<'a> Checker<'a> {
    /// Checks the shape of a certificate for equations on `0..columns`.
    ///
    /// # Errors
    ///
    /// Rejects malformed rules, a wrong number of pivots and a bad modulus.
    pub fn new(columns: usize, certificate: &'a Certificate) -> Result<Self, Rejection> {
        let kernel = Kernel::new(columns, &certificate.stages)?;
        if certificate.pivots.len() != kernel.rules.len() {
            return Err(Rejection::Pivots {
                expected: kernel.rules.len(),
                actual: certificate.pivots.len(),
            });
        }
        let modulus = certificate.modulus;
        if !(2..1 << 31).contains(&modulus) {
            return Err(Rejection::Modulus(modulus));
        }
        let mut checker = Self {
            certificate,
            kernel,
            elimination: Elimination::new(columns, modulus, &certificate.pivots)?,
            wanted: HashMap::new(),
            held: Vec::new(),
            row: 0,
            ranks: Vec::new(),
        };
        checker.start_stage()?;
        Ok(checker)
    }

    /// Checks the next equation of the current stage.
    ///
    /// # Errors
    ///
    /// Rejects an equation that the rules do not reduce to zero.
    pub fn row(&mut self, equation: &Vector) -> Result<(), Rejection> {
        let bound = self.kernel.lookup.len();
        if let Err(super::Error::Column { column, .. }) = check_columns(equation, bound) {
            return Err(Rejection::Column {
                row: self.row,
                column,
            });
        }
        let columns: Vec<u32> = equation.terms().iter().map(|t| t.0 as u32).collect();
        let (values, denominator) = clear_denominators(equation);
        self.view(Row {
            columns: &columns,
            values: &values,
            denominator: &denominator,
        })
    }

    fn view(&mut self, row: Row<'_>) -> Result<(), Rejection> {
        if !self.kernel.vanishes(row, self.ranks.len()) {
            return Err(Rejection::Equation { row: self.row });
        }
        if let Some(position) = self.wanted.remove(&self.row) {
            self.held[position] = Some(self.elimination.prepare(row));
        }
        self.row += 1;
        Ok(())
    }

    /// Ends a stage and checks that its pivots are independent.
    ///
    /// # Errors
    ///
    /// Rejects a pivot without a unit or with a row of another stage.
    pub fn end_stage(&mut self) -> Result<(), Rejection> {
        for held in std::mem::take(&mut self.held) {
            let position = self.elimination.rows.len();
            let unit = held.is_some_and(|row| self.elimination.insert(row));
            if !unit {
                return Err(Rejection::Pivot { position });
            }
        }
        self.ranks.push(self.elimination.rows.len());
        self.start_stage()
    }

    fn start_stage(&mut self) -> Result<(), Rejection> {
        let stage = self.certificate.stages.get(self.ranks.len());
        let start = self.elimination.rows.len();
        self.held = vec![None; stage.map_or(0, Vec::len)];
        self.wanted.clear();
        for i in 0..self.held.len() {
            let position = start + i;
            let row = self.certificate.pivots[position].0;
            if self.wanted.insert(row, i).is_some() {
                return Err(Rejection::Pivot { position });
            }
        }
        Ok(())
    }

    /// Accepts if all stages have ended and returns the rank after each.
    ///
    /// # Errors
    ///
    /// Rejects missing or additional stages, and equations after the last.
    pub fn finish(self) -> Result<Vec<usize>, Rejection> {
        let (expected, actual) = (self.ranks.len(), self.certificate.stages.len());
        if expected != actual {
            return Err(Rejection::Stages { expected, actual });
        }
        Ok(self.ranks)
    }
}

/// Whether two vectors agree modulo the equations, with evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Comparison {
    /// The difference is this combination of equations, indexed by row.
    Equal(Vector),
    /// This functional, indexed by column, vanishes on every equation and is
    /// one on the difference.
    Different(Vector),
}

impl Comparison {
    /// Checks the evidence for `left` and `right`.
    ///
    /// This uses nothing but the equations and exact arithmetic. A quotient
    /// or a certificate is not needed.
    pub fn check(&self, system: &System, left: &Vector, right: &Vector) -> bool {
        let difference = left - right;
        match self {
            Self::Equal(combination) => system.combine(combination).as_ref() == Ok(&difference),
            Self::Different(functional) => {
                check_columns(functional, system.columns()).is_ok()
                    && check_columns(&difference, system.columns()).is_ok()
                    && (0..system.rows()).all(|row| vanishes_on(functional, system.view(row)))
                    && functional.dot(&difference).is_one()
            }
        }
    }
}

fn vanishes_on(functional: &Vector, row: Row<'_>) -> bool {
    let mut sum = Rational::ZERO;
    for (column, value) in row.terms() {
        let factor = functional.coefficient(column);
        if !factor.is_zero() {
            sum += &(factor * &value.clone().into());
        }
    }
    sum.is_zero()
}

/// Exact numbers with a possible size limit.
trait Number: Clone {
    const ZERO: Self;
    const ONE: Self;
    fn is_zero(&self) -> bool;
    /// `None` signals an overflow here and below.
    fn add_product(&mut self, factor: &Self, value: &Integer) -> Option<()>;
    fn scale(&mut self, factor: &Integer) -> Option<()>;
    /// Returns `(self / g, denominator / g)` for the common divisor `g`.
    fn reduce(&self, denominator: &Integer) -> Option<(Self, Integer)>;
}

impl Number for i128 {
    const ZERO: Self = 0;
    const ONE: Self = 1;

    fn is_zero(&self) -> bool {
        *self == 0
    }

    fn add_product(&mut self, factor: &Self, value: &Integer) -> Option<()> {
        let product = factor.checked_mul(value.to_i64()?.into())?;
        *self = self.checked_add(product)?;
        Some(())
    }

    fn scale(&mut self, factor: &Integer) -> Option<()> {
        *self = self.checked_mul(factor.to_i64()?.into())?;
        Some(())
    }

    fn reduce(&self, denominator: &Integer) -> Option<(Self, Integer)> {
        let modulus = i128::from(denominator.to_i64()?);
        let rest = Integer::from(*self % modulus);
        let common = rest.gcd(denominator);
        let factor = *self / i128::from(common.to_i64()?);
        Some((factor, denominator.div_rem(&common).0))
    }
}

impl Number for Integer {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;

    fn is_zero(&self) -> bool {
        self.is_zero()
    }

    fn add_product(&mut self, factor: &Self, value: &Integer) -> Option<()> {
        self.add_product(factor, value);
        Some(())
    }

    fn scale(&mut self, factor: &Integer) -> Option<()> {
        *self *= factor;
        Some(())
    }

    fn reduce(&self, denominator: &Integer) -> Option<(Self, Integer)> {
        let common = self.gcd(denominator);
        Some((self.div_rem(&common).0, denominator.div_rem(&common).0))
    }
}

/// Applies rules to an equation, up to a nonzero factor.
struct Fold<T> {
    entries: Vec<T>,
    seen: Vec<bool>,
    support: Vec<u32>,
    // Eliminated columns that remain to be rewritten.
    pending: BinaryHeap<u32>,
}

impl<T: Number> Fold<T> {
    fn new(columns: usize) -> Self {
        Self {
            entries: vec![T::ZERO; columns],
            seen: vec![false; columns],
            support: Vec::new(),
            pending: BinaryHeap::new(),
        }
    }

    /// Whether the rules reduce the row to zero, or `None` on overflow.
    fn vanishes<'r>(
        &mut self,
        row: Row<'_>,
        rule: impl Fn(usize) -> Option<&'r Cleared>,
    ) -> Option<bool> {
        let result = self.reduce(row, rule);
        self.pending.clear();
        let mut zero = true;
        for c in self.support.drain(..) {
            let entry = std::mem::replace(&mut self.entries[c as usize], T::ZERO);
            zero &= entry.is_zero();
            self.seen[c as usize] = false;
        }
        result.map(|()| zero)
    }

    fn reduce<'r>(
        &mut self,
        row: Row<'_>,
        rule: impl Fn(usize) -> Option<&'r Cleared>,
    ) -> Option<()> {
        self.add(&T::ONE, row.columns, row.values, &rule)?;
        // Every rule leads to smaller columns, so none returns after its turn.
        while let Some(c) = self.pending.pop() {
            let entry = std::mem::replace(&mut self.entries[c as usize], T::ZERO);
            if entry.is_zero() {
                continue;
            }
            let rule_data = rule(c as usize)?;
            let mut factor = entry;
            if !rule_data.denominator.is_one() {
                let (reduced, scale) = factor.reduce(&rule_data.denominator)?;
                factor = reduced;
                if !scale.is_one() {
                    for &s in &self.support {
                        self.entries[s as usize].scale(&scale)?;
                    }
                }
            }
            self.add(&factor, &rule_data.columns, &rule_data.values, &rule)?;
        }
        Some(())
    }

    fn add<'r>(
        &mut self,
        factor: &T,
        columns: &[u32],
        values: &[Integer],
        rule: &impl Fn(usize) -> Option<&'r Cleared>,
    ) -> Option<()> {
        for (&c, value) in columns.iter().zip(values) {
            let index = c as usize;
            if !self.seen[index] {
                self.seen[index] = true;
                self.support.push(c);
                if rule(index).is_some() {
                    self.pending.push(c);
                }
            }
            self.entries[index].add_product(factor, value)?;
        }
        Some(())
    }
}

/// Elimination modulo a small number, restricted to the pivot columns.
///
/// Columns are replaced by their position in the pivot order. Row `i` is
/// stored with a one at position `i` and its later entries.
struct Elimination {
    modulus: u64,
    // Column to position, or NONE.
    positions: Vec<u32>,
    rows: Vec<Vec<(u32, u32)>>,
    entries: Vec<u64>,
    seen: Vec<bool>,
}

impl Elimination {
    fn new(columns: usize, modulus: u32, pivots: &[(usize, usize)]) -> Result<Self, Rejection> {
        let mut positions = vec![NONE; columns];
        for (position, &(_, column)) in pivots.iter().enumerate() {
            // A second pivot in a column could never find a unit.
            match positions.get_mut(column) {
                Some(slot) if *slot == NONE => *slot = position as u32,
                _ => return Err(Rejection::Pivot { position }),
            }
        }
        Ok(Self {
            modulus: modulus.into(),
            positions,
            rows: Vec::with_capacity(pivots.len()),
            entries: vec![0; pivots.len()],
            seen: vec![false; pivots.len()],
        })
    }

    /// Residues of an integral multiple of an equation, by pivot position.
    fn prepare(&self, row: Row<'_>) -> Vec<(usize, u32)> {
        row.terms()
            .filter(|&(c, _)| self.positions[c] != NONE)
            .map(|(c, v)| (self.positions[c] as usize, v.residue(self.modulus) as u32))
            .collect()
    }

    /// Eliminates the earlier pivots. Accepts a unit at the next position.
    fn insert(&mut self, row: Vec<(usize, u32)>) -> bool {
        // Lazy reduction. Entries stay below the square of the modulus.
        let square = self.modulus * self.modulus;
        let next = self.rows.len();
        let mut support = Vec::with_capacity(row.len());
        let mut pending = BinaryHeap::new();
        for (p, value) in row {
            self.entries[p] = value.into();
            self.seen[p] = true;
            support.push(p);
            if p < next {
                pending.push(Reverse(p));
            }
        }
        while let Some(Reverse(p)) = pending.pop() {
            let entry = std::mem::take(&mut self.entries[p]) % self.modulus;
            if entry == 0 {
                continue;
            }
            let factor = self.modulus - entry;
            for &(q, value) in &self.rows[p] {
                let q = q as usize;
                if !self.seen[q] {
                    self.seen[q] = true;
                    support.push(q);
                    if q < next {
                        pending.push(Reverse(q));
                    }
                }
                let sum = self.entries[q] + factor * u64::from(value);
                self.entries[q] = if sum >= square { sum - square } else { sum };
            }
        }
        let inverse = inverse(self.entries[next] % self.modulus, self.modulus);
        let mut stored = Vec::new();
        for p in support {
            self.seen[p] = false;
            let entry = std::mem::take(&mut self.entries[p]) % self.modulus;
            if let Some(inverse) = inverse.filter(|_| p > next && entry != 0) {
                stored.push((p as u32, (entry * inverse % self.modulus) as u32));
            }
        }
        self.rows.push(stored);
        inverse.is_some()
    }
}

/// The inverse of a unit modulo `modulus`, which need not be prime.
fn inverse(value: u64, modulus: u64) -> Option<u64> {
    let (mut a, mut b) = (modulus as i64, value as i64);
    let (mut u, mut v) = (0, 1);
    while b != 0 {
        let quotient = a / b;
        (a, b) = (b, a - quotient * b);
        (u, v) = (v, u - quotient * v);
    }
    (a == 1).then(|| u.rem_euclid(modulus as i64) as u64)
}
