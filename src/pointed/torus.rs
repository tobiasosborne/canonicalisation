//! Exact linear equations modulo one. A row is an integer character of
//! the torus. Division is only used to take roots during back substitution.

use super::{Error, Result};
use std::collections::BTreeMap;
use std::fmt;

/// The phase exp(2πi · numerator/denominator), in lowest terms modulo one.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Phase {
    numerator: u64,
    denominator: u64,
}

impl fmt::Debug for Phase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.numerator, self.denominator)
    }
}

impl Phase {
    /// Multiplicative identity in additive notation.
    pub const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };
    /// The phase -1.
    pub const HALF: Self = Self {
        numerator: 1,
        denominator: 2,
    };

    /// Reduce a rational number of turns. Reject a zero denominator.
    pub fn new(numerator: u64, denominator: u64) -> Result<Self> {
        Self::reduce(numerator.into(), denominator.into())
    }

    fn reduce(n: u128, d: u128) -> Result<Self> {
        if d == 0 {
            return Err(Error::ZeroDenominator);
        }
        let n = n % d;
        let (mut a, mut b) = (d, n);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        Ok(Self {
            numerator: (n / a).try_into().map_err(|_| Error::Overflow)?,
            denominator: (d / a).try_into().map_err(|_| Error::Overflow)?,
        })
    }

    /// Canonical numerator and positive denominator, in turns.
    pub fn fraction(self) -> (u64, u64) {
        (self.numerator, self.denominator)
    }

    /// Complex conjugation.
    pub fn inverse(self) -> Self {
        if self == Self::ZERO {
            self
        } else {
            Self {
                numerator: self.denominator - self.numerator,
                ..self
            }
        }
    }

    /// Combine two phases. Overflow is checked *after* reduction.
    pub fn checked_add(self, other: Self) -> Result<Self> {
        let d = u128::from(self.denominator) * u128::from(other.denominator);
        let x = u128::from(self.numerator) * u128::from(other.denominator);
        let y = u128::from(other.numerator) * u128::from(self.denominator);
        Self::reduce(if x >= d - y { x - (d - y) } else { x + y }, d)
    }

    /// Integer power in multiplicative notation.
    pub fn scale(self, k: i64) -> Self {
        let d = u128::from(self.denominator);
        let n = (u128::from(self.numerator) * u128::from(k.unsigned_abs())) % d;
        let v = Self::new(n as u64, self.denominator).expect("positive denominator");
        if k < 0 { v.inverse() } else { v }
    }

    fn root(self, k: i64) -> Result<Self> {
        let v = Self::reduce(
            self.numerator.into(),
            u128::from(self.denominator) * u128::from(k.unsigned_abs()),
        )?;
        Ok(if k < 0 { v.inverse() } else { v })
    }
}

/// Evidence for the equation Dg = target (mod 1), with D the specified
/// coboundary. Vectors use the full row-major layout including unit slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Certificate {
    /// A normalised gauge g. For a module existence problem this is its composition table.
    Gauge(Vec<Phase>),
    /// Integral cycle z with zD = 0 over the integers and z·target nonzero modulo one.
    Obstruction(Vec<i64>),
}

pub(super) type Row = BTreeMap<usize, i64>;

pub(super) fn accumulate(row: &mut Row, col: usize, k: i64) -> Result<()> {
    let v = row
        .get(&col)
        .copied()
        .unwrap_or(0)
        .checked_add(k)
        .ok_or(Error::Overflow)?;
    if v == 0 {
        row.remove(&col);
    } else {
        row.insert(col, v);
    }
    Ok(())
}

enum Edit {
    Swap(usize, usize),
    Sub { dst: usize, src: usize, q: i64 },
}

struct System {
    rows: Vec<Row>,
    rhs: Vec<Phase>,
    pivots: BTreeMap<usize, usize>,
    history: Vec<Edit>,
}

impl System {
    // Replay the transpose of each row edit in reverse order. Only
    // materialise the one annihilating character actually requested.
    fn obstruct(&self, i: usize) -> Result<Certificate> {
        let mut cycle = vec![0i64; self.rows.len()];
        cycle[i] = 1;
        for edit in self.history.iter().rev() {
            match *edit {
                Edit::Swap(a, b) => cycle.swap(a, b),
                Edit::Sub { dst, src, q } => {
                    cycle[src] = cycle[src]
                        .checked_sub(cycle[dst].checked_mul(q).ok_or(Error::Overflow)?)
                        .ok_or(Error::Overflow)?;
                }
            }
        }
        Ok(Certificate::Obstruction(cycle))
    }

    // Row i is fresh. Each Euclidean step reduces the absolute leading
    // coefficient or removes that column. Earlier pivots keep their column.
    fn insert(&mut self, i: usize, record: bool) -> Result<()> {
        while let Some((&col, &a)) = self.rows[i].first_key_value() {
            let Some(&p) = self.pivots.get(&col) else {
                self.pivots.insert(col, i);
                break;
            };
            if a.unsigned_abs() < self.rows[p][&col].unsigned_abs() {
                self.rows.swap(i, p);
                self.rhs.swap(i, p);
                if record {
                    self.history.push(Edit::Swap(i, p));
                }
            }
            let q = self.rows[i][&col]
                .checked_div(self.rows[p][&col])
                .ok_or(Error::Overflow)?;
            let (old, rest) = self.rows.split_at_mut(i);
            for (&j, &v) in &old[p] {
                let k = v
                    .checked_mul(q)
                    .and_then(i64::checked_neg)
                    .ok_or(Error::Overflow)?;
                accumulate(&mut rest[0], j, k)?;
            }
            self.rhs[i] = self.rhs[i].checked_add(self.rhs[p].scale(q).inverse())?;
            if record {
                self.history.push(Edit::Sub { dst: i, src: p, q });
            }
        }
        Ok(())
    }

    fn backsolve(&self, cols: usize) -> Result<Vec<Phase>> {
        let mut x = vec![Phase::ZERO; cols];
        for (&j, &i) in self.pivots.iter().rev() {
            let mut value = self.rhs[i];
            for (&k, &c) in self.rows[i].iter().skip(1) {
                value = value.checked_add(x[k].scale(c).inverse())?;
            }
            x[j] = value.root(self.rows[i][&j])?;
        }
        Ok(x)
    }
}

/// With project=true solve only pivot equations. All other transformed
/// coordinates are invariant, and the projected representative is unique.
pub(super) fn solve(
    rows: Vec<Row>,
    cols: usize,
    rhs: Vec<Phase>,
    project: bool,
) -> Result<Certificate> {
    let mut system = System {
        rows,
        rhs,
        pivots: BTreeMap::new(),
        history: vec![],
    };
    for i in 0..system.rows.len() {
        system.insert(i, !project)?;
        if !project && system.rows[i].is_empty() && system.rhs[i] != Phase::ZERO {
            return system.obstruct(i);
        }
    }
    Ok(Certificate::Gauge(system.backsolve(cols)?))
}
