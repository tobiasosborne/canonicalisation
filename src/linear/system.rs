//! Rows of sparse equations, optionally split into consecutive stages.

use super::{Error, Integer, Rational, Vector};
use std::ops::Range;

/// Homogeneous linear equations over the rationals.
///
/// Every row states that a combination of the columns `0..columns` is zero.
/// Rows keep the order and the scale in which they were pushed. Duplicate,
/// dependent and empty rows are allowed.
///
/// [`end_stage`](Self::end_stage) splits the rows into consecutive stages.
/// The solution then describes the quotient after each of them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct System {
    columns: usize,
    // Row `i` has the entries `starts[i]..starts[i + 1]`, by ascending column.
    starts: Vec<usize>,
    indices: Vec<u32>,
    values: Vec<Integer>,
    // The least common denominator of the entries of each row.
    denominators: Vec<Integer>,
    marks: Vec<usize>,
}

/// A row, equal to `values / denominator` at the listed columns.
#[derive(Clone, Copy)]
pub(super) struct Row<'a> {
    pub(super) columns: &'a [u32],
    pub(super) values: &'a [Integer],
    pub(super) denominator: &'a Integer,
}

impl Row<'_> {
    pub(super) fn terms(&self) -> impl DoubleEndedIterator<Item = (usize, &Integer)> {
        self.columns.iter().map(|&c| c as usize).zip(self.values)
    }
}

/// Writes a vector as integers over their least common denominator.
pub(super) fn clear_denominators(vector: &Vector) -> (Vec<Integer>, Integer) {
    let mut denominator = Integer::ONE;
    for (_, c) in vector.terms() {
        if !c.denominator().is_one() {
            denominator = denominator.lcm(c.denominator());
        }
    }
    let values = vector
        .terms()
        .iter()
        .map(|(_, c)| {
            if denominator.is_one() {
                c.numerator().clone()
            } else {
                c.numerator() * &denominator.div_rem(c.denominator()).0
            }
        })
        .collect();
    (values, denominator)
}

impl System {
    /// The most columns that a system can have.
    pub const MAX_COLUMNS: usize = u32::MAX as usize - 1;

    /// A system without equations.
    ///
    /// # Panics
    ///
    /// Panics if there are more than [`Self::MAX_COLUMNS`] columns.
    pub fn new(columns: usize) -> Self {
        assert!(columns <= Self::MAX_COLUMNS, "too many columns");
        Self {
            columns,
            starts: vec![0],
            indices: Vec::new(),
            values: Vec::new(),
            denominators: Vec::new(),
            marks: Vec::new(),
        }
    }

    /// Appends the equation `row = 0` and returns its index.
    ///
    /// # Errors
    ///
    /// Rejects an entry outside the columns and leaves the system unchanged.
    pub fn push(&mut self, row: &Vector) -> Result<usize, Error> {
        check_columns(row, self.columns)?;
        let (values, denominator) = clear_denominators(row);
        self.values.extend(values);
        self.indices
            .extend(row.terms().iter().map(|term| term.0 as u32));
        self.starts.push(self.values.len());
        self.denominators.push(denominator);
        Ok(self.rows() - 1)
    }

    pub(super) fn push_view(&mut self, row: Row<'_>) {
        self.values.extend_from_slice(row.values);
        self.indices.extend_from_slice(row.columns);
        self.starts.push(self.values.len());
        self.denominators.push(row.denominator.clone());
    }

    /// Ends the current stage and returns the number of stages so far.
    ///
    /// Rows after the last mark form a further stage. Without any mark all
    /// rows form one stage. A stage may be empty.
    pub fn end_stage(&mut self) -> usize {
        self.marks.push(self.rows());
        self.marks.len()
    }

    /// The number of columns.
    pub fn columns(&self) -> usize {
        self.columns
    }

    /// The number of equations.
    pub fn rows(&self) -> usize {
        self.denominators.len()
    }

    /// The number of nonzero entries in all rows.
    pub fn entries(&self) -> usize {
        self.values.len()
    }

    /// The rows of each stage. There is always at least one stage.
    pub fn stages(&self) -> Vec<Range<usize>> {
        let mut ends = self.marks.clone();
        if ends.last() != Some(&self.rows()) {
            ends.push(self.rows());
        }
        let starts = std::iter::once(0).chain(ends.iter().copied());
        starts.zip(&ends).map(|(start, &end)| start..end).collect()
    }

    /// The first stages as a system of their own, or `None` if there are not
    /// that many or `stages` is zero.
    pub fn prefix(&self, stages: usize) -> Option<Self> {
        let ranges = self.stages();
        let rows = ranges.get(stages.checked_sub(1)?)?.end;
        let entries = self.starts[rows];
        Some(Self {
            columns: self.columns,
            starts: self.starts[..=rows].to_vec(),
            indices: self.indices[..entries].to_vec(),
            values: self.values[..entries].to_vec(),
            denominators: self.denominators[..rows].to_vec(),
            marks: ranges[..stages].iter().map(|range| range.end).collect(),
        })
    }

    /// A row as it was pushed, or `None` past the end.
    pub fn row(&self, index: usize) -> Option<Vector> {
        (index < self.rows()).then(|| {
            let row = self.view(index);
            row.terms()
                .map(|(c, v)| (c, Rational::new(v.clone(), row.denominator.clone())))
                .collect()
        })
    }

    pub(super) fn view(&self, index: usize) -> Row<'_> {
        let range = self.starts[index]..self.starts[index + 1];
        Row {
            columns: &self.indices[range.clone()],
            values: &self.values[range],
            denominator: &self.denominators[index],
        }
    }

    /// The combination of rows with the given coefficients, indexed by row.
    ///
    /// # Errors
    ///
    /// Rejects a coefficient at a row that does not exist.
    pub fn combine(&self, coefficients: &Vector) -> Result<Vector, Error> {
        if let Some((row, _)) = coefficients.leading().filter(|&(i, _)| i >= self.rows()) {
            return Err(Error::Row {
                row,
                rows: self.rows(),
            });
        }
        let mut terms = Vec::new();
        for (i, c) in coefficients.terms() {
            let row = self.view(*i);
            let factor = c * &Rational::new(Integer::ONE, row.denominator.clone());
            terms.extend(row.terms().map(|(j, v)| (j, &factor * &v.clone().into())));
        }
        Ok(Vector::new(terms))
    }
}

pub(super) fn check_columns(vector: &Vector, columns: usize) -> Result<(), Error> {
    match vector.leading() {
        Some((column, _)) if column >= columns => Err(Error::Column { column, columns }),
        _ => Ok(()),
    }
}
