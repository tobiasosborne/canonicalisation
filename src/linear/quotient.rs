//! Questions about the quotient by a system of equations.

use super::check::{Certificate, Rejection, verify};
use super::system::check_columns;
use super::{Error, Rational, System, Vector};
use std::collections::BTreeMap;

/// The span of the columns modulo the equations of a [`System`].
///
/// The *basis columns* are those that are not a combination of smaller
/// columns. Every class has one representative on them, its normal form.
/// Both depend only on the span of the equations and on the numbering of the
/// columns.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Quotient {
    certificate: Certificate,
    ranks: Vec<usize>,
    // Stage and position of the rule of each column.
    lookup: Vec<Option<(u32, u32)>>,
}

impl System {
    /// Computes the quotient after every stage.
    ///
    /// The answer is exact for every input and has passed [`verify`].
    pub fn solve(&self) -> Quotient {
        let (certificate, ranks) = super::solve::certify(self, &Certificate::empty());
        Quotient::from_checked(self.columns(), certificate, ranks)
    }

    /// Computes the quotient from a few equations and checks all others.
    ///
    /// The pivot rows of a [`Certificate`] are enough to rebuild it, so their
    /// indices are a compact proof. The indices may come in any order.
    ///
    /// # Errors
    ///
    /// Returns [`Rejection::Equation`] for an equation that does not follow
    /// from the given ones of the same and of earlier stages, and
    /// [`Rejection::Row`] for an index past the end.
    pub fn solve_from_rows(&self, rows: &[usize]) -> Result<Quotient, Rejection> {
        let mut chosen = rows.to_vec();
        chosen.sort_unstable();
        chosen.dedup();
        if let Some(&row) = chosen.last().filter(|&&row| row >= self.rows()) {
            let rows = self.rows();
            return Err(Rejection::Row { row, rows });
        }
        let mut part = System::new(self.columns());
        let mut rest = chosen.as_slice();
        for stage in self.stages() {
            let (now, later) = rest.split_at(rest.partition_point(|&row| row < stage.end));
            for &row in now {
                part.push_view(self.view(row));
            }
            part.end_stage();
            rest = later;
        }
        let (mut certificate, _) = super::solve::certify(&part, &Certificate::empty());
        for pivot in &mut certificate.pivots {
            pivot.0 = chosen[pivot.0];
        }
        Quotient::new(self, certificate)
    }
}

impl Quotient {
    /// Reads a quotient from a certificate after checking it.
    ///
    /// # Errors
    ///
    /// Returns the condition of [`verify`] that fails.
    pub fn new(system: &System, certificate: Certificate) -> Result<Self, Rejection> {
        let ranks = verify(system, &certificate)?;
        Ok(Self::from_checked(system.columns(), certificate, ranks))
    }

    fn from_checked(columns: usize, certificate: Certificate, ranks: Vec<usize>) -> Self {
        let mut lookup = vec![None; columns];
        for (stage, rules) in certificate.stages.iter().enumerate() {
            for (i, rule) in rules.iter().enumerate() {
                lookup[rule.column] = Some((stage as u32, i as u32));
            }
        }
        Self {
            certificate,
            ranks,
            lookup,
        }
    }

    /// Continues with a system that has the same equations and more stages.
    ///
    /// The earlier stages are not solved again.
    ///
    /// # Errors
    ///
    /// Returns [`Error::Foreign`] unless the first stages of `system` have
    /// this quotient. In particular, the last stage must have been ended
    /// before more equations were pushed.
    pub fn extend(&self, system: &System) -> Result<Self, Error> {
        let known = self.stages();
        let prefix = system.prefix(known).ok_or(Error::Foreign)?;
        if prefix.columns() != self.columns() || verify(&prefix, &self.certificate).is_err() {
            return Err(Error::Foreign);
        }
        if system.stages().len() == known {
            return Ok(self.clone());
        }
        let (certificate, ranks) = super::solve::certify(system, &self.certificate);
        Ok(Self::from_checked(self.columns(), certificate, ranks))
    }

    /// The quotient after the first stages only, or `None` if there are not
    /// that many or `stages` is zero.
    pub fn prefix(&self, stages: usize) -> Option<Self> {
        let rank = *self.ranks.get(stages.checked_sub(1)?)?;
        let certificate = Certificate {
            stages: self.certificate.stages[..stages].to_vec(),
            modulus: self.certificate.modulus,
            pivots: self.certificate.pivots[..rank].to_vec(),
        };
        let ranks = self.ranks[..stages].to_vec();
        Some(Self::from_checked(self.columns(), certificate, ranks))
    }

    /// The evidence for this quotient.
    pub fn certificate(&self) -> &Certificate {
        &self.certificate
    }

    /// Returns the evidence without a copy.
    pub fn into_certificate(self) -> Certificate {
        self.certificate
    }

    /// The number of columns.
    pub fn columns(&self) -> usize {
        self.lookup.len()
    }

    /// The number of stages.
    pub fn stages(&self) -> usize {
        self.ranks.len()
    }

    /// The number of independent equations up to each stage.
    pub fn ranks(&self) -> &[usize] {
        &self.ranks
    }

    /// The number of independent equations.
    pub fn rank(&self) -> usize {
        self.certificate.pivots.len()
    }

    /// The dimension of the quotient.
    pub fn dimension(&self) -> usize {
        self.columns() - self.rank()
    }

    /// The basis columns, ascending.
    pub fn basis(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.columns()).filter(|&column| self.is_basis(column))
    }

    /// Whether a column belongs to the basis. This is false past the end.
    pub fn is_basis(&self, column: usize) -> bool {
        matches!(self.lookup.get(column), Some(None))
    }

    fn rule(&self, column: usize) -> Option<&Vector> {
        self.lookup[column]
            .map(|(stage, i)| &self.certificate.stages[stage as usize][i as usize].value)
    }

    /// The unique vector on the basis columns with the same class.
    ///
    /// # Errors
    ///
    /// Rejects an entry outside the columns.
    pub fn normal_form(&self, vector: &Vector) -> Result<Vector, Error> {
        check_columns(vector, self.columns())?;
        let mut rest: BTreeMap<usize, Rational> = vector.terms().iter().cloned().collect();
        let mut terms = Vec::new();
        while let Some((column, value)) = rest.pop_last() {
            if value.is_zero() {
                continue;
            }
            let Some(rule) = self.rule(column) else {
                terms.push((column, value));
                continue;
            };
            for (c, v) in rule.terms() {
                *rest.entry(*c).or_default() += &(&value * v);
            }
        }
        terms.reverse();
        Ok(Vector::new(terms))
    }

    /// Whether a vector is a combination of the equations.
    ///
    /// # Errors
    ///
    /// Rejects an entry outside the columns.
    pub fn is_zero(&self, vector: &Vector) -> Result<bool, Error> {
        Ok(self.normal_form(vector)?.is_zero())
    }

    /// The functional that reads one basis coefficient of the normal form.
    ///
    /// It vanishes on all equations. The functionals of all basis columns are
    /// a basis of the space of such functionals. Returns `None` for a column
    /// outside the basis.
    pub fn functional(&self, column: usize) -> Option<Vector> {
        if !self.is_basis(column) {
            return None;
        }
        let mut values = vec![Rational::ZERO; self.columns()];
        values[column] = Rational::ONE;
        // Rules lead to smaller columns, whose values are final.
        for c in column + 1..values.len() {
            let mut sum = Rational::ZERO;
            for (target, v) in self.rule(c).map_or(&[][..], Vector::terms) {
                if !values[*target].is_zero() {
                    sum += &(&values[*target] * v);
                }
            }
            values[c] = sum;
        }
        Some(Vector::new(values.into_iter().enumerate()))
    }

    /// A functional that vanishes on all equations and is one on `vector`, or
    /// `None` if the class of the vector is zero.
    ///
    /// # Errors
    ///
    /// Rejects an entry outside the columns.
    pub fn separate(&self, vector: &Vector) -> Result<Option<Vector>, Error> {
        let form = self.normal_form(vector)?;
        // A column in few rules has a functional with few entries.
        let mut uses: BTreeMap<usize, usize> = form.terms().iter().map(|t| (t.0, 0)).collect();
        if uses.len() > 1 {
            let rules = self.certificate.stages.iter().flatten();
            for (target, _) in rules.flat_map(|rule| rule.value.terms()) {
                if let Some(count) = uses.get_mut(target) {
                    *count += 1;
                }
            }
        }
        let best = form.terms().iter().min_by_key(|term| uses[&term.0]);
        Ok(best.map(|(column, value)| {
            let functional = self.functional(*column).expect("a basis column");
            functional.scaled(&value.recip().expect("a nonzero entry"))
        }))
    }
}
