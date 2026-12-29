//! Exact normal forms, bases and comparisons.

use std::collections::BTreeSet;

use super::Error;
use super::case::Case;
use super::contraction::Monomial;
use super::expression::Expression;
use super::relation::Source;
use super::system::{Hierarchy, Options, Stage};
use crate::linear::{self, Comparison, Prover, Quotient, Vector};

/// The solved relations of a [`Hierarchy`].
///
/// Every scalar is a unique combination of basis scalars. The basis contains
/// the least independent scalars in the order of [`Monomial`]. In particular
/// the basis after a later stage is part of the one before.
///
/// ```
/// use canonicalisation::invar::{Options, Reduction, Stage};
///
/// let reduction = Reduction::new(&["2".parse()?], Options::default())?;
/// let divergence = "Ric(a,b;a,b)".parse()?;
/// let answer = reduction.reduce(&divergence, Stage::Commute)?;
/// assert_eq!(answer.to_string(), "1/2 R(a,b,a,b;c,c)");
/// # Ok::<(), canonicalisation::invar::Error>(())
/// ```
#[derive(Clone, Debug)]
pub struct Reduction {
    hierarchy: Hierarchy,
    system: linear::System,
    // The quotient after each stage from the cyclic identity on.
    quotients: Vec<Quotient>,
}

/// Evidence for the equality or inequality of two expressions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Evidence {
    /// The difference is this combination of the relations of these sources.
    Equal(Vec<(linear::Rational, Source)>),
    /// Every relation takes the value zero if the scalars have these values,
    /// and the difference of the two expressions takes the value one. Scalars
    /// that are not listed have the value zero.
    Different(Vec<(Monomial, linear::Rational)>),
}

impl Reduction {
    /// Collects and solves all relations of the given cases.
    ///
    /// # Errors
    ///
    /// Fails under the conditions of [`Hierarchy::new`].
    pub fn new(cases: &[Case], options: Options) -> Result<Self, Error> {
        Ok(Self::from_hierarchy(Hierarchy::new(cases, options)?))
    }

    /// Solves the relations over the rational numbers.
    pub fn from_hierarchy(hierarchy: Hierarchy) -> Self {
        let system = hierarchy.system();
        let last = system.solve();
        let quotients = (1..=last.stages())
            .map(|stages| last.prefix(stages).expect("one of the stages"))
            .collect();
        Self {
            hierarchy,
            system,
            quotients,
        }
    }

    /// The scalars and relations.
    pub fn hierarchy(&self) -> &Hierarchy {
        &self.hierarchy
    }

    /// The relations as equations between column numbers, in stages.
    pub fn system(&self) -> &linear::System {
        &self.system
    }

    /// The quotient after a stage, with its certificate.
    ///
    /// Returns `None` for [`Stage::Slots`], which has no equations, and for
    /// [`Stage::Dimension`] if no dimension was requested.
    pub fn quotient(&self, stage: Stage) -> Option<&Quotient> {
        self.quotients.get((stage as usize).checked_sub(1)?)
    }

    fn at(&self, stage: Stage) -> Result<Option<&Quotient>, Error> {
        match self.quotient(stage) {
            None if stage != Stage::Slots => Err(Error::Stage(stage)),
            quotient => Ok(quotient),
        }
    }

    /// The independent scalars after a stage.
    ///
    /// # Errors
    ///
    /// Fails for a stage that was not requested.
    pub fn basis(&self, stage: Stage) -> Result<Vec<&Monomial>, Error> {
        let quotient = self.at(stage)?;
        let keep = |c: &usize| quotient.is_none_or(|q| q.is_basis(*c));
        let columns = self.hierarchy.columns();
        Ok((0..columns.len())
            .filter(keep)
            .map(|c| &columns[c])
            .collect())
    }

    /// Writes an expression in terms of column numbers.
    ///
    /// # Errors
    ///
    /// Fails if a scalar belongs to none of the cases.
    pub fn vector(&self, expression: &Expression) -> Result<Vector, Error> {
        expression
            .terms()
            .map(|(monomial, coefficient)| {
                let column = (self.hierarchy.column(monomial))
                    .ok_or_else(|| Error::Unknown(monomial.to_string()))?;
                Ok((column, coefficient.clone()))
            })
            .collect::<Result<Vec<_>, _>>()
            .map(Vector::new)
    }

    /// The expression with these coefficients, or `None` past the last column.
    pub fn expression(&self, vector: &Vector) -> Option<Expression> {
        let columns = self.hierarchy.columns();
        (vector.terms().iter())
            .map(|(c, v)| Some((columns.get(*c)?.clone(), v.clone())))
            .collect()
    }

    /// The unique combination of basis scalars with the same value.
    ///
    /// # Errors
    ///
    /// Fails for unknown scalars and for a stage that was not requested.
    pub fn reduce(&self, expression: &Expression, stage: Stage) -> Result<Expression, Error> {
        let vector = self.vector(expression)?;
        let Some(quotient) = self.at(stage)? else {
            return Ok(expression.clone());
        };
        let form = quotient.normal_form(&vector).expect("known columns");
        Ok(self.expression(&form).expect("known columns"))
    }

    /// Decides equality modulo all relations up to a stage, with evidence.
    ///
    /// # Errors
    ///
    /// Fails for unknown scalars, and for a stage without relations or one
    /// that was not requested.
    pub fn compare(
        &self,
        left: &Expression,
        right: &Expression,
        stage: Stage,
    ) -> Result<Evidence, Error> {
        let index = (stage as usize)
            .checked_sub(1)
            .filter(|&i| i < self.quotients.len())
            .ok_or(Error::Stage(stage))?;
        let (a, b) = (self.vector(left)?, self.vector(right)?);
        // Evidence may only use the relations up to this stage.
        let system = self.hierarchy.system_up_to(index + 1);
        let prover = Prover::new(&system, &self.quotients[index]).expect("the same equations");
        Ok(match prover.compare(&a, &b).expect("known columns") {
            Comparison::Equal(combination) => Evidence::Equal(
                (combination.terms().iter())
                    .map(|(row, c)| (c.clone(), self.hierarchy.rows()[*row].source.clone()))
                    .collect(),
            ),
            Comparison::Different(functional) => Evidence::Different(
                (functional.terms().iter())
                    .map(|(c, v)| (self.hierarchy.columns()[*c].clone(), v.clone()))
                    .collect(),
            ),
        })
    }

    /// The least set of cases for the scalars of some expressions.
    pub fn cases_of<'a>(expressions: impl IntoIterator<Item = &'a Expression>) -> Vec<Case> {
        let cases: BTreeSet<Case> = expressions
            .into_iter()
            .flat_map(|e| e.terms().filter_map(|(monomial, _)| monomial.case()))
            .collect();
        cases.into_iter().collect()
    }
}
