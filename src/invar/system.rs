//! All relations of a set of cases as a sparse linear system.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::ops::ControlFlow;
use std::str::FromStr;

use super::Error;
use super::case::{Case, MAX_SLOTS};
use super::contraction::{Canoniser, Connected, Monomial};
use super::counts::scalars;
use super::enumerate::{orbits, sample};
use super::modular::{Echelon, residue};
use super::relation::{Identity, Relation, Source};
use super::word::Layout;
use crate::linear::{self, Vector};

/// The successive quotients. Each imposes all relations of the earlier ones.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Stage {
    /// Signed slot symmetries, and exchanges of factors.
    Slots,
    /// The algebraic Bianchi identity.
    Cyclic,
    /// The differential Bianchi identity.
    Bianchi,
    /// Commutators of covariant derivatives.
    Commute,
    /// Identities of one dimension.
    Dimension,
}

impl Stage {
    /// All stages in order.
    pub const ALL: [Self; 5] = [
        Self::Slots,
        Self::Cyclic,
        Self::Bianchi,
        Self::Commute,
        Self::Dimension,
    ];
}

impl fmt::Display for Stage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Slots => "slots",
            Self::Cyclic => "cyclic",
            Self::Bianchi => "bianchi",
            Self::Commute => "commute",
            Self::Dimension => "dimension",
        })
    }
}

impl FromStr for Stage {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        (Self::ALL.into_iter())
            .find(|stage| stage.to_string() == text)
            .ok_or_else(|| Error::Syntax(format!("unknown stage `{text}`")))
    }
}

/// Which contractions and relations to include.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Options {
    /// Include products of scalars. A dimension identity needs them.
    pub products: bool,
    /// Keep the terms with an additional curvature in commutators.
    pub remainder: bool,
    /// Impose the identities of a manifold of this dimension.
    pub dimension: Option<usize>,
    /// Try every dimension identity.
    ///
    /// Otherwise the search for them ends at the number of scalars that
    /// characters predict. It then relies on the theorem that these identities
    /// are complete. The exhaustive search does not, and fails if it finds
    /// another number.
    pub exhaustive: bool,
}

impl Default for Options {
    /// Connected scalars with exact commutators in every dimension.
    fn default() -> Self {
        Self {
            products: false,
            remainder: true,
            dimension: None,
            exhaustive: false,
        }
    }
}

/// The scalars of some cases as columns, with their relations as rows.
#[derive(Clone, Debug)]
pub struct Hierarchy {
    cases: Vec<Case>,
    options: Options,
    columns: Vec<Monomial>,
    index: HashMap<Monomial, usize>,
    rows: Vec<Row>,
    // Number of rows up to the end of each stage.
    ends: Vec<usize>,
}

/// One relation in terms of columns.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Row {
    /// The identity and the contraction that produce this row.
    pub source: Source,
    /// Increasing column numbers with nonzero integral coefficients.
    pub terms: Vec<(usize, i64)>,
}

impl Hierarchy {
    /// Collects the given cases and all cases that commutators lead to.
    ///
    /// # Errors
    ///
    /// Fails if a case is too large, or a dimension is requested without
    /// products.
    pub fn new(cases: &[Case], options: Options) -> Result<Self, Error> {
        if options.dimension.is_some() && !options.products {
            return Err(Error::ProductsRequired);
        }
        if options.dimension == Some(0) {
            return Err(Error::Source("the dimension has to be positive".into()));
        }
        let mut all = std::collections::BTreeSet::new();
        for case in cases {
            if options.remainder {
                all.extend(case.closure()?);
            } else {
                all.insert(case.clone());
            }
        }
        let cases: Vec<Case> = all.into_iter().collect();
        let mut hierarchy = Self {
            cases,
            options,
            columns: Vec::new(),
            index: HashMap::new(),
            rows: Vec::new(),
            ends: Vec::new(),
        };
        let words = hierarchy.collect_columns();
        hierarchy.collect_rows(&words)?;
        Ok(hierarchy)
    }

    /// Lists the scalars and returns every orbit, including those that vanish.
    fn collect_columns(&mut self) -> Vec<Vec<u128>> {
        let mut canoniser = Canoniser::default();
        let mut words = Vec::new();
        for case in &self.cases {
            let mut list = Vec::new();
            let _ = orbits(case, !self.options.products, 0, &mut |orbit| {
                list.push(orbit.word);
                if orbit.vanishes {
                    return ControlFlow::Continue(());
                }
                let whole = Connected::new(case.clone(), orbit.word);
                self.columns.push(if self.options.products {
                    canoniser.canonicalise(&whole.contraction()).monomial
                } else {
                    Monomial::new(vec![whole])
                });
                ControlFlow::Continue(())
            });
            words.push(list);
        }
        self.columns.sort_unstable();
        self.index = (self.columns.iter().cloned().zip(0..)).collect();
        debug_assert_eq!(self.index.len(), self.columns.len());
        words
    }

    fn collect_rows(&mut self, words: &[Vec<u128>]) -> Result<(), Error> {
        let mut canoniser = Canoniser::default();
        let mut seen: HashSet<Vec<(usize, i64)>> = HashSet::new();
        for stage in 0..3 {
            for (case, words) in self.cases.clone().iter().zip(words) {
                let identities = identities(case, stage);
                for &word in words {
                    for &identity in &identities {
                        let source = Source::from_parts(identity, case.clone(), word);
                        let relation = source.relation_with(self.options.remainder, &mut canoniser);
                        let row = self.row(source, &relation);
                        if !row.terms.is_empty() && seen.insert(normalised(&row.terms)) {
                            self.rows.push(row);
                        }
                    }
                }
            }
            self.ends.push(self.rows.len());
        }
        if let Some(dimension) = self.options.dimension {
            self.collect_dimension(dimension, &mut canoniser)?;
            self.ends.push(self.rows.len());
        }
        Ok(())
    }

    /// Keeps the dimension identities that add to the rank modulo a prime.
    ///
    /// The number of scalars that survive in this dimension is known from
    /// characters. See [`Options::exhaustive`] for its use.
    fn collect_dimension(
        &mut self,
        dimension: usize,
        canoniser: &mut Canoniser,
    ) -> Result<(), Error> {
        // More marked slots than names allow never fit into a case.
        let marks = dimension.saturating_add(1).min(MAX_SLOTS);
        let mut echelon = Echelon::new(self.columns.len());
        for row in &self.rows {
            echelon.insert(row.terms.iter().map(|&(c, v)| (c, residue(v))));
        }
        echelon.close();
        for case in self.cases.clone() {
            let range = self.range(&case);
            let survivors = range.filter(|&c| !echelon.is_pivot(c)).count();
            let target = scalars(&case, Stage::Commute, Some(dimension)) as usize;
            let mut missing = survivors.checked_sub(target).ok_or(Error::Modular)?;
            if missing == 0 && !self.options.exhaustive {
                continue;
            }
            let draws = if self.options.exhaustive {
                0
            } else {
                1_000 + 20 * missing
            };
            let mut excess = false;
            let mut kept = Vec::new();
            let mut offer = |word: u128| {
                let source =
                    Source::from_parts(Identity::Dimension { dimension }, case.clone(), word);
                let relation = source.relation_with(true, canoniser);
                let row = self.row(source, &relation);
                let residues = row.terms.iter().map(|&(c, v)| (c, residue(v)));
                if echelon.insert(residues).is_some() {
                    kept.push(row);
                    // More rows than expected would refute the count.
                    excess |= missing == 0;
                    missing = missing.saturating_sub(1);
                }
                if missing == 0 && !self.options.exhaustive {
                    ControlFlow::Break(())
                } else {
                    ControlFlow::Continue(())
                }
            };
            // Most sources are redundant. A sample usually has full rank, and
            // the complete list decides otherwise.
            if sample(&case, marks, draws, &mut offer).is_continue() {
                let _ = orbits(&case, false, marks, &mut |orbit| {
                    if orbit.vanishes {
                        ControlFlow::Continue(())
                    } else {
                        offer(orbit.word)
                    }
                });
            }
            if missing > 0 || excess {
                return Err(Error::Modular);
            }
            self.rows.append(&mut kept);
        }
        Ok(())
    }

    /// The columns of one case. They are consecutive.
    fn range(&self, case: &Case) -> std::ops::Range<usize> {
        let before = |c: &Monomial| c.case().is_some_and(|c| c < *case);
        let within = |c: &Monomial| c.case().is_some_and(|c| c <= *case);
        self.columns.partition_point(before)..self.columns.partition_point(within)
    }

    fn row(&self, source: Source, relation: &Relation) -> Row {
        let terms = relation
            .terms()
            .iter()
            .map(|(monomial, coefficient)| (self.index[monomial], *coefficient))
            .collect();
        Row { source, terms }
    }

    /// The choices used to construct the columns and equations.
    pub fn options(&self) -> Options {
        self.options
    }

    /// All cases, in increasing order.
    pub fn cases(&self) -> &[Case] {
        &self.cases
    }

    /// The scalars after using slot symmetries, in increasing order.
    pub fn columns(&self) -> &[Monomial] {
        &self.columns
    }

    /// The place of a scalar among the columns.
    pub fn column(&self, monomial: &Monomial) -> Option<usize> {
        self.index.get(monomial).copied()
    }

    /// Nontrivial distinct relations in the order of their stages.
    pub fn rows(&self) -> &[Row] {
        &self.rows
    }

    /// The rows of each stage from [`Stage::Cyclic`] on.
    pub fn stages(&self) -> Vec<&[Row]> {
        let mut start = 0;
        self.ends
            .iter()
            .map(|&end| &self.rows[std::mem::replace(&mut start, end)..end])
            .collect()
    }

    /// The relations as equations between column numbers.
    ///
    /// Each stage of rows is one stage of the linear system.
    pub fn system(&self) -> linear::System {
        self.system_up_to(self.ends.len())
    }

    pub(super) fn system_up_to(&self, stages: usize) -> linear::System {
        let mut system = linear::System::new(self.columns.len());
        for rows in &self.stages()[..stages] {
            for row in *rows {
                system
                    .push(&Vector::new(row.terms.iter().copied()))
                    .expect("known columns");
            }
            system.end_stage();
        }
        system
    }
}

/// The identities of one stage that apply to a case.
///
/// A slot symmetry carries each relation to one with an equivalent source.
/// Hence one contraction per orbit suffices, and for the second Bianchi
/// identity either pair of slots.
fn identities(case: &Case, stage: usize) -> Vec<Identity> {
    let layout = Layout::new(case);
    let mut list = Vec::new();
    for factor in 0..layout.degree {
        let order = usize::from(layout.orders[factor]);
        match stage {
            0 => list.push(Identity::Cyclic { factor }),
            1 if order > 0 => list
                .extend([false, true].map(|first_pair| Identity::Bianchi { factor, first_pair })),
            2 => list.extend(
                (0..order.saturating_sub(1))
                    .map(|position| Identity::Commutator { factor, position }),
            ),
            _ => {}
        }
    }
    list
}

/// Divides by the content and makes the greatest column positive.
fn normalised(terms: &[(usize, i64)]) -> Vec<(usize, i64)> {
    fn gcd(mut a: u64, mut b: u64) -> u64 {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    }
    let content = terms.iter().fold(0, |g, t| gcd(g, t.1.unsigned_abs())) as i64;
    let sign = terms.last().map_or(1, |t| t.1.signum());
    terms
        .iter()
        .map(|&(c, v)| (c, v / content * sign))
        .collect()
}
