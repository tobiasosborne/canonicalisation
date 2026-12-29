//! From equations to a checked certificate.
//!
//! Elimination modulo one prime proposes independent rows and their pivots.
//! Further primes only eliminate these rows. Chinese remaindering and
//! rational reconstruction propose the rules. Nothing proposed is trusted:
//! the exact checks decide, and a failure leads to further primes.

use super::check::{Certificate, Kernel, Rejection, Rule, verify};
use super::echelon::{self, Echelon};
use super::field::{Field, Primes, Residues};
use super::system::clear_denominators;
use super::{Integer, Rational, System, Vector};
use std::cmp::Ordering;
use std::ops::Range;

/// The result of an elimination modulo one prime.
struct Image {
    stages: Vec<StageImage>,
}

struct StageImage {
    // Rows with their pivots, in elimination order.
    pivots: Vec<(usize, u32)>,
    // One rule for each pivot, by ascending column.
    rules: Vec<echelon::Rule>,
}

impl Image {
    /// Eliminates the given rows of each stage after the `known` stages.
    /// Returns `None` if the prime divides a denominator there.
    fn new(
        system: &System,
        known: &[Vec<Rule>],
        field: Field,
        stages: impl Iterator<Item = impl IntoIterator<Item = usize>>,
    ) -> Option<Self> {
        let mut echelon = Echelon::new(field, system.columns());
        for rule in known.iter().flatten() {
            let (values, denominator) = clear_denominators(&rule.value);
            let denominator = field.encode(&denominator);
            if denominator == 0 {
                return None;
            }
            let inverse = field.invert(denominator);
            let terms = rule.value.terms().iter().zip(&values).rev();
            let (columns, values) = terms
                .map(|(term, v)| (term.0 as u32, field.mul(inverse, field.encode(v))))
                .unzip();
            echelon.define(rule.column as u32, columns, values);
        }
        let stages = stages
            .map(|rows| {
                let start = echelon.rules().len();
                let mut pivots = Vec::new();
                for index in rows {
                    let row = system.view(index);
                    let terms = row.columns.iter().zip(row.values);
                    // The scale of a row does not affect the rules.
                    let terms = terms.map(|(&c, v)| (c, field.encode(v)));
                    if let Some(pivot) = echelon.insert(terms) {
                        pivots.push((index, pivot));
                    }
                }
                echelon.substitute(start);
                let mut rules = echelon.rules()[start..].to_vec();
                rules.sort_unstable_by_key(|rule| rule.column);
                StageImage { pivots, rules }
            })
            .collect();
        Some(Self { stages })
    }

    /// Orders images by the first stage and then the greatest column where
    /// their pivots differ. The image over the rationals is the greatest one,
    /// since reduction modulo a prime never raises the rank of a submatrix.
    fn compare(&self, other: &Self) -> Ordering {
        let shape = |stage: &StageImage| -> Vec<u32> {
            stage.rules.iter().rev().map(|rule| rule.column).collect()
        };
        self.stages
            .iter()
            .map(shape)
            .cmp(other.stages.iter().map(shape))
    }
}

/// Row indices in the order in which to eliminate them. Short rows first
/// give sparse rules, and most later rows then vanish quickly.
fn discovery_order(system: &System, rows: Range<usize>) -> Vec<usize> {
    let mut order: Vec<usize> = rows.collect();
    order.sort_by_key(|&i| {
        let columns = system.view(i).columns;
        (columns.len(), columns.last().copied())
    });
    order
}

/// The rules of all stages, with every coefficient known modulo a product
/// of primes.
struct Lifted {
    residues: Residues,
    primes: usize,
    // For each rule its stage, its column and its terms by ascending column.
    rules: Vec<LiftedRule>,
    // The rule and term that failed last.
    doubtful: (usize, usize),
}

struct LiftedRule {
    stage: usize,
    column: u32,
    columns: Vec<u32>,
    // One limb per prime and term.
    limbs: Vec<u64>,
}

impl Lifted {
    fn new(shape: &Image) -> Self {
        let rules = shape.stages.iter().enumerate().flat_map(|(stage, image)| {
            image.rules.iter().map(move |rule| LiftedRule {
                stage,
                column: rule.column,
                columns: Vec::new(),
                limbs: Vec::new(),
            })
        });
        Self {
            residues: Residues::new(),
            primes: 0,
            rules: rules.collect(),
            doubtful: (0, 0),
        }
    }

    /// Adds an image of the same shape modulo a new prime.
    fn extend(&mut self, field: &Field, image: &Image) {
        let step = self.residues.step(field);
        let images = image.stages.iter().flat_map(|stage| &stage.rules);
        for (rule, image) in self.rules.iter_mut().zip(images) {
            let columns = std::mem::take(&mut rule.columns);
            let limbs = std::mem::take(&mut rule.limbs);
            let mut known = columns.iter().enumerate().peekable();
            let mut new = image.columns.iter().zip(&image.values).rev().peekable();
            let terms = columns.len().max(image.columns.len());
            rule.columns.reserve(terms);
            rule.limbs.reserve(terms * (self.primes + 1));
            // A coefficient that vanishes modulo a prime is missing there.
            while let Some(c) = [known.peek().map(|t| *t.1), new.peek().map(|t| *t.0)]
                .into_iter()
                .flatten()
                .min()
            {
                let start = rule.limbs.len();
                match known.next_if(|t| *t.1 == c) {
                    Some((i, _)) => rule
                        .limbs
                        .extend_from_slice(&limbs[i * self.primes..(i + 1) * self.primes]),
                    None => rule.limbs.resize(start + self.primes, 0),
                }
                rule.limbs.push(0);
                let residue = new.next_if(|t| *t.0 == c).map_or(0, |t| *t.1);
                self.residues.lift(&step, &mut rule.limbs[start..], residue);
                rule.columns.push(c);
            }
        }
        self.primes += 1;
        self.residues.extend(field.prime());
    }

    /// Guesses the rational rules, or `None` if this needs more primes.
    fn reconstruct(&mut self, stages: usize) -> Option<Vec<Vec<Rule>>> {
        let (rule, term) = self.doubtful;
        if let Some(rule) = self.rules.get(rule).filter(|rule| !rule.columns.is_empty()) {
            let value = &rule.limbs[term * self.primes..(term + 1) * self.primes];
            self.residues.fraction(value, &mut Integer::ONE.clone())?;
        }
        let mut result = vec![Vec::new(); stages];
        for (i, rule) in self.rules.iter().enumerate() {
            let mut denominator = Integer::ONE;
            let mut numerators: Vec<Integer> = Vec::with_capacity(rule.columns.len());
            for (j, value) in rule.limbs.chunks(self.primes).enumerate() {
                let Some((numerator, extra)) = self.residues.fraction(value, &mut denominator)
                else {
                    self.doubtful = (i, j);
                    return None;
                };
                if let Some(extra) = extra {
                    numerators.iter_mut().for_each(|n| *n *= &extra);
                }
                numerators.push(numerator);
            }
            let terms = rule.columns.iter().zip(numerators);
            result[rule.stage].push(Rule {
                column: rule.column as usize,
                value: terms
                    .map(|(&c, n)| (c as usize, Rational::new(n, denominator.clone())))
                    .collect::<Vector>(),
            });
        }
        Some(result)
    }
}

/// Computes the certificate of a system and its ranks. The result has passed
/// [`verify`].
///
/// The rules of the first stages may be given. They must be right.
pub(super) fn certify(system: &System, known: &Certificate) -> (Certificate, Vec<usize>) {
    let mut primes = Primes::new();
    // Only finitely many primes divide a denominator or a minor that is
    // relevant here, so each of the loops ends.
    'discovery: loop {
        let field = primes.next().expect("a suitable prime");
        let ranges = system.stages().into_iter().skip(known.stages.len());
        let orders = ranges.map(|rows| discovery_order(system, rows));
        let Some(first) = Image::new(system, &known.stages, field, orders) else {
            continue;
        };
        let Some(stages) = lift(system, &known.stages, &mut primes, field, &first) else {
            continue;
        };
        let pivots = first.stages.iter().flat_map(|stage| &stage.pivots);
        let pivots = pivots.map(|&(row, c)| (row, c as usize));
        let mut certificate = Certificate {
            stages,
            modulus: known.modulus,
            pivots: known.pivots.iter().copied().chain(pivots).collect(),
        };
        loop {
            match verify(system, &certificate) {
                Ok(ranks) => return (certificate, ranks),
                Err(Rejection::Pivot { .. }) => certificate.modulus -= 1,
                // The rules are right for the selected rows, so the first
                // prime missed an independent row.
                Err(_) => continue 'discovery,
            }
        }
    }
}

/// Finds the rules that follow from the selected rows and puts them after the
/// known ones. Returns `None` if the first prime was misleading.
fn lift(
    system: &System,
    known: &[Vec<Rule>],
    primes: &mut Primes,
    field: Field,
    first: &Image,
) -> Option<Vec<Vec<Rule>>> {
    let selected: Vec<Vec<usize>> = first
        .stages
        .iter()
        .map(|stage| stage.pivots.iter().map(|pivot| pivot.0).collect())
        .collect();
    let mut lifted = Lifted::new(first);
    lifted.extend(&field, first);
    loop {
        if let Some(new) = lifted.reconstruct(selected.len()) {
            let rules = [known, &new].concat();
            // Rules out of shape would mean that the pivots are not maximal.
            let mut kernel = Kernel::new(system.columns(), &rules).ok()?;
            let rows = selected
                .iter()
                .enumerate()
                .flat_map(|(stage, rows)| rows.iter().map(move |&row| (stage, row)));
            let mut rows = rows.map(|(stage, row)| (known.len() + stage, row));
            if rows.all(|(stage, row)| kernel.vanishes(system.view(row), stage)) {
                return Some(rules);
            }
        }
        loop {
            let field = primes.next().expect("a suitable prime");
            let rows = selected.iter().map(|rows| rows.iter().copied());
            let Some(image) = Image::new(system, known, field, rows) else {
                continue;
            };
            match image.compare(first) {
                Ordering::Less => {}
                Ordering::Equal => {
                    lifted.extend(&field, &image);
                    break;
                }
                Ordering::Greater => return None,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn system(columns: usize, rows: &[Vec<(usize, Integer)>]) -> System {
        let mut system = System::new(columns);
        for row in rows {
            system.push(&Vector::new(row.iter().cloned())).unwrap();
        }
        system
    }

    fn rules(system: &System) -> Vec<(usize, String)> {
        let quotient = system.solve();
        let stages = &quotient.certificate().stages;
        let rules = stages.iter().flatten();
        rules.map(|r| (r.column, r.value.to_string())).collect()
    }

    /// Coefficients that vanish modulo the first primes mislead discovery in
    /// every possible way. The answer must not change.
    #[test]
    fn misleading_primes() {
        let primes: Vec<Integer> = Primes::new().take(3).map(|f| f.prime().into()).collect();
        let [p, q, _] = primes.as_slice() else {
            unreachable!()
        };
        let one = Integer::ONE;
        let pq = p * q;

        // The rank drops modulo the first prime, and then modulo two primes.
        for lost in [p.clone(), q.clone(), pq.clone()] {
            let all = system(2, &[vec![(1, lost.clone())], vec![(0, lost.clone())]]);
            assert_eq!(rules(&all), [(0, "0".into()), (1, "0".into())]);
        }
        // The greatest column is invisible, so the pivot looks smaller.
        let hidden = system(2, &[vec![(0, one.clone()), (1, p.clone())]]);
        assert_eq!(rules(&hidden), [(1, format!("-1/{p}*e0"))]);
        let hidden = system(2, &[vec![(0, one.clone()), (1, q.clone())]]);
        assert_eq!(rules(&hidden), [(1, format!("-1/{q}*e0"))]);
        // A coefficient of a rule vanishes modulo either prime.
        let sparse = system(2, &[vec![(0, pq.clone()), (1, one.clone())]]);
        assert_eq!(rules(&sparse), [(1, format!("-{pq}*e0"))]);
        // The rows look dependent, and the wrong rule is a small fraction.
        let near = system(
            2,
            &[
                vec![(0, one.clone()), (1, one.clone())],
                vec![(0, &one + p), (1, one.clone())],
            ],
        );
        assert_eq!(rules(&near), [(0, "0".into()), (1, "0".into())]);
        // A class that has a smaller representative than the right one.
        let far = system(2, &[vec![(0, p + &one), (1, -one.clone())]]);
        assert_eq!(rules(&far), [(1, format!("{}*e0", p + &one))]);
    }

    /// Known rules may have a denominator that the first prime divides.
    #[test]
    fn extension_with_a_bad_denominator() {
        let p: Integer = Primes::new().next().unwrap().prime().into();
        let mut all = system(3, &[vec![(0, Integer::ONE), (2, p.clone())]]);
        all.end_stage();
        let first = all.solve();
        all.push(&Vector::new([(1, 1), (0, 1)])).unwrap();
        let second = first.extend(&all).unwrap();
        assert_eq!(second.basis().collect::<Vec<_>>(), [0]);
        assert_eq!(second, all.solve());
    }

    /// The independence check needs another modulus if a pivot is a multiple
    /// of the usual one.
    #[test]
    fn other_moduli() {
        let m = Integer::from(i32::MAX);
        let all = system(
            2,
            &[vec![(0, m.clone()), (1, Integer::from(1))], vec![(0, m)]],
        );
        let quotient = all.solve();
        assert_eq!(quotient.rank(), 2);
        assert!(quotient.certificate().modulus < i32::MAX as u32);
    }
}
