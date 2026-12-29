//! Exact checks of the crossed coherence equations.

use std::fmt;

use super::{CrossedData, Number, Phase};

/// An equation family. Each family is checked on every admissible label.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Law {
    /// Vacuum lines, the identity group element and their symbols are trivial.
    Unit,
    /// Every F block is unitary.
    FUnitarity,
    /// Any two reassociations of four charges agree.
    Pentagon,
    /// Counterclockwise braiding agrees with fusion after the action U.
    HeptagonCounterclockwise,
    /// Clockwise braiding agrees with fusion after the fractionalisation eta.
    HeptagonClockwise,
    /// Eta is a monoidal comparison between successive actions and their product.
    ActionComposition,
    /// The two comparisons for three successive actions agree.
    FractionalisationCocycle,
    /// U makes each group element preserve F.
    FEquivariance,
    /// U and eta make each group element preserve the crossed R.
    BraidEquivariance,
    /// Quantum dimensions agree with fusion, F and the total dimension.
    Dimension,
    /// The trace and cup formulas for a twist agree.
    Twist,
    /// A double exchange agrees with the twists and the action U.
    Ribbon,
    /// Each S block between torus sectors is unitary.
    SectorUnitarity,
    /// Reversing both torus cycles gives crossed charge conjugation.
    SectorConjugation,
    /// The five-step S and T word returns the Gauss phase times S.
    SectorModular,
    /// Fusion after gauging is commutative, associative and unital.
    GaugedFusion,
    /// S from the crossed sectors equals S from balancing after gauging.
    GaugedBalancing,
    /// S is unitary and its square is charge conjugation.
    GaugedUnitarity,
    /// The gauged S and T represent SL(2, Z) up to the Gauss phase.
    GaugedModular,
    /// S diagonalises the gauged fusion rules.
    Verlinde,
}

/// The labels and exact sides of one failed equation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Failure {
    labels: Vec<usize>,
    left: Number,
    right: Number,
}

impl Failure {
    /// Returns the free labels in the order documented by [`CrossedData::verify`].
    pub fn labels(&self) -> &[usize] {
        &self.labels
    }

    /// Returns the exact left side.
    pub fn left(&self) -> Number {
        self.left
    }

    /// Returns the exact right side.
    pub fn right(&self) -> Number {
        self.right
    }
}

/// The outcome for one equation family.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Tally {
    law: Law,
    checked: usize,
    failed: usize,
    first: Option<Failure>,
}

impl Tally {
    /// Returns the equation family.
    pub fn law(&self) -> Law {
        self.law
    }

    /// Returns the number of scalar equations compared.
    pub fn checked(&self) -> usize {
        self.checked
    }

    /// Returns the number of equations whose sides differ.
    pub fn failed(&self) -> usize {
        self.failed
    }

    /// Returns the first failure in label order.
    pub fn first_failure(&self) -> Option<&Failure> {
        self.first.as_ref()
    }
}

/// Exact outcomes, one per equation family, in the order they were checked.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Report {
    tallies: Vec<Tally>,
}

impl Report {
    /// Whether every compared equation holds.
    pub fn holds(&self) -> bool {
        self.tallies.iter().all(|tally| tally.failed == 0)
    }

    /// Returns the total number of scalar equations compared.
    pub fn checked(&self) -> usize {
        self.tallies.iter().map(|tally| tally.checked).sum()
    }

    /// Returns all tallies.
    pub fn tallies(&self) -> &[Tally] {
        &self.tallies
    }

    /// Returns the tally of one family, if it was checked.
    pub fn tally(&self, law: Law) -> Option<&Tally> {
        self.tallies.iter().find(|tally| tally.law == law)
    }

    /// Lists the families with at least one failure.
    pub fn broken(&self) -> Vec<Law> {
        let broken = self.tallies.iter().filter(|tally| tally.failed > 0);
        broken.map(Tally::law).collect()
    }

    pub(super) fn begin(&mut self, law: Law) {
        self.tallies.push(Tally {
            law,
            checked: 0,
            failed: 0,
            first: None,
        });
    }

    /// Compares two exact values under the family most recently begun.
    pub(super) fn compare(
        &mut self,
        labels: &[usize],
        left: impl Into<Number>,
        right: impl Into<Number>,
    ) {
        let (left, right) = (left.into(), right.into());
        let tally = self.tallies.last_mut().expect("a law has begun");
        tally.checked += 1;
        if left != right {
            tally.failed += 1;
            tally.first.get_or_insert_with(|| Failure {
                labels: labels.to_vec(),
                left,
                right,
            });
        }
    }
}

impl fmt::Display for Report {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, tally) in self.tallies.iter().enumerate() {
            if i > 0 {
                f.write_str("\n")?;
            }
            let (law, checked) = (format!("{:?}", tally.law), tally.checked);
            write!(f, "{law:<26}{checked:>6} equations")?;
            if let Some(first) = &tally.first {
                let Failure {
                    labels,
                    left,
                    right,
                } = first;
                write!(
                    f,
                    ", {} fail, first at {labels:?} with {left} against {right}",
                    tally.failed
                )?;
            }
        }
        Ok(())
    }
}

impl CrossedData {
    /// Checks every coherence law for a crossed braided category.
    ///
    /// The nine families together say that F is a unitary associator, that U
    /// and eta define a monoidal group action on it and that R is a crossed
    /// braiding compatible with that action. Equality is exact.
    ///
    /// Failure labels are listed in these orders. The group elements `g`, `h`
    /// and `k` are arguments, and other letters are charges.
    ///
    /// | Law | Labels |
    /// |---|---|
    /// | `Unit` | the labels of the symbol |
    /// | `FUnitarity` | `a, b, c, d, e, e'` |
    /// | `Pentagon` | `a, b, c, d, e, f, g, k, l` with total charge `e` |
    /// | `HeptagonCounterclockwise`, `HeptagonClockwise` | `a, b, c, d, e, g` |
    /// | `ActionComposition` | `k, l, a, b, c` |
    /// | `FractionalisationCocycle` | `x, g, h, k` |
    /// | `FEquivariance` | `k, a, b, c, d, e, f` |
    /// | `BraidEquivariance` | `k, a, b, c` |
    pub fn verify(&self) -> Report {
        let mut report = Report::default();
        self.check_units(&mut report);
        self.check_unitarity(&mut report);
        self.check_pentagon(&mut report);
        self.check_counterclockwise(&mut report);
        self.check_clockwise(&mut report);
        self.check_action(&mut report);
        self.check_equivariance(&mut report);
        report
    }

    fn check_units(&self, report: &mut Report) {
        let fusion = self.fusion();
        let order = fusion.group().order();
        report.begin(Law::Unit);
        for labels in fusion.squares() {
            if labels[..3].contains(&0) {
                report.compare(&labels, self.f(labels), Phase::ONE);
            }
        }
        for [a, b, c] in fusion.vertices() {
            if a == 0 || b == 0 {
                report.compare(&[a, b, c], self.r(a, b, c), Phase::ONE);
            }
            for k in 0..order {
                if a == 0 || b == 0 || k == 0 {
                    report.compare(&[k, a, b, c], self.u(k, a, b, c), Phase::ONE);
                }
            }
        }
        for x in 0..fusion.charge_count() {
            for g in 0..order {
                for h in 0..order {
                    if x == 0 || g == 0 || h == 0 {
                        report.compare(&[x, g, h], self.eta(x, g, h), Phase::ONE);
                    }
                }
            }
        }
    }

    fn check_unitarity(&self, report: &mut Report) {
        let fusion = self.fusion();
        let n = fusion.charge_count();
        report.begin(Law::FUnitarity);
        for [a, b, e] in fusion.vertices() {
            for c in 0..n {
                for &d in fusion.channels(e, c) {
                    for &other in fusion.channels(a, b) {
                        if !fusion.allows(other, c, d) {
                            continue;
                        }
                        let product = fusion.channels(b, c).iter().map(|&f| {
                            self.f([a, b, c, d, e, f]) * self.f([a, b, c, d, other, f]).conjugate()
                        });
                        let expected = Number::from(i32::from(e == other));
                        report.compare(&[a, b, c, d, e, other], product.sum::<Number>(), expected);
                    }
                }
            }
        }
    }

    /// Paths `(((ab)c)d)` with intermediates `f, g` and `(a(b(cd)))` with
    /// intermediates `l, k`. The short path is zero when `f x l` lacks the
    /// total charge, and the long path must then cancel.
    fn check_pentagon(&self, report: &mut Report) {
        let fusion = self.fusion();
        let n = fusion.charge_count();
        report.begin(Law::Pentagon);
        for [a, b, c, g, f, _] in unique_left(&fusion.squares()) {
            for d in 0..n {
                for &e in fusion.channels(g, d) {
                    for &l in fusion.channels(c, d) {
                        for &k in fusion.channels(b, l) {
                            if !fusion.allows(a, k, e) {
                                continue;
                            }
                            let short = self.f([f, c, d, e, g, l]) * self.f([a, b, l, e, f, k]);
                            let long = fusion.channels(b, c).iter().map(|&h| {
                                self.f([a, b, c, g, f, h])
                                    * self.f([a, h, d, e, g, k])
                                    * self.f([b, c, d, k, h, l])
                            });
                            report.compare(
                                &[a, b, c, d, e, f, g, k, l],
                                short,
                                long.sum::<Number>(),
                            );
                        }
                    }
                }
            }
        }
    }

    fn check_counterclockwise(&self, report: &mut Report) {
        let fusion = self.fusion();
        report.begin(Law::HeptagonCounterclockwise);
        for [a, c, e] in fusion.vertices() {
            let k = fusion.grade(c);
            let a_ = fusion.pull(k, a);
            for b in 0..fusion.charge_count() {
                let b_ = fusion.pull(k, b);
                for &d in fusion.channels(e, b_) {
                    for &g in fusion.channels(b, c) {
                        if !fusion.allows(a, g, d) {
                            continue;
                        }
                        let left =
                            self.f([a, c, b_, d, e, g]) * (self.r(a, c, e) * self.r(b, c, g));
                        let channels = fusion.channels(a, b).iter();
                        let right = channels.filter(|&&f| fusion.allows(f, c, d)).map(|&f| {
                            self.f([c, a_, b_, d, e, fusion.pull(k, f)])
                                * (self.u(k, a, b, f) * self.r(f, c, d))
                                * self.f([a, b, c, d, f, g])
                        });
                        report.compare(&[a, b, c, d, e, g], left, right.sum::<Number>());
                    }
                }
            }
        }
    }

    fn check_clockwise(&self, report: &mut Report) {
        let fusion = self.fusion();
        report.begin(Law::HeptagonClockwise);
        for [c, a, e] in fusion.vertices() {
            let g_ = fusion.grade(a);
            let c1 = fusion.pull(g_, c);
            for b in 0..fusion.charge_count() {
                let h_ = fusion.grade(b);
                let c2 = fusion.pull(h_, c1);
                for &d in fusion.channels(e, b) {
                    for &g in fusion.channels(c1, b) {
                        if !fusion.allows(a, g, d) {
                            continue;
                        }
                        let braids = self.r(c, a, e) * self.r(c1, b, g);
                        let left = self.f([a, c1, b, d, e, g]) * braids.inverse();
                        let channels = fusion.channels(a, b).iter();
                        let right = channels.filter(|&&f| fusion.allows(c, f, d)).map(|&f| {
                            self.f([c, a, b, d, e, f])
                                * (self.eta(c, g_, h_) * self.r(c, f, d).inverse())
                                * self.f([a, b, c2, d, f, g])
                        });
                        report.compare(&[a, b, c, d, e, g], left, right.sum::<Number>());
                    }
                }
            }
        }
    }

    fn check_action(&self, report: &mut Report) {
        let fusion = self.fusion();
        let group = fusion.group();
        let elements = 0..group.order();
        report.begin(Law::ActionComposition);
        for k in elements.clone() {
            for l in elements.clone() {
                for [a, b, c] in fusion.vertices() {
                    let [a_, b_, c_] = [a, b, c].map(|x| fusion.pull(k, x));
                    let steps = self.u(l, a_, b_, c_) * self.u(k, a, b, c);
                    let left = self.eta(a, k, l) * self.eta(b, k, l) * steps;
                    let right = self.u(group.product(k, l), a, b, c) * self.eta(c, k, l);
                    report.compare(&[k, l, a, b, c], left, right);
                }
            }
        }
        report.begin(Law::FractionalisationCocycle);
        for x in 0..fusion.charge_count() {
            for g in elements.clone() {
                for h in elements.clone() {
                    for k in elements.clone() {
                        let left =
                            self.eta(fusion.pull(g, x), h, k) * self.eta(x, g, group.product(h, k));
                        let right = self.eta(x, g, h) * self.eta(x, group.product(g, h), k);
                        report.compare(&[x, g, h, k], left, right);
                    }
                }
            }
        }
    }

    fn check_equivariance(&self, report: &mut Report) {
        let fusion = self.fusion();
        let group = fusion.group();
        report.begin(Law::FEquivariance);
        for k in 0..group.order() {
            for labels in fusion.squares() {
                let moved @ [a, b, c, d, e, f] = labels.map(|x| fusion.act(k, x));
                let left = self.u(k, a, b, e) * self.u(k, e, c, d);
                let right = self.u(k, b, c, f) * self.u(k, a, f, d);
                let [p, q, r, s, t, v] = labels;
                report.compare(
                    &[k, p, q, r, s, t, v],
                    self.f(moved) * left,
                    self.f(labels) * right,
                );
            }
        }
        report.begin(Law::BraidEquivariance);
        for k in 0..group.order() {
            for [a, b, c] in fusion.vertices() {
                let h = fusion.grade(b);
                let [ka, kb, kc] = [a, b, c].map(|x| fusion.act(k, x));
                let pulled = fusion.act(k, fusion.pull(h, a));
                let left = self.eta(ka, group.conjugate(k, h), k)
                    * self.u(k, kb, pulled, kc)
                    * self.r(ka, kb, kc);
                let right = self.eta(ka, k, h) * self.r(a, b, c) * self.u(k, ka, kb, kc);
                report.compare(&[k, a, b, c], left, right);
            }
        }
    }
}

/// Keeps one entry per row `(a, b, c, d, e)` of each F block.
fn unique_left(squares: &[[usize; 6]]) -> Vec<[usize; 6]> {
    let mut rows = squares.to_vec();
    rows.dedup_by_key(|labels| [labels[0], labels[1], labels[2], labels[3], labels[4]]);
    rows
}
