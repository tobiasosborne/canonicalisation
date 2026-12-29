//! Twists and torus sectors of a crossed braided category.

use super::{CrossedData, CrossedError, Law, Number, Phase, Report};

/// Crossed data together with chosen quantum dimensions and derived twists.
///
/// The sector labelled `(g, h)` has a basis of the charges of grade `g` that
/// `h` fixes. Its S matrix maps to the sector `(h, g^-1)`, and T maps to
/// `(g, gh)`. The signs and phases follow [Barkeshli, Bonderson, Cheng and
/// Wang][paper], Section VII. The group must be abelian.
///
/// [paper]: https://arxiv.org/abs/1410.4540
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CrossedModular {
    data: CrossedData,
    dimensions: Vec<Number>,
    /// The total dimension of grade zero is `sqrt(2)^log_total`.
    log_total: i32,
    schur: Vec<Phase>,
    twists: Vec<Phase>,
}

impl CrossedModular {
    /// Attaches quantum dimensions and computes each twist from `R^{a a*}_1`.
    ///
    /// The dimensions select the spherical structure. The consistency of this
    /// choice and of the resulting twists is tested by [`verify`](Self::verify).
    ///
    /// # Errors
    ///
    /// The group must be abelian. There must be one small dimension per
    /// charge, and each must turn the vacuum entry of `F^{a a* a}` into a phase.
    /// The squared total dimension of grade zero must be a power of two.
    pub fn new(data: CrossedData, dimensions: Vec<Number>) -> Result<Self, CrossedError> {
        let fusion = data.fusion();
        let n = fusion.charge_count();
        if !fusion.group().is_abelian() {
            return Err(CrossedError::NonabelianGroup);
        }
        if dimensions.len() != n {
            return Err(CrossedError::Dimension { charge: None });
        }
        let mut schur = Vec::with_capacity(n);
        let mut twists = Vec::with_capacity(n);
        for (a, &dimension) in dimensions.iter().enumerate() {
            let dual = fusion.dual(a);
            let cup = data.f([a, dual, a, a, 0, 0]);
            let indicator = Some(dimension)
                .filter(Number::is_small)
                .and_then(|dimension| (dimension * cup).phase())
                .ok_or(CrossedError::Dimension { charge: Some(a) })?;
            let g = fusion.grade(a);
            let eta = data.eta(a, g, fusion.group().inverse(g));
            schur.push(indicator);
            twists.push((eta * indicator * data.r(a, dual, 0)).inverse());
        }
        let anyons = (0..n).filter(|&a| fusion.grade(a) == 0);
        let total: Number = anyons.map(|a| dimensions[a] * dimensions[a]).sum();
        let log_total = (0..64)
            .find(|&power| total == Number::sqrt_two_power(2 * power))
            .ok_or(CrossedError::TotalDimension)?;
        Ok(Self {
            data,
            dimensions,
            log_total,
            schur,
            twists,
        })
    }

    /// Returns the underlying crossed data.
    pub fn data(&self) -> &CrossedData {
        &self.data
    }

    /// Returns the quantum dimension of `a`.
    pub fn dimension(&self, a: usize) -> Number {
        self.dimensions[a]
    }

    /// Returns the inverse total dimension of grade zero.
    pub fn inverse_total(&self) -> Number {
        Number::sqrt_two_power(-self.log_total)
    }

    /// Returns the phase of `F^{a a* a}_a` at the vacuum. For a self-dual
    /// charge this is its Frobenius-Schur indicator and is gauge invariant.
    pub fn schur(&self, a: usize) -> Phase {
        self.schur[a]
    }

    /// Returns the twist of `a`. For a defect it depends on the symmetry gauge.
    pub fn twist(&self, a: usize) -> Phase {
        self.twists[a]
    }

    /// Lists the charges of grade `g` fixed by `h`, in increasing order.
    pub fn sector(&self, g: usize, h: usize) -> Vec<usize> {
        let fusion = self.data.fusion();
        (0..fusion.charge_count())
            .filter(|&a| fusion.grade(a) == g && fusion.act(h, a) == a)
            .collect()
    }

    /// Returns the Hopf link of `a` and `b`, divided by the total dimension.
    /// Returns `None` if either loop changes its charge around the other.
    pub fn link(&self, a: usize, b: usize) -> Option<Number> {
        let fusion = self.data.fusion();
        let (g, h) = (fusion.grade(a), fusion.grade(b));
        if fusion.act(h, a) != a || fusion.act(g, b) != b {
            return None;
        }
        let dual = fusion.dual(a);
        let terms = fusion
            .channels(dual, b)
            .iter()
            .map(|&c| self.dimensions[c] * (self.data.r(b, dual, c) * self.data.r(dual, b, c)));
        Some(terms.sum::<Number>() * self.inverse_total())
    }

    /// Returns the S block of the sector `(g, h)`. Rows run over
    /// `sector(g, h)` and columns over `sector(h, g)`.
    pub fn s(&self, g: usize, h: usize) -> Vec<Vec<Number>> {
        let fusion = self.data.fusion();
        let columns = self.sector(h, g);
        let row = |a: usize| {
            let cup = self.data.u(h, a, fusion.dual(a), 0).inverse();
            let entries = columns.iter().map(|&b| {
                let link = self.link(a, b).expect("sector charges are invariant");
                link * cup
            });
            entries.collect()
        };
        self.sector(g, h).into_iter().map(row).collect()
    }

    /// Returns the diagonal of T on the sector `(g, h)`.
    pub fn t(&self, g: usize, h: usize) -> Vec<Phase> {
        let sector = self.sector(g, h).into_iter();
        sector
            .map(|a| self.data.eta(a, g, h) * self.twists[a])
            .collect()
    }

    /// Checks the dimensions, twists, ribbon law and crossed modular relations.
    ///
    /// The relations are consequences of the coherence laws and modularity of
    /// grade zero. Checking them tests the derived tables independently.
    pub fn verify(&self) -> Report {
        let mut report = Report::default();
        self.check_dimensions(&mut report);
        self.check_twists(&mut report);
        self.check_sectors(&mut report);
        report
    }

    fn check_dimensions(&self, report: &mut Report) {
        let fusion = self.data.fusion();
        let n = fusion.charge_count();
        report.begin(Law::Dimension);
        for a in 0..n {
            for b in 0..n {
                let sum = fusion.channels(a, b).iter().map(|&c| self.dimensions[c]);
                let product = self.dimensions[a] * self.dimensions[b];
                report.compare(&[a, b], product, sum.sum::<Number>());
            }
        }
        for g in 0..fusion.group().order() {
            let grade = (0..n).filter(|&a| fusion.grade(a) == g);
            let squares: Number = grade.map(|a| self.dimensions[a] * self.dimensions[a]).sum();
            report.compare(&[g], squares, Number::sqrt_two_power(2 * self.log_total));
        }
    }

    fn check_twists(&self, report: &mut Report) {
        let data = &self.data;
        let fusion = data.fusion();
        let group = fusion.group();
        report.begin(Law::Twist);
        for (a, &twist) in self.twists.iter().enumerate() {
            let trace = fusion.channels(a, a).iter();
            let trace: Number = trace.map(|&c| self.dimensions[c] * data.r(a, a, c)).sum();
            report.compare(&[a], trace, self.dimensions[a] * twist);
            let dual = fusion.dual(a);
            let cup = data.u(fusion.grade(a), a, dual, 0) * self.schur[a];
            report.compare(&[a], cup, twist * data.r(dual, a, 0));
        }
        report.begin(Law::Ribbon);
        for [a, b, c] in fusion.vertices() {
            let (g, h) = (fusion.grade(a), fusion.grade(b));
            let pulled = fusion.pull(h, a);
            let conjugate = group.conjugate(group.inverse(h), g);
            let exchange = data.r(b, pulled, c) * data.r(a, b, c);
            let eta = data.eta(a, g, h) * data.eta(b, h, conjugate);
            report.compare(
                &[a, b, c],
                exchange * self.twists[a] * self.twists[b] * eta,
                self.twists[c] * data.u(group.product(g, h), a, b, c),
            );
        }
    }

    fn check_sectors(&self, report: &mut Report) {
        let data = &self.data;
        let fusion = data.fusion();
        let group = fusion.group();
        let sectors: Vec<_> = (0..group.order())
            .flat_map(|g| (0..group.order()).map(move |h| (g, h)))
            .collect();
        report.begin(Law::SectorUnitarity);
        for &(g, h) in &sectors {
            let (s, rows) = (self.s(g, h), self.sector(g, h));
            // A nonsquare isometry fails this comparison.
            report.compare(&[g, h], count(rows.len()), count(self.sector(h, g).len()));
            for (i, &a) in rows.iter().enumerate() {
                for (j, &b) in rows.iter().enumerate() {
                    let pairs = s[i].iter().zip(&s[j]);
                    let inner: Number = pairs.map(|(&x, &y)| x * y.conjugate()).sum();
                    report.compare(&[g, h, a, b], inner, count(usize::from(i == j)));
                }
            }
        }
        report.begin(Law::SectorConjugation);
        for &(g, h) in &sectors {
            let back = group.inverse(h);
            let (s, reverse) = (self.s(g, h), self.s(back, g));
            let duals = self.sector(back, g);
            for (i, a) in self.sector(g, h).into_iter().enumerate() {
                for (j, b) in self.sector(h, g).into_iter().enumerate() {
                    let dual = fusion.dual(b);
                    let row = duals.iter().position(|&x| x == dual);
                    let row = row.expect("duality preserves the fixed charges");
                    let turn = data.u(g, dual, b, 0) * data.eta(b, g, group.inverse(g));
                    let right = reverse[row][i].conjugate() * turn.inverse();
                    report.compare(&[g, h, a, b], s[i][j], right);
                }
            }
        }
        report.begin(Law::SectorModular);
        let anyons = (0..fusion.charge_count()).filter(|&a| fusion.grade(a) == 0);
        let gauss: Number = anyons
            .map(|a| self.dimensions[a] * self.dimensions[a] * self.twists[a])
            .sum();
        let gauss = gauss * self.inverse_total();
        for &(g, h) in &sectors {
            let gh = group.product(g, h);
            let (first, second) = (self.s(g, gh), self.s(gh, h));
            let (left, middle) = (self.t(g, h), self.t(gh, group.inverse(g)));
            let right = self.t(h, group.inverse(gh));
            let s = self.s(g, h);
            for (i, a) in self.sector(g, h).into_iter().enumerate() {
                for (j, b) in self.sector(h, g).into_iter().enumerate() {
                    let paths = middle.iter().enumerate();
                    let word: Number = paths.map(|(x, &t)| first[i][x] * t * second[x][j]).sum();
                    report.compare(&[g, h, a, b], word * (left[i] * right[j]), gauss * s[i][j]);
                }
            }
        }
    }
}

fn count(value: usize) -> Number {
    Number::new([value as i128, 0, 0, 0, 0, 0, 0, 0], 0)
}
