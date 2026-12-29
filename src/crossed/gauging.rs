//! Modular data of the anyon theory obtained by gauging an order-two symmetry.

use super::{CrossedError, CrossedModular, Law, Number, Phase, Report};

/// Exact fusion multiplicities, twists and S matrix of an anyon theory.
///
/// Label 0 is the vacuum. Values can be constructed by [`gauge`], or from
/// reference theories through [`ising`](Self::ising), [`product`](Self::product)
/// and [`conjugate`](Self::conjugate).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModularData {
    dimensions: Vec<Number>,
    twists: Vec<Phase>,
    /// Multiplicities indexed by `[a][b][c]`.
    fusion: Vec<Vec<Vec<usize>>>,
    s: Vec<Vec<Number>>,
}

impl ModularData {
    /// Returns the Ising theory whose vortex has twist `zeta^nu`.
    ///
    /// The labels are the vacuum, the vortex and the fermion. For `nu` equal
    /// to 3, 5, 11 or 13 the vortex has Frobenius-Schur indicator -1.
    /// Returns `None` unless `nu` is odd.
    pub fn ising(nu: i32) -> Option<Self> {
        if nu % 2 == 0 {
            return None;
        }
        let (one, zero) = (Number::ONE, Number::ZERO);
        let root = Number::sqrt_two_power(1);
        let half = Number::sqrt_two_power(-2);
        let rows = [[one, root, one], [root, zero, -root], [one, -root, one]];
        let fusion = [
            [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
            [[0, 1, 0], [1, 0, 1], [0, 1, 0]],
            [[0, 0, 1], [0, 1, 0], [1, 0, 0]],
        ];
        Some(Self {
            dimensions: vec![one, root, one],
            twists: vec![Phase::ONE, Phase::new(nu), Phase::MINUS_ONE],
            fusion: fusion
                .map(|row| row.map(|channels| channels.to_vec()).to_vec())
                .to_vec(),
            s: rows
                .map(|row| row.map(|entry| entry * half).to_vec())
                .to_vec(),
        })
    }

    /// Returns two decoupled layers. The pair `(a, b)` has label `a * n + b`,
    /// where `n` is the number of charges in `other`.
    pub fn product(&self, other: &Self) -> Self {
        let pairs: Vec<_> = (0..self.rank())
            .flat_map(|a| (0..other.rank()).map(move |b| (a, b)))
            .collect();
        let dimensions = pairs
            .iter()
            .map(|&(a, b)| self.dimensions[a] * other.dimensions[b])
            .collect();
        Self {
            dimensions,
            twists: pairs
                .iter()
                .map(|&(a, b)| self.twists[a] * other.twists[b])
                .collect(),
            fusion: table(&pairs, |&(a, x), &(b, y)| {
                pairs
                    .iter()
                    .map(|&(c, z)| self.fusion[a][b][c] * other.fusion[x][y][z])
                    .collect()
            }),
            s: table(&pairs, |&(a, x), &(b, y)| self.s[a][b] * other.s[x][y]),
        }
    }

    /// Returns the mirror image.
    pub fn conjugate(&self) -> Self {
        Self {
            twists: self.twists.iter().map(|t| t.inverse()).collect(),
            s: self
                .s
                .iter()
                .map(|row| row.iter().map(|x| x.conjugate()).collect())
                .collect(),
            ..self.clone()
        }
    }

    /// Returns the number of simple charges.
    pub fn rank(&self) -> usize {
        self.twists.len()
    }

    /// Returns the quantum dimension of `a`.
    pub fn dimension(&self, a: usize) -> Number {
        self.dimensions[a]
    }

    /// Returns the twist of `a`.
    pub fn twist(&self, a: usize) -> Phase {
        self.twists[a]
    }

    /// Returns the multiplicity of `c` in `a x b`.
    pub fn multiplicity(&self, a: usize, b: usize, c: usize) -> usize {
        self.fusion[a][b][c]
    }

    /// Returns an entry of the S matrix.
    pub fn s(&self, a: usize, b: usize) -> Number {
        self.s[a][b]
    }

    /// Whether sending `a` to `names[a]` identifies all data with `other`.
    pub fn matches(&self, other: &Self, names: &[usize]) -> bool {
        let n = self.rank();
        let mut image = names.to_vec();
        image.sort_unstable();
        if other.rank() != n || !image.into_iter().eq(0..n) {
            return false;
        }
        (0..n).all(|a| {
            self.dimensions[a] == other.dimensions[names[a]]
                && self.twists[a] == other.twists[names[a]]
                && (0..n).all(|b| {
                    self.s[a][b] == other.s[names[a]][names[b]]
                        && (0..n).all(|c| {
                            self.fusion[a][b][c] == other.fusion[names[a]][names[b]][names[c]]
                        })
                })
        })
    }

    /// Checks fusion, balancing, unitarity, the modular relations and the
    /// Verlinde formula. The latter is compared without dividing by S entries.
    pub fn verify(&self) -> Report {
        let n = self.rank();
        let mut report = Report::default();
        let delta = |holds: bool| Number::from(i32::from(holds));
        let whole = |value: usize| Number::new([value as i128, 0, 0, 0, 0, 0, 0, 0], 0);

        report.begin(Law::GaugedFusion);
        for a in 0..n {
            for b in 0..n {
                report.compare(&[0, a, b], whole(self.fusion[0][a][b]), delta(a == b));
                for c in 0..n {
                    let (ab, ba) = (self.fusion[a][b][c], self.fusion[b][a][c]);
                    report.compare(&[a, b, c], whole(ab), whole(ba));
                    for d in 0..n {
                        let left: usize = (0..n)
                            .map(|e| self.fusion[a][b][e] * self.fusion[e][c][d])
                            .sum();
                        let right: usize = (0..n)
                            .map(|f| self.fusion[b][c][f] * self.fusion[a][f][d])
                            .sum();
                        report.compare(&[a, b, c, d], whole(left), whole(right));
                    }
                }
            }
        }

        report.begin(Law::GaugedBalancing);
        for a in 0..n {
            // Balancing determines S on the dual of a from the fusion a x b.
            let dual = (0..n).find(|&b| self.fusion[a][b][0] == 1);
            for b in 0..n {
                let channels = (0..n)
                    .map(|c| self.dimensions[c] * whole(self.fusion[a][b][c]) * self.twists[c]);
                let ends = (self.twists[a] * self.twists[b]).inverse();
                let value = channels.sum::<Number>() * ends * self.s[0][0];
                let s = dual.map_or(Number::ZERO, |dual| self.s[dual][b]);
                report.compare(&[a, b], s, value);
            }
        }

        report.begin(Law::GaugedUnitarity);
        for a in 0..n {
            for b in 0..n {
                let inner = (0..n).map(|x| self.s[a][x] * self.s[b][x].conjugate());
                report.compare(&[a, b], inner.sum::<Number>(), delta(a == b));
                let square = (0..n).map(|x| self.s[a][x] * self.s[x][b]);
                let dual = whole(self.fusion[a][b][0]);
                report.compare(&[a, b], square.sum::<Number>(), dual);
            }
        }

        report.begin(Law::GaugedModular);
        let gauss: Number = (0..n)
            .map(|a| self.dimensions[a] * self.dimensions[a] * self.twists[a])
            .sum();
        let gauss = gauss * self.s[0][0];
        for a in 0..n {
            for b in 0..n {
                let word = (0..n).map(|x| self.s[a][x] * self.twists[x] * self.s[x][b]);
                let word = word.sum::<Number>() * (self.twists[a] * self.twists[b]);
                report.compare(&[a, b], word, gauss * self.s[a][b]);
            }
        }

        report.begin(Law::Verlinde);
        for a in 0..n {
            for b in 0..n {
                for x in 0..n {
                    let sum = (0..n).map(|c| whole(self.fusion[a][b][c]) * self.s[c][x]);
                    let right = self.s[0][x] * sum.sum::<Number>();
                    report.compare(&[a, b, x], self.s[a][x] * self.s[b][x], right);
                }
            }
        }
        report
    }
}

/// A charge of the gauged theory. It is an orbit of charges and defects,
/// carrying a projective character when the symmetry fixes the orbit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GaugedCharge {
    orbit: Vec<usize>,
    generator: Option<Phase>,
}

impl GaugedCharge {
    /// Returns the orbit in increasing order.
    pub fn orbit(&self) -> &[usize] {
        &self.orbit
    }

    /// Returns the value of the character on the generator. A two-element
    /// orbit has trivial stabiliser and returns `None`.
    pub fn character(&self) -> Option<Phase> {
        self.generator
    }

    fn at(&self, g: usize) -> Phase {
        match (g, self.generator) {
            (1, Some(value)) => value,
            _ => Phase::ONE,
        }
    }
}

/// Gauges an order-two symmetry.
///
/// Charges are ordered by the least element of their orbit. A fixed charge
/// `x` gives two characters whose value on the generator squares to
/// `eta_x(1, 1)`. The root with the smaller argument in `[0, 2 pi)` is first.
/// Fusion multiplicities are the dimensions of the invariant vertex spaces,
/// computed by averaging traces of U. The S matrix averages the Hopf links of
/// the crossed theory. See [Barkeshli, Bonderson, Cheng and Wang][paper],
/// Section VIII.
///
/// # Errors
///
/// The group must have order two. Each `eta_x(1, 1)` on a fixed charge needs
/// a square root among the sixteenth roots of unity. The average trace must be
/// a nonnegative integer, which holds for coherent data.
///
/// [paper]: https://arxiv.org/abs/1410.4540
pub fn gauge(theory: &CrossedModular) -> Result<(Vec<GaugedCharge>, ModularData), CrossedError> {
    let data = theory.data();
    let fusion = data.fusion();
    if fusion.group().order() != 2 {
        return Err(CrossedError::GaugingUnsupported);
    }

    let mut charges = Vec::new();
    for a in 0..fusion.charge_count() {
        let image = fusion.act(1, a);
        if image == a {
            let eta = data.eta(a, 1, 1).exponent();
            if eta % 2 == 1 {
                return Err(CrossedError::GaugingUnsupported);
            }
            let root = Phase::new(i32::from(eta / 2));
            charges.extend([root, root * Phase::MINUS_ONE].map(|value| GaugedCharge {
                orbit: vec![a],
                generator: Some(value),
            }));
        } else if a < image {
            charges.push(GaugedCharge {
                orbit: vec![a, image],
                generator: None,
            });
        }
    }

    let half = Number::sqrt_two_power(-2);
    let mut multiplicities = Vec::with_capacity(charges.len());
    for a in &charges {
        let mut plane = Vec::with_capacity(charges.len());
        for b in &charges {
            let mut row = Vec::with_capacity(charges.len());
            for c in &charges {
                row.push(invariants(theory, [a, b, c])?);
            }
            plane.push(row);
        }
        multiplicities.push(plane);
    }

    let s = table(&charges, |a, b| {
        let mut sum = Number::ZERO;
        for &x in &a.orbit {
            for &y in &b.orbit {
                if let Some(link) = theory.link(x, y) {
                    let (g, h) = (fusion.grade(x), fusion.grade(y));
                    // The conjugate of the character carried by a.
                    let dual = (data.u(h, x, fusion.dual(x), 0) * a.at(h)).inverse();
                    sum = sum + link * (dual * b.at(g));
                }
            }
        }
        sum * half
    });
    let sizes = charges.iter().map(|a| {
        let size = Number::from(a.orbit.len() as i32);
        theory.dimension(a.orbit[0]) * size
    });
    let twists = charges.iter().map(|a| {
        let x = a.orbit[0];
        theory.twist(x) * a.at(fusion.grade(x))
    });
    let modular = ModularData {
        dimensions: sizes.collect(),
        twists: twists.collect(),
        fusion: multiplicities,
        s,
    };
    Ok((charges, modular))
}

/// Dimension of the invariant vertices from the orbits of a and b to that of c.
fn invariants(theory: &CrossedModular, abc: [&GaugedCharge; 3]) -> Result<usize, CrossedError> {
    let data = theory.data();
    let fusion = data.fusion();
    let [a, b, c] = abc;
    let mut trace = Number::ZERO;
    for k in 0..2 {
        let character = a.at(k) * b.at(k) * c.at(k).inverse();
        for &x in &a.orbit {
            for &y in &b.orbit {
                for &z in &c.orbit {
                    let fixed = [x, y, z].iter().all(|&v| fusion.act(k, v) == v);
                    if fixed && fusion.allows(x, y, z) {
                        trace = trace + Number::from(character * data.u(k, x, y, z));
                    }
                }
            }
        }
    }
    // At most two pairs of labels for each of the four fusion entries.
    (0..=8)
        .find(|&count| trace == Number::from(2 * count))
        .map(|count| count as usize)
        .ok_or(CrossedError::GaugingTrace)
}

fn table<T, U>(labels: &[T], entry: impl Fn(&T, &T) -> U) -> Vec<Vec<U>> {
    let row = |a| labels.iter().map(|b| entry(a, b)).collect();
    labels.iter().map(row).collect()
}
