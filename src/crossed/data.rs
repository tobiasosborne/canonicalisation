//! Skeletal F, R, U and eta symbols on validated crossed fusion rules.

use std::collections::HashMap;

use super::{CrossedError, CrossedFusion, Number, Phase};

/// Unitary skeletal data for a multiplicity-free crossed braided category.
///
/// The conventions are those of [Barkeshli, Bonderson, Cheng and Wang][paper].
/// Tables contain exactly the entries allowed by fusion. Other F entries are zero.
///
/// - `f([a, b, c, d, e, f])` maps the left path through `e` to the right path through `f`.
/// - `r(a, b, c)` exchanges `a` and `b` in channel `c`. The charge of grade `h`
///   is `b`, and its partner after the exchange is `h^-1 a`.
/// - `u(k, a, b, c)` is the action of `k` on the vertex with *output* labels `a, b, c`.
/// - `eta(x, g, h)` compares the successive actions of `g` and `h` on `x` with that of `gh`.
///
/// [paper]: https://arxiv.org/abs/1410.4540
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CrossedData {
    fusion: CrossedFusion,
    f: HashMap<[usize; 6], Number>,
    r: HashMap<[usize; 3], Phase>,
    u: HashMap<[usize; 4], Phase>,
    eta: Vec<Phase>,
}

impl CrossedData {
    /// Tabulates symbols on their admissible labels.
    ///
    /// This fixes the shape of the tables. It does not test a coherence law.
    /// Call [`verify`](Self::verify) for that.
    ///
    /// # Errors
    ///
    /// Each F entry needs numerators at most `2^16` in modulus and a
    /// denominator dividing `2^16`. This bound rules out overflow in `verify`.
    pub fn new(
        fusion: CrossedFusion,
        f: impl Fn([usize; 6]) -> Number,
        r: impl Fn(usize, usize, usize) -> Phase,
        u: impl Fn(usize, usize, usize, usize) -> Phase,
        eta: impl Fn(usize, usize, usize) -> Phase,
    ) -> Result<Self, CrossedError> {
        let order = fusion.group().order();
        let mut f_table = HashMap::new();
        for labels in fusion.squares() {
            let value = f(labels);
            if !value.is_small() {
                return Err(CrossedError::EntryTooLarge { labels });
            }
            f_table.insert(labels, value);
        }
        let vertices = fusion.vertices();
        let r = vertices.iter().map(|&[a, b, c]| ([a, b, c], r(a, b, c)));
        let r = r.collect();
        let u = (0..order)
            .flat_map(|k| vertices.iter().map(move |&[a, b, c]| [k, a, b, c]))
            .map(|labels @ [k, a, b, c]| (labels, u(k, a, b, c)))
            .collect();
        let eta = (0..fusion.charge_count())
            .flat_map(|x| (0..order).flat_map(move |g| (0..order).map(move |h| (x, g, h))))
            .map(|(x, g, h)| eta(x, g, h))
            .collect();
        Ok(Self {
            fusion,
            f: f_table,
            r,
            u,
            eta,
        })
    }

    /// Returns the fusion rules, grading and action on charges.
    pub fn fusion(&self) -> &CrossedFusion {
        &self.fusion
    }

    /// Returns an F entry. Entries forbidden by fusion are zero.
    pub fn f(&self, labels: [usize; 6]) -> Number {
        self.f.get(&labels).copied().unwrap_or(Number::ZERO)
    }

    /// Returns `R^{ab}_c`.
    ///
    /// # Panics
    ///
    /// Panics if `c` does not occur in `a x b`.
    pub fn r(&self, a: usize, b: usize, c: usize) -> Phase {
        self.r[&[a, b, c]]
    }

    /// Returns `U_k(a, b; c)`.
    ///
    /// # Panics
    ///
    /// Panics if `c` does not occur in `a x b` or `k` is outside the group.
    pub fn u(&self, k: usize, a: usize, b: usize, c: usize) -> Phase {
        self.u[&[k, a, b, c]]
    }

    /// Returns `eta_x(g, h)`.
    ///
    /// # Panics
    ///
    /// Panics if a label is out of range.
    pub fn eta(&self, x: usize, g: usize, h: usize) -> Phase {
        let order = self.fusion.group().order();
        assert!(g < order && h < order, "group element out of range");
        self.eta[(x * order + g) * order + h]
    }

    /// Replaces the data by a new choice on the same fusion rules.
    fn rebuild(
        &self,
        f: impl Fn([usize; 6]) -> Number,
        r: impl Fn(usize, usize, usize) -> Phase,
        u: impl Fn(usize, usize, usize, usize) -> Phase,
        eta: impl Fn(usize, usize, usize) -> Phase,
    ) -> Result<Self, CrossedError> {
        Self::new(self.fusion.clone(), f, r, u, eta)
    }

    /// Changes each vertex basis vector `|a, b; c>` by the phase `gamma(a, b, c)`.
    ///
    /// # Errors
    ///
    /// The vacuum vertices must keep phase one so that units remain strict.
    pub fn vertex_gauge(
        &self,
        gamma: impl Fn(usize, usize, usize) -> Phase,
    ) -> Result<Self, CrossedError> {
        let fusion = &self.fusion;
        for a in 0..fusion.charge_count() {
            if gamma(a, 0, a) != Phase::ONE || gamma(0, a, a) != Phase::ONE {
                return Err(CrossedError::UnitGauge { charge: a });
            }
        }
        self.rebuild(
            |labels @ [a, b, c, d, e, f]| {
                let left = gamma(a, b, e) * gamma(e, c, d);
                let right = gamma(b, c, f) * gamma(a, f, d);
                self.f(labels) * (left * right.inverse())
            },
            |a, b, c| {
                let pulled = fusion.pull(fusion.grade(b), a);
                gamma(b, pulled, c) * self.r(a, b, c) * gamma(a, b, c).inverse()
            },
            |k, a, b, c| {
                let [a_, b_, c_] = [a, b, c].map(|x| fusion.pull(k, x));
                gamma(a_, b_, c_) * self.u(k, a, b, c) * gamma(a, b, c).inverse()
            },
            |x, g, h| self.eta(x, g, h),
        )
    }

    /// Changes the symmetry action by the natural isomorphisms `gamma(a, g)`.
    ///
    /// # Errors
    ///
    /// The vacuum charge and the identity element must have phase one.
    pub fn symmetry_gauge(
        &self,
        gamma: impl Fn(usize, usize) -> Phase,
    ) -> Result<Self, CrossedError> {
        let fusion = &self.fusion;
        let group = fusion.group();
        if (0..group.order()).any(|g| gamma(0, g) != Phase::ONE) {
            return Err(CrossedError::UnitGauge { charge: 0 });
        }
        if let Some(charge) = (0..fusion.charge_count()).find(|&a| gamma(a, 0) != Phase::ONE) {
            return Err(CrossedError::UnitGauge { charge });
        }
        self.rebuild(
            |labels| self.f(labels),
            |a, b, c| gamma(a, fusion.grade(b)) * self.r(a, b, c),
            |k, a, b, c| gamma(a, k) * gamma(b, k) * gamma(c, k).inverse() * self.u(k, a, b, c),
            |x, g, h| {
                let split = gamma(fusion.pull(g, x), h) * gamma(x, g);
                gamma(x, group.product(g, h)) * split.inverse() * self.eta(x, g, h)
            },
        )
    }

    /// Renames charges. `names[a]` is the new name of the present charge `a`.
    ///
    /// # Errors
    ///
    /// `names` must be a permutation that fixes the vacuum. The result keeps
    /// the group and transports the grading, action, fusion rules and symbols.
    pub fn relabel(&self, names: &[usize]) -> Result<Self, CrossedError> {
        let n = self.fusion.charge_count();
        let mut old = vec![n; n];
        for (a, &name) in names.iter().enumerate() {
            match old.get_mut(name) {
                Some(slot) if *slot == n && a < n => *slot = a,
                _ => return Err(CrossedError::Relabelling),
            }
        }
        if names.len() != n || names[0] != 0 {
            return Err(CrossedError::Relabelling);
        }
        let group = self.fusion.group();
        let old_fusion = &self.fusion;
        let rename = |channels: &[usize]| channels.iter().map(|&c| names[c]).collect();
        let fusion = CrossedFusion::new(
            group.clone(),
            old.iter().map(|&a| old_fusion.grade(a)).collect(),
            (0..group.order())
                .map(|g| old.iter().map(|&a| names[old_fusion.act(g, a)]).collect())
                .collect(),
            old.iter()
                .map(|&a| {
                    let row = old.iter().map(|&b| rename(old_fusion.channels(a, b)));
                    row.collect()
                })
                .collect(),
        )?;
        Self::new(
            fusion,
            |labels| self.f(labels.map(|x| old[x])),
            |a, b, c| self.r(old[a], old[b], old[c]),
            |k, a, b, c| self.u(k, old[a], old[b], old[c]),
            |x, g, h| self.eta(old[x], g, h),
        )
    }

    /// Glues in a layer with one invertible defect for each group element.
    ///
    /// The defect labelled `a` of grade `g` is replaced by its product with the
    /// unique layer charge of grade `g`. The charge names stay the same.
    ///
    /// # Errors
    ///
    /// The layer must have the same group and exactly one charge per grade.
    pub fn stack(&self, layer: &Self) -> Result<Self, CrossedError> {
        let (fusion, other) = (&self.fusion, &layer.fusion);
        let order = fusion.group().order();
        let mut charge = vec![None; order];
        for a in 0..other.charge_count() {
            if other.grade(a) < order {
                charge[other.grade(a)] = Some(a);
            }
        }
        let charge: Option<Vec<usize>> = charge.into_iter().collect();
        let charge = match charge {
            Some(charge) if fusion.group() == other.group() && other.charge_count() == order => {
                charge
            }
            _ => return Err(CrossedError::Layer),
        };
        let layer_of = |a: usize| charge[fusion.grade(a)];
        self.rebuild(
            |labels| self.f(labels) * layer.f(labels.map(layer_of)),
            |a, b, c| self.r(a, b, c) * layer.r(layer_of(a), layer_of(b), layer_of(c)),
            |k, a, b, c| self.u(k, a, b, c) * layer.u(k, layer_of(a), layer_of(b), layer_of(c)),
            |x, g, h| self.eta(x, g, h) * layer.eta(layer_of(x), g, h),
        )
    }

    /// Replaces one F entry. Intended for testing a claimed solution.
    ///
    /// # Errors
    ///
    /// The labels must be admissible and the value must satisfy the size bound.
    pub fn set_f(&mut self, labels: [usize; 6], value: Number) -> Result<(), CrossedError> {
        if !value.is_small() {
            return Err(CrossedError::EntryTooLarge { labels });
        }
        replace(&mut self.f, labels, value)
    }

    /// Replaces one R entry.
    ///
    /// # Errors
    ///
    /// The labels must be admissible.
    pub fn set_r(&mut self, labels: [usize; 3], value: Phase) -> Result<(), CrossedError> {
        replace(&mut self.r, labels, value)
    }

    /// Replaces one U entry, labelled `[k, a, b, c]`.
    ///
    /// # Errors
    ///
    /// The labels must be admissible.
    pub fn set_u(&mut self, labels: [usize; 4], value: Phase) -> Result<(), CrossedError> {
        replace(&mut self.u, labels, value)
    }

    /// Replaces one eta entry, labelled `[x, g, h]`.
    ///
    /// # Errors
    ///
    /// The labels must be in range.
    pub fn set_eta(&mut self, labels: [usize; 3], value: Phase) -> Result<(), CrossedError> {
        let [x, g, h] = labels;
        let order = self.fusion.group().order();
        if x >= self.fusion.charge_count() || g >= order || h >= order {
            return Err(CrossedError::Inadmissible {
                labels: labels.to_vec(),
            });
        }
        self.eta[(x * order + g) * order + h] = value;
        Ok(())
    }
}

fn replace<const N: usize, T>(
    table: &mut HashMap<[usize; N], T>,
    labels: [usize; N],
    value: T,
) -> Result<(), CrossedError> {
    let slot = table
        .get_mut(&labels)
        .ok_or_else(|| CrossedError::Inadmissible {
            labels: labels.to_vec(),
        })?;
    *slot = value;
    Ok(())
}
