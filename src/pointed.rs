//! Pointed associators, right modules and certified phase equivalence.
//!
//! Fixed labelled groups and actions. Tables use row-major order with
//! identity 0. Phases are rational turns, gauges range over all of U(1).
//! Comparisons return either a rephasing or an integral separating cycle.
//! Arithmetic overflow is an error and carries no equivalence verdict.

mod bar;
mod descent;
mod inertia;
mod torus;
use bar::Bar;
pub use inertia::{Centre, Commutator, Inertia};
pub use torus::{Certificate, Phase};

type Result<T> = std::result::Result<T, Error>;

/// Invalid input or exhausted arithmetic. Indices into cochains are flat.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Shape,
    GroupLaw,
    ActionLaw,
    Incompatible,
    ZeroDenominator,
    Overflow,
    Unnormalised(usize),
    Coherence(usize),
    Index,
    NotComposable,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "pointed category error: {self:?}")
    }
}

impl std::error::Error for Error {}

/// Canonical phases and a normalised witness carrying the input there.
/// The section sets the pivot coordinates of the transformed table to zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalForm {
    pub phases: Vec<Phase>,
    pub gauge: Vec<Phase>,
}

/// A nonempty group table on 0..n in application order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Group {
    mul: Vec<Vec<usize>>,
}

impl Group {
    /// Validate closure, both units, inverses and associativity.
    pub fn new(mul: Vec<Vec<usize>>) -> Result<Self> {
        let n = mul.len();
        if n == 0 || mul.iter().any(|r| r.len() != n) {
            return Err(Error::Shape);
        }
        if mul.iter().flatten().any(|&v| v >= n) {
            return Err(Error::GroupLaw);
        }
        for g in 0..n {
            if mul[g][0] != g || mul[0][g] != g || !(0..n).any(|h| mul[g][h] == 0 && mul[h][g] == 0)
            {
                return Err(Error::GroupLaw);
            }
            for h in 0..n {
                for k in 0..n {
                    if mul[mul[g][h]][k] != mul[g][mul[h][k]] {
                        return Err(Error::GroupLaw);
                    }
                }
            }
        }
        Ok(Self { mul })
    }

    pub fn order(&self) -> usize {
        self.mul.len()
    }

    fn inverses(&self) -> Vec<usize> {
        self.mul
            .iter()
            .map(|row| row.iter().position(|&i| i == 0).expect("validated group"))
            .collect()
    }

    pub fn product(&self, g: usize, h: usize) -> Option<usize> {
        self.mul.get(g)?.get(h).copied()
    }

    /// Validate the right action (x·g)·h = x·(gh). Kernels are allowed.
    pub fn action(&self, act: Vec<Vec<usize>>) -> Result<Action> {
        let n = self.order();
        if act.is_empty() || act.iter().any(|r| r.len() != n) {
            return Err(Error::Shape);
        }
        if act.iter().flatten().any(|&x| x >= act.len()) {
            return Err(Error::ActionLaw);
        }
        for (x, row) in act.iter().enumerate() {
            if row[0] != x {
                return Err(Error::ActionLaw);
            }
            for g in 0..n {
                for h in 0..n {
                    if act[row[g]][h] != row[self.mul[g][h]] {
                        return Err(Error::ActionLaw);
                    }
                }
            }
        }
        Ok(Action {
            group: self.clone(),
            act,
        })
    }

    pub fn point(&self) -> Action {
        Action {
            group: self.clone(),
            act: vec![vec![0; self.order()]],
        }
    }

    pub fn regular(&self) -> Action {
        Action {
            group: self.clone(),
            act: self.mul.clone(),
        }
    }

    /// Validate the entire normalised 3-cocycle, including every pentagon.
    pub fn associator(&self, phases: Vec<Phase>) -> Result<Associator> {
        let point = self.point();
        Bar {
            action: &point,
            k: 3,
        }
        .closed(&phases, None)?;
        Ok(Associator { point, phases })
    }

    pub fn untwisted(&self) -> Result<Associator> {
        self.associator(vec![
            Phase::ZERO;
            self.order().checked_pow(3).ok_or(Error::Overflow)?
        ])
    }

    /// 1+1D SPT data as an untwisted one-object module.
    pub fn projective(&self, phases: Vec<Phase>) -> Result<Module> {
        self.point().module(&self.untwisted()?, phases)
    }
}

/// A normalised associator for Vec_G, indexed by (g,h,k).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Associator {
    point: Action,
    phases: Vec<Phase>,
}

impl Associator {
    pub fn group(&self) -> &Group {
        &self.point.group
    }

    pub fn phases(&self) -> &[Phase] {
        &self.phases
    }

    fn gauges(&self) -> Bar<'_> {
        Bar {
            action: &self.point,
            k: 2,
        }
    }

    /// Change the binary bases by a normalised 2-cochain.
    pub fn regauge(&self, gauge: &[Phase]) -> Result<Self> {
        self.group()
            .associator(self.gauges().regauge(&self.phases, gauge)?)
    }

    pub fn normal_form(&self) -> Result<NormalForm> {
        self.gauges().normal_form(&self.phases)
    }

    /// Classify the difference in H³(G,U(1)), with group labels fixed.
    pub fn compare(&self, other: &Self) -> Result<Certificate> {
        if self.group() != other.group() {
            return Err(Error::Incompatible);
        }
        self.gauges().compare(&self.phases, &other.phases)
    }

    pub fn verify(&self, other: &Self, proof: &Certificate) -> Result<bool> {
        if self.group() != other.group() {
            return Err(Error::Incompatible);
        }
        self.gauges().verify(&self.phases, &other.phases, proof)
    }

    pub fn stack(&self, other: &Self) -> Result<Self> {
        if self.group() != other.group() {
            return Err(Error::Incompatible);
        }
        self.group().associator(sum(&self.phases, &other.phases)?)
    }
}

fn sum(a: &[Phase], b: &[Phase]) -> Result<Vec<Phase>> {
    a.iter().zip(b).map(|(&x, &y)| x.checked_add(y)).collect()
}

/// A finite right G-set.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Action {
    group: Group,
    act: Vec<Vec<usize>>,
}

impl Action {
    pub fn objects(&self) -> usize {
        self.act.len()
    }

    pub fn group(&self) -> &Group {
        &self.group
    }

    pub fn target(&self, x: usize, g: usize) -> Option<usize> {
        self.act.get(x)?.get(g).copied()
    }

    /// Homogeneous basis of `[x,y]`, one vector per transporter g.
    pub fn internal_hom(&self, x: usize, y: usize) -> Result<Vec<usize>> {
        if y >= self.objects() {
            return Err(Error::Index);
        }
        Ok(self
            .act
            .get(x)
            .ok_or(Error::Index)?
            .iter()
            .enumerate()
            .filter_map(|(g, &z)| (z == y).then_some(g))
            .collect())
    }

    fn compositions(&self) -> Bar<'_> {
        Bar { action: self, k: 2 }
    }

    /// Composition α(x,g,h) obeys δα = -ω. Thus the module associator
    /// ((x·g)·h) → x·(gh) has phase -α, inverse to the composition convention.
    pub fn module(&self, omega: &Associator, phases: Vec<Phase>) -> Result<Module> {
        if &self.group != omega.group() {
            return Err(Error::Incompatible);
        }
        self.compositions().closed(&phases, Some(&omega.phases))?;
        Ok(Module {
            action: self.clone(),
            omega: omega.clone(),
            phases,
        })
    }

    fn pullback(&self, omega: &Associator) -> Result<Vec<Phase>> {
        if &self.group != omega.group() {
            return Err(Error::Incompatible);
        }
        let count = self
            .objects()
            .checked_mul(omega.phases.len())
            .ok_or(Error::Overflow)?;
        Ok(omega.phases.iter().copied().cycle().take(count).collect())
    }

    /// Produce a compatible composition table, or certify nonexistence
    /// even for arbitrary U(1) coefficients on this G-set.
    pub fn realise(&self, omega: &Associator) -> Result<Certificate> {
        let w = self.pullback(omega)?;
        self.compositions().compare(&w, &vec![Phase::ZERO; w.len()])
    }

    pub fn verify_realisation(&self, omega: &Associator, proof: &Certificate) -> Result<bool> {
        let w = self.pullback(omega)?;
        self.compositions()
            .verify(&w, &vec![Phase::ZERO; w.len()], proof)
    }
}

/// A homogeneous vector in `[source, source·degree]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Basis {
    pub source: usize,
    pub degree: usize,
}

/// Twisted action groupoid algebra. Phases are indexed by (x,g,h).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    action: Action,
    omega: Associator,
    phases: Vec<Phase>,
}

impl Module {
    pub fn action(&self) -> &Action {
        &self.action
    }
    pub fn associator(&self) -> &Associator {
        &self.omega
    }
    pub fn phases(&self) -> &[Phase] {
        &self.phases
    }

    /// Multiply basis vectors in application order, returning the product
    /// vector and its coefficient. On `[x,x]` this is twisted stabiliser multiplication.
    pub fn compose(&self, first: Basis, second: Basis) -> Result<(Basis, Phase)> {
        let y = self
            .action
            .target(first.source, first.degree)
            .ok_or(Error::Index)?;
        let degree = self
            .action
            .group
            .product(first.degree, second.degree)
            .ok_or(Error::Index)?;
        if second.source != y {
            return Err(Error::NotComposable);
        }
        let n = self.action.group.order();
        let phase = self.phases[(first.source * n + first.degree) * n + second.degree];
        Ok((
            Basis {
                source: first.source,
                degree,
            },
            phase,
        ))
    }

    /// Gauge-invariant commutator for commuting stabiliser elements.
    pub fn commutator(&self, x: usize, g: usize, h: usize) -> Result<Phase> {
        let a = Basis {
            source: x,
            degree: g,
        };
        let b = Basis {
            source: x,
            degree: h,
        };
        let (gh, ab) = self.compose(a, b)?;
        let (hg, ba) = self.compose(b, a)?;
        if gh != hg {
            return Err(Error::Incompatible);
        }
        ab.checked_add(ba.inverse())
    }

    fn gauges(&self) -> Bar<'_> {
        Bar {
            action: &self.action,
            k: 1,
        }
    }

    /// Rephase each transporter by a normalised cochain on (x,g).
    pub fn regauge(&self, gauge: &[Phase]) -> Result<Self> {
        self.action
            .module(&self.omega, self.gauges().regauge(&self.phases, gauge)?)
    }

    pub fn normal_form(&self) -> Result<NormalForm> {
        self.gauges().normal_form(&self.phases)
    }

    /// Compare at fixed action and fixed ambient associator.
    pub fn compare(&self, other: &Self) -> Result<Certificate> {
        if self.action != other.action || self.omega != other.omega {
            return Err(Error::Incompatible);
        }
        self.gauges().compare(&self.phases, &other.phases)
    }

    pub fn verify(&self, other: &Self, proof: &Certificate) -> Result<bool> {
        if self.action != other.action || self.omega != other.omega {
            return Err(Error::Incompatible);
        }
        self.gauges().verify(&self.phases, &other.phases, proof)
    }

    /// Pointwise product on a common G-set, stacking the ambient twists as well.
    pub fn stack(&self, other: &Self) -> Result<Self> {
        if self.action != other.action {
            return Err(Error::Incompatible);
        }
        self.action.module(
            &self.omega.stack(&other.omega)?,
            sum(&self.phases, &other.phases)?,
        )
    }
}
