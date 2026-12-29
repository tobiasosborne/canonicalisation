//! The centre of a twisted action groupoid algebra.
//!
//! Only loops can have nonzero coefficients. Sliding a loop past a
//! transporter gives one scalar equation, including the cocycle phase.
//! Components and contradictory cycles are solved by the same forest
//! as signed words and curvature modes.

use super::{Basis, Error, Module, Phase, Result};
use crate::lines::{self, Relation, Solution, System};

/// Loops and their equations under conjugation by every transporter.
/// Variable order is lexicographic in `(source, degree)`. Relation
/// `i * group_order + h` slides loop number `i` past degree `h`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Inertia {
    loops: Vec<Basis>,
    group_order: usize,
    system: System,
}

/// A commuting pair at one object whose twisted products disagree.
/// The entire conjugacy class of `loop_arrow` is absent from the centre.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commutator {
    pub loop_arrow: Basis,
    pub degree: usize,
    /// Nontrivial phase of the first product divided by the second.
    pub phase: Phase,
}

/// Sparse basis of the complex centre. Each column has coefficient one
/// on the first loop in its support. Distinct columns have disjoint support.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Centre {
    basis: Vec<Vec<(Basis, Phase)>>,
    obstructions: Vec<Commutator>,
    certificate: lines::Certificate,
}

impl Centre {
    /// Each term is an arrow with coefficient `exp(2πi · phase)`.
    pub fn basis(&self) -> &[Vec<(Basis, Phase)>] {
        &self.basis
    }

    pub fn dimension(&self) -> usize {
        self.basis.len()
    }

    /// One nontrivial commutator for each excluded conjugacy class.
    pub fn obstructions(&self) -> &[Commutator] {
        &self.obstructions
    }

    pub fn certificate(&self) -> &lines::Certificate {
        &self.certificate
    }
}

fn line_error(e: lines::Error) -> Error {
    match e {
        lines::Error::Overflow | lines::Error::Capacity => Error::Overflow,
        lines::Error::Index(_) => Error::Index,
        lines::Error::Syntax => Error::Shape,
    }
}

impl Inertia {
    pub fn loops(&self) -> &[Basis] {
        &self.loops
    }

    pub fn system(&self) -> &System {
        &self.system
    }

    /// Solve the equations over the complex numbers using exact rational turns.
    pub fn centre(&self) -> Result<Centre> {
        self.assemble(self.system.solve().map_err(line_error)?)
    }

    /// Check evidence against this action and cocycle, then recover the
    /// basis and commutator witnesses without running the solver.
    pub fn replay(&self, proof: lines::Certificate) -> Result<Option<Centre>> {
        self.system
            .replay(proof)
            .map_err(line_error)?
            .map(|solution| self.assemble(solution))
            .transpose()
    }

    fn assemble(&self, solution: Solution) -> Result<Centre> {
        let mut basis = vec![vec![]; solution.dimension()];
        let mut obstructions = Vec::new();
        for (i, &arrow) in self.loops.iter().enumerate() {
            if let Some((j, phase)) = solution.coordinate(i).map_err(line_error)? {
                basis[j].push((arrow, phase));
            }
        }
        let n = self.group_order;
        for (i, _) in solution.obstructions() {
            // Closedness compresses any obstructing cycle to one
            // transporter fixing the root loop, hence to a commuting pair.
            let (h, edge) = self.system.relations()[i * n..(i + 1) * n]
                .iter()
                .enumerate()
                .find(|(_, e)| e.to == i && e.phase != Phase::ZERO)
                .ok_or(Error::Incompatible)?;
            obstructions.push(Commutator {
                loop_arrow: self.loops[i],
                degree: h,
                phase: edge.phase,
            });
        }
        Ok(Centre {
            basis,
            obstructions,
            certificate: solution.into_certificate(),
        })
    }
}

impl Module {
    /// Ordinary associative algebra of the transporters. A nontrivial
    /// associator requires a second module with the same twist, see
    /// [`Self::relative_inertia`].
    pub fn inertia(&self) -> Result<Inertia> {
        if self.omega.phases.iter().any(|&p| p != Phase::ZERO) {
            return Err(Error::Incompatible);
        }
        self.loop_system(|i| Ok(self.phases[i]))
    }

    /// Inertia of the closed difference `other − self`. The two modules
    /// must live over the same labelled action and associator. This does
    /// not require the ambient associator itself to be trivial.
    pub fn relative_inertia(&self, other: &Self) -> Result<Inertia> {
        if self.action != other.action || self.omega != other.omega {
            return Err(Error::Incompatible);
        }
        self.loop_system(|i| other.phases[i].checked_add(self.phases[i].inverse()))
    }

    /// Centre of an associative twisted groupoid algebra.
    pub fn centre(&self) -> Result<Centre> {
        self.inertia()?.centre()
    }

    /// Centre of the associative twisted algebra with cocycle `other − self`.
    pub fn relative_centre(&self, other: &Self) -> Result<Centre> {
        self.relative_inertia(other)?.centre()
    }

    fn loop_system(&self, phase: impl Fn(usize) -> Result<Phase>) -> Result<Inertia> {
        let action = &self.action;
        let group = action.group();
        let n = group.order();
        let inverses = group.inverses();
        let mut loops = Vec::new();
        let mut index = vec![usize::MAX; action.objects() * n];
        for (x, row) in action.act.iter().enumerate() {
            for (g, &y) in row.iter().enumerate() {
                if x == y {
                    index[x * n + g] = loops.len();
                    loops.push(Basis {
                        source: x,
                        degree: g,
                    });
                }
            }
        }
        let mut equations = Vec::new();
        equations
            .try_reserve_exact(loops.len() * n)
            .map_err(|_| Error::Overflow)?;
        for (
            i,
            &Basis {
                source: x,
                degree: g,
            },
        ) in loops.iter().enumerate()
        {
            for (h, &hi) in inverses.iter().enumerate() {
                let y = action.act[x][h];
                let k = group.mul[hi][group.mul[g][h]];
                let j = index[y * n + k];
                let left = phase((x * n + g) * n + h)?;
                let right = phase((x * n + h) * n + k)?;
                equations.push(Relation::new(i, j, left.checked_add(right.inverse())?));
            }
        }
        let system = System::new(loops.len(), equations).map_err(line_error)?;
        Ok(Inertia {
            loops,
            group_order: n,
            system,
        })
    }
}
