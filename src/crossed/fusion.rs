//! Finite groups and multiplicity-free crossed fusion rules.

use super::{CrossedError, Shape};

/// A finite group given by its multiplication table. Element 0 is the identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Group {
    table: Vec<Vec<usize>>,
    inverses: Vec<usize>,
}

impl Group {
    /// Validates a multiplication table.
    ///
    /// # Errors
    ///
    /// The table must be square and satisfy the group axioms with identity 0.
    pub fn new(table: Vec<Vec<usize>>) -> Result<Self, CrossedError> {
        let n = table.len();
        let fail = |rule, labels: &[usize]| Err(CrossedError::structure(rule, labels));
        if n == 0 || table.iter().any(|row| row.len() != n) {
            return fail(Shape::TableSize, &[n]);
        }
        for (g, row) in table.iter().enumerate() {
            if let Some(h) = row.iter().position(|&gh| gh >= n) {
                return fail(Shape::LabelRange, &[g, h]);
            }
            if row[0] != g || table[0][g] != g {
                return fail(Shape::GroupIdentity, &[g]);
            }
        }
        for g in 0..n {
            for h in 0..n {
                for k in 0..n {
                    if table[table[g][h]][k] != table[g][table[h][k]] {
                        return fail(Shape::GroupAssociativity, &[g, h, k]);
                    }
                }
            }
        }
        let mut inverses = Vec::with_capacity(n);
        for (g, row) in table.iter().enumerate() {
            match row.iter().position(|&gh| gh == 0) {
                Some(h) if table[h][g] == 0 => inverses.push(h),
                _ => return fail(Shape::GroupInverse, &[g]),
            }
        }
        Ok(Self { table, inverses })
    }

    /// Returns the cyclic group with addition modulo `order`.
    ///
    /// # Panics
    ///
    /// Panics if `order` is zero.
    pub fn cyclic(order: usize) -> Self {
        assert!(order > 0, "a group is nonempty");
        Self {
            table: (0..order)
                .map(|g| (0..order).map(|h| (g + h) % order).collect())
                .collect(),
            inverses: (0..order).map(|g| (order - g) % order).collect(),
        }
    }

    /// Returns the number of elements.
    pub fn order(&self) -> usize {
        self.table.len()
    }

    /// Returns the product `gh`.
    pub fn product(&self, g: usize, h: usize) -> usize {
        self.table[g][h]
    }

    /// Returns the inverse of `g`.
    pub fn inverse(&self, g: usize) -> usize {
        self.inverses[g]
    }

    /// Returns `g h g^-1`.
    pub fn conjugate(&self, g: usize, h: usize) -> usize {
        self.product(self.product(g, h), self.inverse(g))
    }

    /// Whether the group is commutative.
    pub fn is_abelian(&self) -> bool {
        let n = self.order();
        (0..n).all(|g| (0..g).all(|h| self.product(g, h) == self.product(h, g)))
    }
}

/// Graded fusion rules with a compatible group action.
///
/// Charges are integers and charge 0 is the vacuum. Every multiplicity is
/// zero or one. The action satisfies `a x b = b x (h^-1 a)` for `b` of grade
/// `h`, which is the support condition for a crossed braiding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CrossedFusion {
    group: Group,
    grades: Vec<usize>,
    /// `action[g][a]` is the image of `a` under `g`.
    action: Vec<Vec<usize>>,
    /// Increasing list of channels for each pair.
    channels: Vec<Vec<Vec<usize>>>,
    /// Flattened `[a][b][c]` truth table for constant-time membership.
    allowed: Vec<bool>,
    duals: Vec<usize>,
}

impl CrossedFusion {
    /// Validates a grading, group action and fusion table.
    ///
    /// # Errors
    ///
    /// Reports the first broken structural law and its labels. The laws are a
    /// strict unit, unique two-sided duals, associative multiplicities, a
    /// grading, an action by graded fusion automorphisms and crossed
    /// commutativity.
    pub fn new(
        group: Group,
        grades: Vec<usize>,
        action: Vec<Vec<usize>>,
        mut channels: Vec<Vec<Vec<usize>>>,
    ) -> Result<Self, CrossedError> {
        let n = grades.len();
        let order = group.order();
        let fail = |rule, labels: &[usize]| Err(CrossedError::structure(rule, labels));
        if n == 0
            || action.len() != order
            || action.iter().any(|row| row.len() != n)
            || channels.len() != n
            || channels.iter().any(|row| row.len() != n)
        {
            return fail(Shape::TableSize, &[n, order]);
        }
        if let Some(a) = grades.iter().position(|&g| g >= order) {
            return fail(Shape::LabelRange, &[a]);
        }
        let mut allowed = vec![false; n * n * n];
        for a in 0..n {
            if let Some(g) = (0..order).find(|&g| action[g][a] >= n) {
                return fail(Shape::LabelRange, &[g, a]);
            }
            for b in 0..n {
                for &c in &channels[a][b] {
                    if c >= n {
                        return fail(Shape::LabelRange, &[a, b, c]);
                    }
                    if std::mem::replace(&mut allowed[(a * n + b) * n + c], true) {
                        return fail(Shape::Multiplicity, &[a, b, c]);
                    }
                }
                channels[a][b].sort_unstable();
            }
        }
        let has = |a: usize, b: usize, c: usize| allowed[(a * n + b) * n + c];
        for a in 0..n {
            if channels[0][a] != [a] || channels[a][0] != [a] || grades[0] != 0 {
                return fail(Shape::FusionUnit, &[a]);
            }
            if action[0][a] != a {
                return fail(Shape::Action, &[0, a]);
            }
            for g in 0..order {
                let image = action[g][a];
                if grades[image] != group.conjugate(g, grades[a]) {
                    return fail(Shape::ActionGrading, &[g, a]);
                }
                for h in 0..order {
                    if action[g][action[h][a]] != action[group.product(g, h)][a] {
                        return fail(Shape::Action, &[g, h, a]);
                    }
                }
            }
        }
        let mut duals = Vec::with_capacity(n);
        for a in 0..n {
            let mut candidates = (0..n).filter(|&b| has(a, b, 0));
            match (candidates.next(), candidates.next()) {
                (Some(b), None) if has(b, a, 0) => duals.push(b),
                _ => return fail(Shape::Duality, &[a]),
            }
        }
        for a in 0..n {
            for b in 0..n {
                let pulled = action[group.inverse(grades[b])][a];
                for c in 0..n {
                    if has(a, b, c) != has(b, pulled, c) {
                        return fail(Shape::CrossedCommutativity, &[a, b, c]);
                    }
                    if has(a, b, c) && grades[c] != group.product(grades[a], grades[b]) {
                        return fail(Shape::Grading, &[a, b, c]);
                    }
                    if let Some(g) = (0..order)
                        .find(|&g| has(a, b, c) != has(action[g][a], action[g][b], action[g][c]))
                    {
                        return fail(Shape::ActionFusion, &[g, a, b, c]);
                    }
                    for d in 0..n {
                        let left = (0..n).filter(|&e| has(a, b, e) && has(e, c, d)).count();
                        let right = (0..n).filter(|&f| has(b, c, f) && has(a, f, d)).count();
                        if left != right {
                            return fail(Shape::FusionAssociativity, &[a, b, c, d]);
                        }
                    }
                }
            }
        }
        Ok(Self {
            group,
            grades,
            action,
            channels,
            allowed,
            duals,
        })
    }

    /// Returns the symmetry group.
    pub fn group(&self) -> &Group {
        &self.group
    }

    /// Returns the number of simple charges, including all defects.
    pub fn charge_count(&self) -> usize {
        self.grades.len()
    }

    /// Returns the grade of `a`.
    pub fn grade(&self, a: usize) -> usize {
        self.grades[a]
    }

    /// Returns the image of `a` under the group element `g`.
    pub fn act(&self, g: usize, a: usize) -> usize {
        self.action[g][a]
    }

    /// Returns the image of `a` under the inverse of `g`.
    pub fn pull(&self, g: usize, a: usize) -> usize {
        self.action[self.group.inverse(g)][a]
    }

    /// Returns the channels of `a x b` in increasing order.
    pub fn channels(&self, a: usize, b: usize) -> &[usize] {
        &self.channels[a][b]
    }

    /// Whether `c` occurs in `a x b`.
    pub fn allows(&self, a: usize, b: usize, c: usize) -> bool {
        let n = self.charge_count();
        self.allowed[(a * n + b) * n + c]
    }

    /// Returns the charge conjugate of `a`.
    pub fn dual(&self, a: usize) -> usize {
        self.duals[a]
    }

    /// Lists every `[a, b, c]` with `c` in `a x b`.
    pub fn vertices(&self) -> Vec<[usize; 3]> {
        let n = self.charge_count();
        let mut vertices = Vec::new();
        for a in 0..n {
            for b in 0..n {
                vertices.extend(self.channels(a, b).iter().map(|&c| [a, b, c]));
            }
        }
        vertices
    }

    /// Lists every `[a, b, c, d, e, f]` that labels an entry of an F block.
    /// The left path is `(ab)c` through `e`. The right path is `a(bc)` through `f`.
    pub fn squares(&self) -> Vec<[usize; 6]> {
        let mut squares = Vec::new();
        for [a, b, e] in self.vertices() {
            for c in 0..self.charge_count() {
                for &d in self.channels(e, c) {
                    let right = self.channels(b, c).iter();
                    squares.extend(
                        right
                            .filter(|&&f| self.allows(a, f, d))
                            .map(|&f| [a, b, c, d, e, f]),
                    );
                }
            }
        }
        squares
    }
}
