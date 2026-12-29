//! Direct sum over the conjugacy classes of the vertex symmetry group.
//!
//! This shares no arithmetic or recurrence with the elimination engine. It
//! visits every class of `S_4 wr S_n`, so its cost grows quickly with `n`.

use std::collections::BTreeMap;

use super::natural::Natural;
use super::vertex::Vertex;

/// Slot cycle lengths and centraliser orders for the classes of `S_4`.
const CLASSES: [(&[usize], u64); 5] = [
    (&[1, 1, 1, 1], 24),
    (&[2, 1, 1], 4),
    (&[2, 2], 8),
    (&[3, 1], 3),
    (&[4], 4),
];

struct ClassSum<'a> {
    vertex: &'a Vertex,
    character: [i64; 5],
    // `cycles[j]` lists, for every choice so far, the cycles of length `j`.
    cycles: Vec<usize>,
    // Vertex cycles chosen so far as (length, slot class, multiplicity).
    chosen: Vec<(usize, usize, usize)>,
    positive: Natural,
    negative: Natural,
    group_order: Natural,
}

/// Returns the orbit count or invariant dimension on `n` vertices.
///
/// Each conjugacy class contributes its size times its character times the
/// number of matchings that one of its members fixes. The function divides the
/// sum by the group order and panics if that division leaves a remainder.
///
/// Use this independent calculation to check [`counts`](super::counts) for
/// small `n`. The number of classes is the coefficient of `x^n` in the fifth
/// power of the partition generating function, already 6 million at 20.
pub fn count_by_classes(vertex: &Vertex, n: usize) -> Natural {
    let mut group_order = Natural::one();
    for i in 1..=n {
        group_order.mul_add_small(24 * i as u64, 0);
    }
    let mut sum = ClassSum {
        vertex,
        character: vertex.character(),
        cycles: vec![0; 4 * n + 1],
        chosen: Vec::new(),
        positive: Natural::zero(),
        negative: Natural::zero(),
        group_order,
    };
    sum.visit(n, n, 0);
    let mut count = sum
        .positive
        .checked_sub(&sum.negative)
        .expect("a character average is nonnegative");
    for i in 1..=n {
        assert_eq!(count.div_rem_small(24 * i as u64), 0, "inexact average");
    }
    count
}

impl ClassSum<'_> {
    /// Extends the choice by cycles of at most `length` through `vertices` vertices.
    ///
    /// At the current length only slot classes from index `class` remain.
    fn visit(&mut self, vertices: usize, length: usize, class: usize) {
        if vertices == 0 {
            self.evaluate();
            return;
        }
        if length == 0 {
            return;
        }
        if class == CLASSES.len() {
            self.visit(vertices, length - 1, 0);
            return;
        }
        self.visit(vertices, length, class + 1);
        if self.character[class] == 0 {
            return;
        }
        let parts = CLASSES[class].0;
        let most = vertices / length;
        for multiplicity in 1..=most {
            for &part in parts {
                self.cycles[length * part] += 1;
            }
            self.chosen.push((length, class, multiplicity));
            self.visit(vertices - multiplicity * length, length, class + 1);
            self.chosen.pop();
        }
        for &part in parts {
            self.cycles[length * part] -= most;
        }
    }

    fn evaluate(&mut self) {
        // The class size is the group order divided by the centraliser order.
        let mut term = self.group_order.clone();
        let mut negative = false;
        for &(length, class, multiplicity) in &self.chosen {
            for copy in 1..=multiplicity {
                let divisor = length as u64 * CLASSES[class].1 * copy as u64;
                assert_eq!(term.div_rem_small(divisor), 0, "inexact class size");
                term.mul_add_small(self.character[class].unsigned_abs(), 0);
                negative ^= self.character[class] < 0;
            }
        }
        for (cycles, weight) in self.remaining_slots() {
            let mut fixed = term.clone();
            fixed.mul_add_small(weight.unsigned_abs(), 0);
            for (length, &count) in cycles.iter().enumerate().skip(1) {
                fixed = fixed.product(&matchings(length, count));
            }
            if negative ^ (weight < 0) {
                self.negative.add_assign(&fixed);
            } else {
                self.positive.add_assign(&fixed);
            }
        }
    }

    /// Lists the slot cycles to match freely, each with a signed weight.
    ///
    /// With loops forbidden, inclusion and exclusion deletes the slots of an
    /// invariant set of loops at one vertex cycle after another. Terms with the
    /// same cycles left over are combined.
    fn remaining_slots(&self) -> BTreeMap<Vec<usize>, i64> {
        if self.vertex.allows_loops() {
            return BTreeMap::from([(self.cycles.clone(), 1)]);
        }
        let mut terms = BTreeMap::from([(vec![0; self.cycles.len()], 1_i64)]);
        for &(length, class, multiplicity) in &self.chosen {
            for _ in 0..multiplicity {
                let mut next = BTreeMap::new();
                for (cycles, weight) in terms {
                    for &(sign, parts) in LOOP_SETS[class] {
                        let mut cycles = cycles.clone();
                        for part in parts {
                            cycles[length * part] += 1;
                        }
                        *next.entry(cycles).or_insert(0) += sign * weight;
                    }
                }
                terms = next;
            }
        }
        terms
    }
}

/// Signed numbers of loop sets fixed by each slot class, by remaining cycles.
///
/// Every set of `m` cycles of loops contributes `(-1)^m`.
const LOOP_SETS: [&[(i64, &[usize])]; 5] = [
    // Six single loops and three pairs of loops.
    &[(1, &[1, 1, 1, 1]), (-6, &[1, 1]), (3, &[])],
    // The transposed pair, the fixed pair, or both.
    &[(1, &[2, 1, 1]), (-1, &[1, 1]), (-1, &[2]), (1, &[])],
    // Either transposed pair, both, or one of two exchanged pairs of loops.
    &[(1, &[2, 2]), (-2, &[2]), (1 - 2, &[])],
    &[(1, &[3, 1])],
    // The two diagonals are exchanged.
    &[(1, &[4]), (-1, &[])],
];

/// Counts matchings fixed by a permutation with `count` cycles of one length.
///
/// The last cycle either closes on itself or pairs with an earlier cycle in
/// `length` ways. Only an even cycle can close, by its half turn.
fn matchings(length: usize, count: usize) -> Natural {
    let mut previous = Natural::zero();
    let mut current = Natural::one();
    for cycles in 1..=count {
        let mut next = previous;
        next.mul_add_small(((cycles - 1) * length) as u64, 0);
        if length % 2 == 0 {
            next.add_assign(&current);
        }
        previous = current;
        current = next;
    }
    current
}
