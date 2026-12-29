//! Solve parity constraints on links of a connected cubic multigraph.

use super::gates::{self, Gates};

const ROOT: usize = usize::MAX;

pub(super) struct Forest {
    /// Gates, parents first.
    order: Vec<usize>,
    /// The port of each gate towards its parent.
    up: Vec<usize>,
    pub odd: bool,
    pub chords: Vec<usize>,
}

impl Forest {
    pub fn new(gates: &Gates) -> Self {
        let mut order = vec![0];
        let mut up = vec![ROOT; gates.len()];
        let mut odd = false;
        let mut chords = Vec::new();
        let mut i = 0;
        while let Some(&u) = order.get(i) {
            i += 1;
            for p in 3 * u..3 * u + 3 {
                let q = gates.mate[p];
                let v = q / 3;
                odd ^= gates.crossed[p] && p < q;
                if v != 0 && up[v] == ROOT {
                    up[v] = q;
                    order.push(v);
                } else if p < q && up[u] != p && up[v] != q {
                    chords.push(p);
                }
            }
        }
        debug_assert_eq!(order.len(), gates.len());
        Self {
            order,
            up,
            odd,
            chords,
        }
    }

    /// Enforce link equations first, then correct gate parities upwards.
    pub fn solve(&self, gates: &Gates, target: impl Fn(usize) -> bool) -> Vec<bool> {
        let mut turns: Vec<_> = gates
            .mate
            .iter()
            .enumerate()
            .map(|(p, &q)| p < q && gates.crossed[p] != target(p))
            .collect();
        self.correct(gates, &mut turns);
        turns
    }

    fn correct(&self, gates: &Gates, turns: &mut [bool]) {
        for &u in self.order.iter().rev() {
            let sum = turns[3 * u] ^ turns[3 * u + 1] ^ turns[3 * u + 2];
            match self.up[u] {
                ROOT => debug_assert!(!sum, "equal parities"),
                p => {
                    turns[p] ^= sum;
                    turns[gates.mate[p]] ^= sum;
                }
            }
        }
    }

    /// A fundamental cycle has one nonzero chord. Complete it on the tree.
    pub fn cycles(&self, gates: &Gates, generators: &mut Vec<Vec<usize>>) {
        let identity: Vec<_> = (0..gates.mate.len()).collect();
        let mut turns = vec![false; gates.mate.len()];
        for &p in &self.chords {
            turns.fill(false);
            turns[p] = true;
            turns[gates.mate[p]] = true;
            self.correct(gates, &mut turns);
            generators.push(gates.on_vertices(&gates::transport(&identity, &turns)));
        }
    }
}
