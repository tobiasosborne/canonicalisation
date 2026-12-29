use super::Graph;
use crate::blocks::SlotMove;
use crate::tensor::{Declarations, Document, Factor, Grade, Metric, Monomial, TensorKind};

// An adjacent transposition and the long cycle generate the full group.
// Even the declaration is linear in rank.
fn full(rank: usize, alternating: bool) -> Vec<SlotMove> {
    let mut moves = Vec::new();
    if rank >= 2 {
        let mut positions: Vec<_> = (0..rank).collect();
        positions.swap(0, 1);
        moves.push(SlotMove {
            negative: alternating,
            positions,
        });
    }
    if rank >= 3 {
        moves.push(SlotMove {
            negative: alternating && rank % 2 == 0,
            positions: (1..rank).chain([0]).collect(),
        });
    }
    moves
}

impl Graph {
    /// Turn each vertex into a commuting even factor and each edge into
    /// a symmetric contraction. The slot order is increasing neighbour
    /// number. Set `alternating` for the parity character on every row.
    ///
    /// The returned palette lists the original (colour, degree) for each
    /// tensor kind. Compare the palettes too when comparing two graphs.
    pub fn tensor(&self, alternating: bool) -> (Vec<(usize, usize)>, Document) {
        let key = |v: usize| (self.colours[v], self.adj[v].len());
        let mut palette: Vec<_> = (0..self.len()).map(key).collect();
        palette.sort_unstable();
        palette.dedup();
        let kinds = palette
            .iter()
            .map(|&(_, rank)| TensorKind::new(vec![0; rank], full(rank, alternating), Grade::Even))
            .collect();
        let mut factors: Vec<_> = (0..self.len())
            .map(|v| Factor {
                kind: palette.binary_search(&key(v)).unwrap(),
                labels: vec![0; self.adj[v].len()],
            })
            .collect();
        let mut pairs = 0;
        for (u, v) in self.edges() {
            factors[u].labels[self.adj[u].binary_search(&v).unwrap()] = 2 * pairs;
            factors[v].labels[self.adj[v].binary_search(&u).unwrap()] = 2 * pairs + 1;
            pairs += 1;
        }
        let declarations = Declarations {
            types: vec![Metric::Symmetric],
            kinds,
            names: Vec::new(),
        };
        (
            palette,
            Document {
                declarations,
                monomial: Monomial {
                    pairs: vec![pairs],
                    factors,
                },
            },
        )
    }
}
