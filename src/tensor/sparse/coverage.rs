//! Keep every position and every label of the compiled action. The graph
//! forgets only the sign, whose kernel is accounted for separately.

use super::{
    Arranged, Factor, Graph, Metric, Monomial, Space, SparseError, TensorError, inverse,
    sorts_oddly,
};
use crate::answer::{self, Outcome};
use crate::sparse_tensor_cover::TensorCoverage;
use crate::tensor::MAX_ACTION_ENTRIES;
use crate::{Generator, Sign};

struct Frame {
    input: Arranged,
    alternating: Vec<bool>,
    odd: Vec<usize>,
    antisymmetric: Vec<usize>,
    kernel: bool,
}

impl Space {
    /// Canonicalise a full-slot product using bounded graph coverage.
    ///
    /// The proof records signed maps on the compiled frame. The node limit
    /// counts refinement calls, including the root and discarded work, as in
    /// [Graph::canonicalise_covered]. Exhaustion yields [Outcome::Inconclusive].
    /// The independent checker constructs dense stabiliser chains. Use
    /// [Space::canonicalise_sparse] for a witness without this replay cost.
    ///
    /// # Errors
    ///
    /// Rejects invalid products, actions above [MAX_ACTION_ENTRIES] and
    /// used kinds without the full symmetric slot group.
    pub fn canonicalise_sparse_covered(
        &self,
        monomial: &Monomial,
        node_limit: usize,
    ) -> Result<Outcome<TensorCoverage>, SparseError> {
        let input = self.arrange(monomial).map_err(SparseError::Tensor)?;
        let d = self.declarations();
        let n = input.word.len();
        let owners = n + input.visible();
        let entries = input
            .frame
            .iter()
            .map(|&k| d.kinds[k].moves.len() + 1)
            .sum::<usize>()
            + 2 * input.pair_count();
        if (owners + input.frame.len()).saturating_mul(entries) > MAX_ACTION_ENTRIES {
            return Err(SparseError::Tensor(TensorError::TooLarge));
        }

        let mut colours = vec![0; n];
        let mut edges = Vec::new();
        let mut antisymmetric = Vec::new();
        colours.extend(1..=input.names);
        for (ty, &count) in input.pairs.iter().enumerate() {
            let colour = 1 + input.names + 2 * ty;
            for _ in 0..count {
                let v = colours.len();
                edges.push((v, v + 1));
                if d.types[ty] == Metric::Antisymmetric {
                    antisymmetric.push(v - n);
                }
                colours.extend([colour, colour + usize::from(d.types[ty] == Metric::None)]);
            }
        }
        let mut chars = vec![None; d.kinds.len()];
        let mut alternating = Vec::new();
        let mut odd = Vec::new();
        let mut kernel = false;
        let mut first = 0;
        for (i, &k) in input.frame.iter().enumerate() {
            if chars[k].is_none() {
                chars[k] = Some(self.character(k)?);
            }
            let c = chars[k].unwrap();
            kernel |= c.kernel;
            alternating.push(c.alternating);
            if d.kinds[k].is_odd() {
                odd.push(i);
            }
            if i == 0 || !input.exchangeable(self, i - 1) {
                first = i;
            }
            colours.push(1 + input.names + 2 * d.types.len() + first);
            for s in input.layout.slots(i) {
                edges.extend([(s, owners + i), (s, n + input.word[s])]);
            }
        }
        let graph = Graph::new(colours, &edges).expect("slots, labels and owners are disjoint");
        let cover = match answer::covered(&graph, node_limit) {
            Outcome::Answer(c) => c,
            Outcome::Inconclusive(e) => return Ok(Outcome::Inconclusive(e)),
        };
        let frame = Frame {
            input,
            alternating,
            odd,
            antisymmetric,
            kernel,
        };
        Ok(Outcome::Answer(frame.finish(cover)))
    }
}

impl Frame {
    // The XOR of grades, alternating slot pulls and reversed skew pairs.
    fn signed(&self, positions: Vec<usize>, labels: Vec<usize>) -> Generator {
        let a = &self.input;
        let mut negative = sorts_oddly(
            &self
                .odd
                .iter()
                .map(|&i| labels[a.visible() + i])
                .collect::<Vec<_>>(),
        );
        for (i, &alternating) in self.alternating.iter().enumerate() {
            negative ^= alternating && sorts_oddly(&positions[a.layout.slots(i)]);
        }
        for &v in &self.antisymmetric {
            negative ^= (labels[v] - a.names) % 2 == 1;
        }
        Generator {
            positions,
            labels,
            negative,
        }
    }

    fn finish(self, cover: crate::sparse::Coverage) -> TensorCoverage {
        let a = &self.input;
        let n = a.word.len();
        let lab = cover.labelling();
        let mut fixers: Vec<_> = lab
            .generators
            .iter()
            .map(|p| self.signed(inverse(&p[..n]), p[n..].iter().map(|&v| v - n).collect()))
            .collect();
        let mut order = lab.order.clone();
        let m = a.visible() + a.frame.len();
        if self.kernel {
            order *= 2;
            fixers.push(Generator {
                positions: (0..n).collect(),
                labels: (0..m).collect(),
                negative: true,
            });
        }

        // Read canonical owner rows in order. Within each row order slots by
        // their new vertices. Label pairs by their smaller new endpoint.
        let image = &lab.image;
        let mut positions = Vec::with_capacity(n);
        let mut factors: Vec<_> = (0..a.frame.len()).collect();
        factors.sort_unstable_by_key(|&i| image[n + a.visible() + i]);
        for i in factors {
            let start = positions.len();
            positions.extend(a.layout.slots(i));
            positions[start..].sort_unstable_by_key(|&s| image[s]);
        }
        let mut labels: Vec<_> = image[n..].iter().map(|&v| v - n).collect();
        let mut pairs: Vec<_> = (a.names..a.visible()).step_by(2).collect();
        pairs.sort_unstable_by_key(|&x| labels[x].min(labels[x + 1]));
        for (j, x) in pairs.into_iter().enumerate() {
            let flip = usize::from(labels[x] > labels[x + 1]);
            labels[x] = a.names + 2 * j + flip;
            labels[x + 1] = a.names + 2 * j + (flip ^ 1);
        }
        let word: Vec<_> = positions.iter().map(|&s| labels[a.word[s]]).collect();
        let output = Monomial {
            pairs: a.pairs.clone(),
            factors: a
                .frame
                .iter()
                .enumerate()
                .map(|(i, &kind)| Factor {
                    kind,
                    labels: word[a.layout.slots(i)].to_vec(),
                })
                .collect(),
        };
        let transport = self.signed(positions, labels);
        let sign = if fixers.iter().any(|g| g.negative) {
            Sign::Zero
        } else if transport.negative ^ a.layout.negative {
            Sign::Negative
        } else {
            Sign::Positive
        };
        TensorCoverage {
            cover,
            layout: self.input.layout,
            output,
            word,
            sign,
            transport,
            fixers,
            order,
        }
    }
}
