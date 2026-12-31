//! A second order on monomials with full local slot actions.
//!
//! The simple-graph encoding eliminates every dummy and slot vertex.
//! The flag encoding also handles repeated edges, loops, directed pairs,
//! names, odd factors and ordered factors.

mod coverage;

use super::compile::{Arranged, sorts_oddly};
use super::group::SlotGroup;
use super::{Factor, Layout, Metric, Monomial, Space, TensorError, Transport};
use crate::group::{Permutation, StabilizerChain};
use crate::order::Order;
use crate::sparse::{Flag, Graph, Labelling};
use crate::{Generator, Sign};
use std::fmt;

/// A malformed monomial or a slot group outside the full-action fragment.
#[derive(Debug)]
pub enum SparseError {
    /// Failure of the ordinary tensor validation.
    Tensor(TensorError),
    /// The used tensor kind does not have the full slot group.
    Restricted(usize),
}

impl fmt::Display for SparseError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Tensor(e) => e.fmt(out),
            Self::Restricted(i) => write!(out, "kind {i} does not permit all slot permutations"),
        }
    }
}

impl std::error::Error for SparseError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Tensor(e) => Some(e),
            Self::Restricted(_) => None,
        }
    }
}

fn inverse(p: &[usize]) -> Vec<usize> {
    let mut inv = vec![0; p.len()];
    for (i, &j) in p.iter().enumerate() {
        inv[j] = i;
    }
    inv
}

#[derive(Clone, Copy, Debug, Default)]
struct Character {
    alternating: bool,
    kernel: bool,
}

impl Space {
    fn character(&self, kind: usize) -> Result<Character, SparseError> {
        let k = &self.declarations.kinds[kind];
        let rank = k.slots.len();
        match &self.groups[kind] {
            Some(SlotGroup::Full {
                negative,
                odd_identity,
            }) => {
                return Ok(Character {
                    alternating: *negative,
                    kernel: *odd_identity,
                });
            }
            Some(SlotGroup::Listed(list)) => {
                if (2..=rank).try_fold(1usize, usize::checked_mul) != Some(list.order) {
                    return Err(SparseError::Restricted(kind));
                }
            }
            None => {
                // Only needed if the quick transposition test failed and
                // the group was too large to list. Degree is one rank.
                let generators: Vec<_> = k
                    .moves
                    .iter()
                    .map(|m| Permutation::new(m.positions.clone()).unwrap())
                    .collect();
                let chain = StabilizerChain::build(rank, &generators).unwrap();
                if chain.order_factors().iter().copied().product::<Order>() != (2..=rank).product()
                {
                    return Err(SparseError::Restricted(kind));
                }
            }
        }
        let alternating = k
            .moves
            .iter()
            .find(|m| sorts_oddly(&m.positions))
            .is_some_and(|m| m.negative);
        let kernel = k
            .moves
            .iter()
            .any(|m| m.negative != (alternating && sorts_oddly(&m.positions)));
        Ok(Character {
            alternating,
            kernel,
        })
    }

    /// Canonicalise using the sparse graph order. The returned monomial can
    /// differ from [Space::canonicalise], even for a nonzero product.
    /// All input transports and stabilisers refer to the normal layout.
    ///
    /// The fast path is one vertex per factor for a simple contraction
    /// graph. The more general path adds one vertex per slot. The search
    /// has no node budget and may take exponential time.
    ///
    /// # Errors
    ///
    /// Rejects invalid products and any used kind whose slot permutations
    /// do not generate the full symmetric group of its rank.
    pub fn canonicalise_sparse(
        &self,
        monomial: &Monomial,
    ) -> Result<SparseCanonical<'_>, SparseError> {
        let arranged = self.arrange(monomial).map_err(SparseError::Tensor)?;
        let mut chars = vec![None; self.declarations.kinds.len()];
        let mut kernel = false;
        for &kind in &arranged.frame {
            if chars[kind].is_none() {
                let c = self.character(kind)?;
                chars[kind] = Some(c);
                kernel |= c.kernel;
            }
        }
        let encoding = Encoding::build(self, arranged, chars);
        let labelling = encoding.graph.canonicalise();
        let (output, word, transport) = encoding.read(&labelling.image);
        let mut stabiliser = labelling.order.clone();
        let mut signs = encoding.signs(&labelling.generators);
        if kernel {
            stabiliser *= 2;
            signs.push(true);
        }
        let sign = if signs.contains(&true) {
            Sign::Zero
        } else if transport.negative ^ encoding.input.layout.negative {
            Sign::Negative
        } else {
            Sign::Positive
        };
        Ok(SparseCanonical {
            encoding,
            labelling,
            output,
            word,
            transport,
            stabiliser,
            signs,
            sign,
        })
    }
}

#[derive(Debug)]
struct Encoding<'a> {
    space: &'a Space,
    input: Arranged,
    graph: Graph,
    // At each input slot, the other factor in the simple case, else its
    // own flag vertex. A row is always a bijection onto the neighbours.
    ports: Vec<usize>,
    // Input slots in the order of the corresponding sorted neighbour rows.
    by_neighbour: Vec<usize>,
    alternating: Vec<bool>,
    odd: Vec<usize>,
    metrics: Vec<Metric>,
    sign_free: bool,
}

impl<'a> Encoding<'a> {
    fn build(space: &'a Space, input: Arranged, chars: Vec<Option<Character>>) -> Self {
        let d = &space.declarations;
        let n = input.frame.len();
        let mut colours = Vec::with_capacity(n);
        let mut odd = Vec::new();
        let mut alternating = Vec::new();
        let mut first = 0;
        for (i, &kind) in input.frame.iter().enumerate() {
            if i == 0 || !input.exchangeable(space, i - 1) {
                first = i;
            }
            colours.push(first);
            if d.kinds[kind].is_odd() {
                odd.push(i);
            }
            alternating.push(chars[kind].unwrap().alternating);
        }
        let mut metrics = Vec::with_capacity(input.pair_count());
        for (&m, &count) in d.types.iter().zip(&input.pairs) {
            metrics.extend(std::iter::repeat_n(m, count));
        }
        let sign_free = odd.len() < 2
            && !alternating.contains(&true)
            && !metrics.contains(&Metric::Antisymmetric);
        let mut owner = vec![0; input.visible()];
        for i in 0..n {
            for &label in &input.word[input.layout.slots(i)] {
                owner[label] = i;
            }
        }
        let simple = if input.names == 0 && !metrics.contains(&Metric::None) {
            let edges: Vec<_> = owner.chunks_exact(2).map(|p| (p[0], p[1])).collect();
            Graph::new(colours.clone(), &edges).ok()
        } else {
            None
        };
        let (graph, ports) = if let Some(g) = simple {
            (
                g,
                input.word.iter().map(|&x| owner[x ^ 1]).collect::<Vec<_>>(),
            )
        } else {
            // Fixed labels decorate flags. A directed pair marks its
            // polarity. Pair type is already determined by the owner kind.
            let mut flags = Vec::with_capacity(input.word.len());
            for i in 0..n {
                for j in input.layout.slots(i) {
                    let x = input.word[j];
                    let colour = if x < input.names {
                        3 + x
                    } else {
                        let end = x - input.names;
                        owner[x] = j;
                        if metrics[end / 2] == Metric::None {
                            1 + end % 2
                        } else {
                            0
                        }
                    };
                    flags.push(Flag {
                        owner: i,
                        colour,
                        mate: None,
                    });
                }
            }
            for pair in owner[input.names..].chunks_exact(2) {
                flags[pair[0]].mate = Some(pair[1]);
                flags[pair[1]].mate = Some(pair[0]);
            }
            let graph = Graph::from_flags(&colours, n, &flags)
                .expect("each contraction joins distinct flags once");
            (graph, (n..n + input.word.len()).collect())
        };
        let mut by_neighbour: Vec<_> = (0..input.word.len()).collect();
        if graph.len() == n {
            for v in 0..n {
                by_neighbour[input.layout.slots(v)].sort_unstable_by_key(|&s| ports[s]);
            }
        }
        Self {
            space,
            input,
            graph,
            ports,
            by_neighbour,
            alternating,
            odd,
            metrics,
            sign_free,
        }
    }

    fn signs(&self, generators: &[Vec<usize>]) -> Vec<bool> {
        if self.sign_free || generators.is_empty() {
            return vec![false; generators.len()];
        }
        let n = self.input.frame.len();
        if self.graph.len() == n {
            let alt = self.alternating.contains(&true);
            if self
                .alternating
                .iter()
                .enumerate()
                .all(|(i, &a)| a == alt || self.input.layout.slots(i).len() < 2)
            {
                return self.incidence_signs(generators, alt);
            }
        }
        generators
            .iter()
            .map(|p| {
                let slots = self.stabilising_slots(p);
                self.negative(&slots, &p[..n], &self.input.word)
            })
            .collect()
    }

    // Count the sign on incidences twice. In edge order, swapping whole
    // pairs is even. In vertex order, only odd-sized rows contribute to
    // the block sign. Graded factors and antisymmetric metrics toggle the
    // corresponding contributions. This identity is for loops of moves
    // returning to the input, not general transports between two words.
    fn incidence_signs(&self, generators: &[Vec<usize>], alt: bool) -> Vec<bool> {
        let n = self.graph.len();
        let mut active = vec![false; n];
        let mut edges = Vec::new();
        for (u, marked) in active.iter_mut().enumerate() {
            let row = self.input.layout.slots(u);
            *marked = alt && row.len() % 2 == 1;
            for i in row {
                let v = self.ports[i];
                let anti = self.metrics[self.input.word[i] / 2] == Metric::Antisymmetric;
                if u < v && alt != anti {
                    edges.push((u, v));
                }
            }
        }
        for &u in &self.odd {
            active[u] ^= true;
        }
        let mut seen = vec![false; n];
        generators
            .iter()
            .map(|p| {
                let mut negative = false;
                for &(u, v) in &edges {
                    negative ^= p[u] > p[v];
                }
                seen.fill(false);
                for (i, &marked) in active.iter().enumerate() {
                    if marked && !seen[i] {
                        let mut v = p[i];
                        while v != i {
                            seen[v] = true;
                            negative ^= true;
                            v = p[v];
                        }
                    }
                }
                negative
            })
            .collect()
    }

    // 'factors' can be a pushforward or its inverse: parity agrees.
    fn negative(&self, slots: &[usize], factors: &[usize], output: &[usize]) -> bool {
        let mut parity = self.odd.len() > 1
            && sorts_oddly(&self.odd.iter().map(|&i| factors[i]).collect::<Vec<_>>());
        for (i, &alternating) in self.alternating.iter().enumerate() {
            if !alternating {
                continue;
            }
            let row = &slots[self.input.layout.slots(i)];
            if row.len() <= 8 {
                for (j, &v) in row.iter().enumerate() {
                    for &x in &row[..j] {
                        parity ^= x > v;
                    }
                }
            } else {
                parity ^= sorts_oddly(row);
            }
        }
        let base = self.input.names;
        for (&s, &label) in slots.iter().zip(output) {
            if label >= base
                && (label - base) % 2 == 0
                && self.metrics[(label - base) / 2] == Metric::Antisymmetric
            {
                parity ^= (self.input.word[s] - base) % 2 == 1;
            }
        }
        parity
    }

    fn stabilising_slots(&self, p: &[usize]) -> Vec<usize> {
        let n = self.input.frame.len();
        if self.graph.len() != n {
            return inverse(&p[n..].iter().map(|&v| v - n).collect::<Vec<_>>());
        }
        let mut slots = vec![0; self.ports.len()];
        for (v, &w) in p.iter().enumerate() {
            let neighbours = &self.graph.adjacency()[w];
            let row = &self.by_neighbour[self.input.layout.slots(w)];
            for s in self.input.layout.slots(v) {
                let j = neighbours.binary_search(&p[self.ports[s]]).unwrap();
                slots[row[j]] = s;
            }
        }
        slots
    }

    fn read(&self, image: &[usize]) -> (Monomial, Vec<usize>, Transport) {
        let a = &self.input;
        let factors = inverse(&image[..a.frame.len()]);
        let mut slots = Vec::with_capacity(a.word.len());
        let mut word = Vec::with_capacity(a.word.len());
        let mut output = Monomial {
            pairs: a.pairs.clone(),
            factors: Vec::new(),
        };
        let mut next = Vec::new();
        let mut base = a.names;
        for &pairs in &a.pairs {
            next.push(base);
            base += 2 * pairs;
        }
        let mut names = vec![usize::MAX; base];
        for &v in &factors {
            let start = slots.len();
            slots.extend(a.layout.slots(v));
            slots[start..].sort_unstable_by_key(|&s| image[self.ports[s]]);
            let kind = a.frame[v];
            let types = &self.space.declarations.kinds[kind].slots;
            for (&s, &ty) in slots[start..].iter().zip(types) {
                let x = a.word[s];
                if x < a.names {
                    word.push(x);
                    continue;
                }
                let end = x - a.names;
                if names[x] == usize::MAX {
                    let flip = usize::from(self.metrics[end / 2] == Metric::None) * (end % 2);
                    names[x] = next[ty] + flip;
                    names[a.names + (end ^ 1)] = next[ty] + (flip ^ 1);
                    next[ty] += 2;
                }
                word.push(names[x]);
            }
            output.factors.push(Factor {
                kind,
                labels: word[start..].to_vec(),
            });
        }
        let negative = self.negative(&slots, &factors, &word);
        (
            output,
            word,
            Transport {
                negative,
                slots,
                factors,
            },
        )
    }

    fn generator(
        &self,
        slots: Vec<usize>,
        factors: &[usize],
        output: &[usize],
        negative: bool,
    ) -> Generator {
        let visible = self.input.visible();
        let mut labels: Vec<_> = (0..visible + factors.len()).collect();
        for (&s, &label) in slots.iter().zip(output) {
            labels[self.input.word[s]] = label;
        }
        for (i, &v) in factors.iter().enumerate() {
            labels[visible + i] = visible + v;
        }
        Generator {
            positions: slots,
            labels,
            negative,
        }
    }
}

/// A canonical product in graph order and a coset of all transports.
/// Vertex maps in the labelling are pushforwards. Expanded tensor
/// generators use the same conventions as [super::Compiled].
#[derive(Debug)]
pub struct SparseCanonical<'a> {
    encoding: Encoding<'a>,
    labelling: Labelling,
    output: Monomial,
    word: Vec<usize>,
    transport: Transport,
    stabiliser: Order,
    signs: Vec<bool>,
    sign: Sign,
}

impl SparseCanonical<'_> {
    /// Canonical product without its sign.
    pub fn monomial(&self) -> &Monomial {
        &self.output
    }
    /// Labels in canonical slot order.
    pub fn word(&self) -> &[usize] {
        &self.word
    }
    /// Sign relative to the written input, zero for an odd stabiliser.
    pub fn sign(&self) -> Sign {
        self.sign
    }
    /// Sorting from written order to the frame used by the generators.
    pub fn layout(&self) -> &Layout {
        &self.encoding.input.layout
    }
    /// One transport from the normal layout. At zero its sign is arbitrary.
    pub fn transport(&self) -> &Transport {
        &self.transport
    }
    /// Graph on the input factors, followed by flags where necessary.
    pub fn graph(&self) -> &Graph {
        &self.encoding.graph
    }
    /// Canonical vertex map and automorphism generators of [Self::graph].
    pub fn labelling(&self) -> &Labelling {
        &self.labelling
    }
    /// The solver's order for the signed stabiliser. A pure sign flip, when
    /// present in the declared slot action, doubles the graph group order.
    /// Witness replay confirms a subgroup of this order, a lower bound.
    pub fn stabiliser_order(&self) -> &Order {
        &self.stabiliser
    }
    /// Signs of the input stabiliser generators. The graph generators come
    /// first. A final pure sign change occurs only for inconsistent signs.
    pub fn generator_signs(&self) -> &[bool] {
        &self.signs
    }
    /// Exact order of the full signed move group. Evaluated on demand.
    pub fn group_order(&self) -> Order {
        let a = &self.encoding.input;
        let space = self.encoding.space;
        let mut order = Order::one();
        let mut pending = 1usize;
        let mut multiply = |k: usize| {
            pending = pending.checked_mul(k).unwrap_or_else(|| {
                order *= pending;
                k
            });
        };
        let mut copies = 1;
        for (i, &k) in a.frame.iter().enumerate() {
            if i > 0 && a.exchangeable(space, i - 1) {
                copies += 1;
                multiply(copies);
            } else {
                copies = 1;
            }
            for j in 2..=space.declarations.kinds[k].slots.len() {
                multiply(j);
            }
        }
        for (&m, &count) in space.declarations.types.iter().zip(&a.pairs) {
            for j in 1..=count {
                multiply(j);
                if m != Metric::None {
                    multiply(2);
                }
            }
        }
        if self.signs.len() != self.labelling.generators.len() {
            multiply(2);
        }
        order *= pending;
        order
    }
    /// Expand one transport, including dummy names and hidden factor labels.
    pub fn transport_generator(&self) -> Generator {
        self.encoding.generator(
            self.transport.slots.clone(),
            &self.labelling.image[..self.transport.factors.len()],
            &self.word,
            self.transport.negative,
        )
    }
    /// Expand one signed stabiliser generator. Returns `None` if out of range.
    pub fn symmetry_generator(&self, i: usize) -> Option<Generator> {
        let negative = *self.signs.get(i)?;
        let a = &self.encoding.input;
        Some(match self.labelling.generators.get(i) {
            Some(p) => self.encoding.generator(
                self.encoding.stabilising_slots(p),
                &p[..a.frame.len()],
                &a.word,
                negative,
            ),
            None => Generator {
                negative,
                positions: (0..a.word.len()).collect(),
                labels: (0..a.visible() + a.frame.len()).collect(),
            },
        })
    }

    /// Compose this transport with the inverse of the other's. Returns
    /// `None` for different declarations or inequivalent unsigned inputs.
    /// Positions and sign refer to normal layouts. XOR both layout signs
    /// into the returned sign to get the corresponding written operation.
    pub fn transport_to(&self, other: &SparseCanonical<'_>) -> Option<Generator> {
        if self.encoding.space.declarations != other.encoding.space.declarations
            || self.output != other.output
        {
            return None;
        }
        let a = self.transport_generator();
        let b = other.transport_generator();
        let labels = inverse(&b.labels);
        Some(Generator {
            negative: a.negative ^ b.negative,
            positions: inverse(&b.positions)
                .into_iter()
                .map(|i| a.positions[i])
                .collect(),
            labels: a.labels.into_iter().map(|i| labels[i]).collect(),
        })
    }
}
