//! Choice of a method and the common form of its result.

use super::compile::Arranged;
use super::group::SlotGroup;
use super::search;
use super::{Compiled, Factor, Grade, Layout, Metric, Monomial, Space, TensorError};
use crate::blocks::{self, BlockError, Shape};
use crate::coset::{self, Certificate};
use crate::order::Order;
use crate::{Generator, Sign};

/// The algorithm that produced a canonical form. All give the same one.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Method {
    /// Greedy dummy names with a search over arrangements of slots.
    Slots,
    /// Nested sorting. It applies if there are no contractions.
    Blocks,
    /// The general coset search on the compiled action.
    Cosets,
}

/// A symmetry of the monomial in its normal order.
///
/// The slots determine how the dummy indices are renamed, since each end of
/// a pair stands in one slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Symmetry {
    /// Whether the symmetry has the sign minus. The monomial is then zero.
    pub negative: bool,
    /// The positions that move, in increasing order, and their images.
    pub slots: Vec<(usize, usize)>,
    /// The factors that move, in increasing order, and their images.
    pub factors: Vec<(usize, usize)>,
}

/// How the canonical notation arises from the normal order of the input.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Transport {
    /// Whether the moves change the sign. This does not include
    /// [`Layout::negative`].
    pub negative: bool,
    /// The input position whose index is now at each position.
    pub slots: Vec<usize>,
    /// The input place of the factor now at each place.
    pub factors: Vec<usize>,
}

/// An exact count as a product, multiplied out on request.
#[derive(Clone, Debug)]
enum Count {
    Factors(Vec<usize>),
    Order(Order),
}

impl Count {
    fn order(&self) -> Order {
        match self {
            Self::Order(order) => order.clone(),
            Self::Factors(factors) => {
                // Join small factors before touching the long result.
                let mut order = Order::one();
                let mut pending: usize = 1;
                for &factor in factors {
                    pending = pending.checked_mul(factor).unwrap_or_else(|| {
                        order *= pending;
                        factor
                    });
                }
                order *= pending;
                order
            }
        }
    }
}

/// The least notation of a monomial, its sign and its symmetries.
#[derive(Clone, Debug)]
pub struct Canonical {
    names: usize,
    layout: Layout,
    input: Vec<usize>,
    monomial: Monomial,
    word: Vec<usize>,
    sign: Sign,
    transport: Transport,
    symmetries: Vec<Symmetry>,
    group_order: Count,
    stabiliser_order: Count,
    method: Method,
    visited: usize,
}

impl Canonical {
    /// Returns the sign of the canonical notation. It is zero exactly if the
    /// monomial vanishes by the declared rules.
    pub fn sign(&self) -> Sign {
        self.sign
    }

    /// Returns the canonical notation without its sign.
    ///
    /// Two nonzero monomials over the same declarations are equal up to sign
    /// by the declared rules exactly if these are equal.
    pub fn monomial(&self) -> &Monomial {
        &self.monomial
    }

    /// Returns the labels of the canonical notation from left to right.
    pub fn word(&self) -> &[usize] {
        &self.word
    }

    /// Returns the normal order of the input to which positions refer.
    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// Returns a route from the normal order to the canonical notation.
    pub fn transport(&self) -> &Transport {
        &self.transport
    }

    /// Returns generators of the group of all symmetries of the input.
    pub fn symmetries(&self) -> &[Symmetry] {
        &self.symmetries
    }

    /// Returns the order of the group of all signed moves.
    ///
    /// A move consists of a permutation of the slots, of the factors and of
    /// the ends of pairs, and of a sign.
    pub fn group_order(&self) -> Order {
        self.group_order.order()
    }

    /// Returns the number of signed moves that keep the notation, whatever
    /// their sign. This includes exchanges of equal factors without slots.
    pub fn stabiliser_order(&self) -> Order {
        self.stabiliser_order.order()
    }

    /// Returns the algorithm that found this result.
    pub fn method(&self) -> Method {
        self.method
    }

    /// Returns the number of search nodes, which is zero for sorting.
    pub fn visited(&self) -> usize {
        self.visited
    }

    /// Returns the transport as an element of the compiled action.
    pub fn transport_generator(&self) -> Generator {
        self.generator(
            self.transport.negative,
            self.transport.slots.clone(),
            &self.transport.factors,
            &self.word,
        )
    }

    /// Returns a symmetry as an element of the compiled action.
    pub fn symmetry_generator(&self, symmetry: &Symmetry) -> Generator {
        let mut slots: Vec<_> = (0..self.word.len()).collect();
        for &(from, to) in &symmetry.slots {
            slots[to] = from;
        }
        let mut factors: Vec<_> = (0..self.layout.factors.len()).collect();
        for &(from, to) in &symmetry.factors {
            factors[to] = from;
        }
        self.generator(symmetry.negative, slots, &factors, &self.input)
    }

    /// Completes a move of slots and factors by the labels it requires.
    fn generator(
        &self,
        negative: bool,
        slots: Vec<usize>,
        factors: &[usize],
        output: &[usize],
    ) -> Generator {
        let visible = self.names + 2 * self.monomial.pairs.iter().sum::<usize>();
        let mut labels: Vec<_> = (0..visible + factors.len()).collect();
        for (&source, &label) in slots.iter().zip(output) {
            labels[self.input[source]] = label;
        }
        for (to, from) in factors.iter().enumerate() {
            labels[visible + from] = visible + to;
        }
        Generator {
            negative,
            positions: slots,
            labels,
        }
    }
}

/// A canonical form with evidence for a reader that trusts no solver.
#[derive(Debug)]
pub struct Certified {
    compiled: Compiled,
    certificate: Certificate,
    monomial: Monomial,
}

impl Certified {
    /// Returns the action to which the certificate applies.
    pub fn compiled(&self) -> &Compiled {
        &self.compiled
    }

    /// Returns the evidence. [`coset::write_certificate`] writes it.
    ///
    /// Its sign does not include [`Layout::negative`].
    pub fn certificate(&self) -> &Certificate {
        &self.certificate
    }

    /// Returns the canonical notation without its sign.
    pub fn monomial(&self) -> &Monomial {
        &self.monomial
    }

    /// Returns the sign of the canonical notation.
    pub fn sign(&self) -> Sign {
        with_normalisation(self.certificate.sign(), &self.compiled.layout)
    }
}

fn with_normalisation(sign: Sign, layout: &Layout) -> Sign {
    match (sign, layout.negative) {
        (Sign::Positive, true) => Sign::Negative,
        (Sign::Negative, true) => Sign::Positive,
        (sign, _) => sign,
    }
}

/// What a method finds out about the word in normal order.
struct Answer {
    word: Vec<usize>,
    transport: Transport,
    symmetries: Vec<Symmetry>,
    group_order: Count,
    stabiliser_order: Count,
    method: Method,
    visited: usize,
}

impl Space {
    /// Finds the canonical notation of a monomial, its sign and symmetries.
    ///
    /// The budget limits the number of nodes of each search that is tried. A
    /// first search arranges slots and names dummies greedily. The general
    /// coset search follows if that one exceeds its budget. It is also used
    /// if a tensor in a contraction has more than 128 slot permutations, but
    /// not all permutations of its slots.
    ///
    /// # Errors
    ///
    /// Rejects a monomial that does not fit the declarations. Returns an error
    /// if all applicable searches exceed the budget, or if the general search
    /// is needed for a monomial that is too large to compile.
    pub fn canonicalise(
        &self,
        monomial: &Monomial,
        node_budget: usize,
    ) -> Result<Canonical, TensorError> {
        let arranged = self.arrange(monomial)?;
        let answer = match search::solve(self, &arranged, node_budget) {
            Some(Ok(outcome)) => self.read_search(&arranged, outcome),
            Some(Err(_)) => self.search_cosets(&arranged, node_budget)?,
            None => match self.sort_blocks(&arranged, node_budget) {
                Some(answer) => answer?,
                None => self.search_cosets(&arranged, node_budget)?,
            },
        };
        let sign = if answer.symmetries.iter().any(|symmetry| symmetry.negative) {
            Sign::Zero
        } else if answer.transport.negative {
            Sign::Negative
        } else {
            Sign::Positive
        };
        Ok(Canonical {
            names: arranged.names,
            monomial: arranged.monomial(&answer.word),
            sign: with_normalisation(sign, &arranged.layout),
            layout: arranged.layout,
            input: arranged.word,
            word: answer.word,
            transport: answer.transport,
            symmetries: answer.symmetries,
            group_order: answer.group_order,
            stabiliser_order: answer.stabiliser_order,
            method: answer.method,
            visited: answer.visited,
        })
    }

    /// Finds the canonical notation with evidence that can be replayed.
    ///
    /// This always uses the general coset search on [`Self::compile`]. It can
    /// need many more nodes than [`Self::canonicalise`].
    ///
    /// # Errors
    ///
    /// Returns the same errors as [`Self::compile`], and an error if the
    /// search exceeds the budget.
    pub fn certify(
        &self,
        monomial: &Monomial,
        node_budget: usize,
    ) -> Result<Certified, TensorError> {
        let arranged = self.arrange(monomial)?;
        let compiled = self.compile_arranged(&arranged)?;
        let certificate = coset::certify(
            &compiled.word,
            compiled.label_count,
            &compiled.generators,
            node_budget,
        )?;
        Ok(Certified {
            monomial: arranged.monomial(certificate.word()),
            compiled,
            certificate,
        })
    }

    fn read_search(&self, arranged: &Arranged, outcome: search::Outcome) -> Answer {
        let search::Outcome {
            word,
            targets,
            places,
            negative,
            fixers: mut symmetries,
            mut stabiliser_factors,
            visited,
        } = outcome;
        let mut group_factors = Vec::new();
        let mut odd_identity = false;
        let mut copies = 1;
        for (place, &kind) in arranged.frame.iter().enumerate() {
            let group = self.groups[kind]
                .as_ref()
                .expect("the search knows all slot groups");
            match group {
                SlotGroup::Listed(group) => group_factors.push(group.order),
                SlotGroup::Full { .. } => {
                    group_factors.extend(2..=self.declarations.kinds[kind].slots.len());
                }
            }
            odd_identity |= group.has_odd_identity();
            if arranged.exchangeable(self, place) {
                copies += 1;
                group_factors.push(copies);
            } else {
                copies = 1;
            }
        }
        for (metric, &count) in self.declarations.types.iter().zip(&arranged.pairs) {
            let ends = if *metric == Metric::None { 1 } else { 2 };
            group_factors.extend((1..=count).map(|pair| ends * pair));
        }
        if odd_identity {
            group_factors.push(2);
            stabiliser_factors.push(2);
            symmetries.push(Symmetry {
                negative: true,
                slots: Vec::new(),
                factors: Vec::new(),
            });
        }
        Answer {
            word,
            transport: Transport {
                negative,
                slots: inverse(&targets),
                factors: inverse(&places),
            },
            symmetries,
            group_order: Count::Factors(group_factors),
            stabiliser_order: Count::Factors(stabiliser_factors),
            method: Method::Slots,
            visited,
        }
    }

    fn search_cosets(&self, arranged: &Arranged, budget: usize) -> Result<Answer, TensorError> {
        let compiled = self.compile_arranged(arranged)?;
        let result = coset::canonicalise(
            &compiled.word,
            compiled.label_count,
            &compiled.generators,
            budget,
        )?;
        let visible = arranged.visible();
        let factor_images = |generator: &Generator| -> Vec<usize> {
            generator.labels[visible..]
                .iter()
                .map(|label| label - visible)
                .collect()
        };
        let symmetries = result
            .stabiliser_generators()
            .iter()
            .map(|fixer| Symmetry {
                negative: fixer.negative,
                slots: moved(&inverse(&fixer.positions)),
                factors: moved(&factor_images(fixer)),
            })
            .collect();
        let transporter = result.transporter();
        Ok(Answer {
            word: result.word().to_vec(),
            transport: Transport {
                negative: transporter.negative,
                slots: transporter.positions.clone(),
                factors: inverse(&factor_images(transporter)),
            },
            symmetries,
            group_order: Count::Order(result.group_order()),
            stabiliser_order: Count::Order(result.stabiliser_order()),
            method: Method::Cosets,
            visited: result.stats().visited,
        })
    }

    /// Sorts a product without contractions. Returns nothing if there are
    /// some, or factors without slots, whose exchanges a shape cannot record.
    fn sort_blocks(
        &self,
        arranged: &Arranged,
        budget: usize,
    ) -> Option<Result<Answer, TensorError>> {
        let Arranged {
            layout,
            frame,
            word,
            ..
        } = arranged;
        let kinds = &self.declarations.kinds;
        if arranged.pair_count() > 0 || frame.iter().any(|&kind| kinds[kind].slots.is_empty()) {
            return None;
        }
        let mut rows: Vec<Shape> = Vec::new();
        let mut copies = 1;
        for (place, &kind) in frame.iter().enumerate() {
            if arranged.exchangeable(self, place) {
                copies += 1;
                continue;
            }
            let shape = slot_shape(&kinds[kind]);
            rows.push(shape.copies(copies, kinds[kind].grade == Grade::Odd));
            copies = 1;
        }
        let result = match blocks::canonicalise(word, &Shape::Row(rows), budget) {
            Ok(result) => result,
            Err(BlockError::Cell(error)) => return Some(Err(error.into())),
            Err(error) => unreachable!("checked declarations give a valid shape: {error}"),
        };

        let sources = &result.transporter().positions;
        let owner = |slot: usize| layout.starts.partition_point(|&start| start <= slot) - 1;
        let mut symmetries = Vec::new();
        // The blocks describe symmetries of the least word. Move them back.
        for exchange in result.exchanges() {
            let mut slots = Vec::new();
            for offset in 0..exchange.width {
                let ends = [
                    sources[exchange.first + offset],
                    sources[exchange.second + offset],
                ];
                slots.extend([(ends[0], ends[1]), (ends[1], ends[0])]);
            }
            slots.sort_unstable();
            symmetries.push((exchange.negative, slots));
        }
        for (start, fixer) in result.cell_fixers() {
            let mut slots: Vec<_> = fixer
                .positions
                .iter()
                .enumerate()
                .map(|(to, from)| (sources[start + from], sources[start + to]))
                .filter(|(from, to)| from != to)
                .collect();
            slots.sort_unstable();
            symmetries.push((fixer.negative, slots));
        }
        let symmetries = symmetries
            .into_iter()
            .map(|(negative, slots)| {
                let mut factors: Vec<_> = slots
                    .iter()
                    .map(|&(from, to)| (owner(from), owner(to)))
                    .filter(|(from, to)| from != to)
                    .collect();
                factors.dedup();
                Symmetry {
                    negative,
                    slots,
                    factors,
                }
            })
            .collect();
        Some(Ok(Answer {
            word: result.word().to_vec(),
            transport: Transport {
                negative: result.transporter().negative,
                slots: sources.clone(),
                factors: (0..frame.len())
                    .map(|place| owner(sources[layout.starts[place]]))
                    .collect(),
            },
            symmetries,
            group_order: Count::Order(result.group_order()),
            stabiliser_order: Count::Order(result.stabiliser_order()),
            method: Method::Blocks,
            visited: 0,
        }))
    }
}

/// Describes a slot group, with a short form for full exchange symmetry.
fn slot_shape(kind: &super::TensorKind) -> Shape {
    let rank = kind.slots.len();
    let exchanges = |negative| {
        // Neighbouring exchanges with one sign generate all of them.
        let mut found = vec![false; rank.saturating_sub(1)];
        kind.moves.iter().all(|slot_move| {
            let images = moved(&slot_move.positions);
            let plain = matches!(images[..], [(a, b), _] if a + 1 == b);
            if plain {
                found[images[0].0] = true;
            }
            plain && slot_move.negative == negative
        }) && found.iter().all(|&found| found)
    };
    for negative in [false, true] {
        if exchanges(negative) {
            return Shape::slots(rank, negative);
        }
    }
    Shape::Cell {
        width: rank,
        moves: kind.moves.clone(),
    }
}

fn inverse(images: &[usize]) -> Vec<usize> {
    let mut result = vec![0; images.len()];
    for (point, &image) in images.iter().enumerate() {
        result[image] = point;
    }
    result
}

/// Returns the points that a permutation moves with their images.
fn moved(images: &[usize]) -> Vec<(usize, usize)> {
    images
        .iter()
        .copied()
        .enumerate()
        .filter(|(point, image)| point != image)
        .collect()
}

impl Arranged {
    /// The product in normal order with the given labels.
    fn monomial(&self, word: &[usize]) -> Monomial {
        Monomial {
            pairs: self.pairs.clone(),
            factors: self
                .frame
                .iter()
                .enumerate()
                .map(|(place, &kind)| Factor {
                    kind,
                    labels: word[self.layout.slots(place)].to_vec(),
                })
                .collect(),
        }
    }
}
