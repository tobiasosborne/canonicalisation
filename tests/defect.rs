//! Tests of the compressed defect engine against explicit fusion trees.

use canonicalisation::crossed::models::*;
use canonicalisation::crossed::{CrossedData, CrossedFusion, Group, Number, Phase};
use canonicalisation::defect::{
    Braid, Channel, Crossing, DefectError, DefectState, Dyadic, Exchange, MAX_DEFECTS, Operation,
    Recorder, Species, Trace, TraceError,
};

const VAC: Channel = Channel::Vacuum;
const FER: Channel = Channel::Fermion;

/// Deterministic generator from splitmix64.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: usize) -> usize {
        ((self.next() >> 32) as usize) % bound
    }

    fn channel(&mut self) -> Channel {
        Channel::new(self.next() >> 63 == 1)
    }

    fn crossing(&mut self, count: usize) -> Crossing {
        Crossing {
            at: self.below(count - 1),
            inverse: self.next() >> 63 == 1,
        }
    }

    fn distinct(&mut self, count: usize) -> (usize, usize) {
        let i = self.below(count);
        (i, (i + 1 + self.below(count - 1)) % count)
    }
}

/// All sixteen choices of three signs and a species.
fn theories() -> impl Iterator<Item = (Signs, Species)> {
    Signs::all()
        .into_iter()
        .flat_map(|signs| [Species::Plus, Species::Minus].map(|species| (signs, species)))
}

/// An oracle that knows nothing about pairs, Majorana operators or chirality.
///
/// A basis vector is a left comb. It lists every intermediate charge as the
/// defects are fused in from the left. Operators on neighbours come from the
/// general rule F^-1 D F with entries looked up in the crossed tables.
struct Comb {
    data: CrossedData,
    defect: usize,
    trees: Vec<Vec<usize>>,
}

type Vector = Vec<Number>;

impl Comb {
    fn new(signs: Signs, species: Species, count: usize) -> Self {
        let data = toric_duality(signs);
        let defect = species.label();
        let mut trees = vec![vec![VACUUM]];
        for _ in 0..count {
            trees = trees
                .into_iter()
                .flat_map(|tree| {
                    let last = *tree.last().unwrap();
                    let next = data.fusion().channels(last, defect).to_vec();
                    next.into_iter()
                        .map(move |c| tree.iter().copied().chain([c]).collect::<Vec<_>>())
                })
                .collect();
        }
        Self {
            data,
            defect,
            trees,
        }
    }

    /// The tree in which neighbours `2j` and `2j + 1` fuse to `channels[j]`.
    fn basis(&self, channels: &[Channel]) -> Vector {
        let mut tree = vec![VACUUM];
        let count = self.trees[0].len() - 1;
        let mut total = VAC;
        for i in 1..=count {
            tree.push(if i % 2 == 1 {
                self.defect
            } else {
                total = total ^ channels[i / 2 - 1];
                if total == FER { PSI } else { VACUUM }
            });
        }
        let mut vector = vec![Number::ZERO; self.trees.len()];
        let index = self.trees.iter().position(|x| *x == tree).unwrap();
        vector[index] = Number::ONE;
        vector
    }

    /// Applies the operator with the given eigenvalue in each channel of
    /// defects `i` and `i + 1`.
    fn local(&self, i: usize, vector: &[Number], value: impl Fn(usize) -> Phase) -> Vector {
        let s = self.defect;
        let mut image = vec![Number::ZERO; vector.len()];
        for (tree, &amplitude) in self.trees.iter().zip(vector) {
            if amplitude == Number::ZERO {
                continue;
            }
            let (a, e, d) = (tree[i], tree[i + 1], tree[i + 2]);
            for (k, other) in self.trees.iter().enumerate() {
                let elsewhere = (0..tree.len()).all(|n| n == i + 1 || tree[n] == other[n]);
                if !elsewhere {
                    continue;
                }
                for &f in self.data.fusion().channels(s, s) {
                    let there = self.data.f([a, s, s, d, e, f]);
                    let back = self.data.f([a, s, s, d, other[i + 1], f]).conjugate();
                    image[k] = image[k] + amplitude * there * value(f) * back;
                }
            }
        }
        image
    }

    fn cross(&self, crossing: Crossing, vector: &[Number]) -> Vector {
        self.local(crossing.at, vector, |f| {
            let r = self.data.r(self.defect, self.defect, f);
            if crossing.inverse { r.inverse() } else { r }
        })
    }

    /// Moves defect `j` next to `i`, reads the channel and moves back.
    fn channel(&self, i: usize, j: usize, vector: &[Number], chirality: i32) -> Vector {
        let there = |at| Crossing {
            at,
            inverse: chirality < 0,
        };
        let mut vector = vector.to_vec();
        for at in (i + 1..j).rev() {
            vector = self.cross(there(at), &vector);
        }
        vector = self.local(i, &vector, |f| Phase::sign(f == PSI));
        for at in i + 1..j {
            vector = self.cross(there(at).inverted(), &vector);
        }
        vector
    }

    fn project(
        &self,
        (i, j): (usize, usize),
        channel: Channel,
        vector: &[Number],
        chirality: i32,
    ) -> Vector {
        let sign = Phase::sign(channel == FER);
        let half = Number::new([1, 0, 0, 0, 0, 0, 0, 0], 1);
        self.channel(i.min(j), i.max(j), vector, chirality)
            .iter()
            .zip(vector)
            .map(|(&p, &v)| (v + p * sign) * half)
            .collect()
    }

    /// A vector fixed by all listed channels.
    fn matched(&self, state: &DefectState) -> Vector {
        let pairs = state.count() / 2;
        for bits in 0..1_usize << pairs {
            let channels: Vec<_> = (0..pairs)
                .map(|j| Channel::new(bits >> j & 1 == 1))
                .collect();
            let mut vector = self.basis(&channels);
            for (i, j, channel) in state.pairs() {
                vector = self.project((i, j), channel, &vector, state.exchange().chirality());
            }
            if norm(&vector) != Number::ZERO {
                return vector;
            }
        }
        panic!("the channels of disjoint pairs are compatible");
    }

    fn assert_describes(&self, state: &DefectState, vector: &[Number]) {
        let x = state.exchange().chirality();
        for (i, j, channel) in state.pairs() {
            let image = self.channel(i, j, vector, x);
            let sign = Phase::sign(channel == FER);
            let expected: Vec<_> = vector.iter().map(|&v| v * sign).collect();
            assert_eq!(image, expected, "defects {i} and {j}");
        }
    }
}

fn inner(left: &[Number], right: &[Number]) -> Number {
    let terms = left.iter().zip(right);
    terms.map(|(&a, &b)| a.conjugate() * b).sum()
}

fn norm(vector: &[Number]) -> Number {
    inner(vector, vector)
}

fn number(probability: Dyadic) -> Number {
    match probability.halvings() {
        None => Number::ZERO,
        Some(k) => Number::new([1, 0, 0, 0, 0, 0, 0, 0], k as u32),
    }
}

/// Every state of `count` defects in which each defect has a partner.
fn all_states(exchange: Exchange, count: usize) -> Vec<DefectState> {
    fn matchings(free: &[usize]) -> Vec<Vec<(usize, usize)>> {
        let Some((&first, rest)) = free.split_first() else {
            return vec![Vec::new()];
        };
        let mut all = Vec::new();
        for (k, &second) in rest.iter().enumerate() {
            let mut remaining = rest.to_vec();
            remaining.remove(k);
            for mut matching in matchings(&remaining) {
                matching.push((first, second));
                all.push(matching);
            }
        }
        all
    }
    let defects: Vec<_> = (0..count).collect();
    let mut states = Vec::new();
    for matching in matchings(&defects) {
        for bits in 0..1_usize << (count / 2) {
            let pairs = matching.iter().enumerate();
            let pairs = pairs.map(|(k, &(i, j))| (i, j, Channel::new(bits >> k & 1 == 1)));
            states.push(DefectState::from_pairs(exchange, count, pairs).unwrap());
        }
    }
    states
}

#[test]
fn exchange_operators_match_the_crossed_tables_exactly() {
    let count = 6;
    for (signs, species) in theories() {
        let comb = Comb::new(signs, species, count);
        let exchange = Exchange::new(signs, species);
        let x = exchange.chirality();
        let sign = |bit| if bit { -1 } else { 1 };
        assert_eq!(x, sign(species == Species::Minus) * sign(signs.fermion));
        // B = c (1 + i x P) / sqrt(2) with P = -i g g'.
        let turn = Phase::I.pow(x);
        let c = Number::sqrt_two_power(-1) * exchange.scalar();
        for k in 0..comb.trees.len() {
            let mut vector = vec![Number::ZERO; comb.trees.len()];
            vector[k] = Number::ONE;
            let run = |word: &[Crossing]| {
                let start = vector.clone();
                word.iter().fold(start, |v, &w| comb.cross(w, &v))
            };
            let b = Crossing::positive;
            for i in 0..count - 1 {
                let p = comb.local(i, &vector, |f| Phase::sign(f == PSI));
                let expected: Vec<_> = vector
                    .iter()
                    .zip(&p)
                    .map(|(&v, &p)| (v + p * turn) * c)
                    .collect();
                assert_eq!(run(&[b(i)]), expected);
                assert_eq!(run(&[b(i), b(i).inverted()]), vector);
                for j in i + 1..count - 1 {
                    if j == i + 1 {
                        assert_eq!(run(&[b(i), b(j), b(i)]), run(&[b(j), b(i), b(j)]));
                        assert_ne!(run(&[b(i), b(j)]), run(&[b(j), b(i)]));
                    } else {
                        assert_eq!(run(&[b(i), b(j)]), run(&[b(j), b(i)]));
                    }
                }
            }
        }
    }
}

/// Random exchanges and projections in every theory, compared after each step
/// with exact amplitudes on fusion trees.
#[test]
fn random_programs_agree_with_fusion_trees() {
    let mut random = Random(1);
    let mut halvings = 0;
    for (signs, species) in theories() {
        for count in [2, 4, 6, 8] {
            let comb = Comb::new(signs, species, count);
            let exchange = Exchange::new(signs, species);
            let channels: Vec<_> = (0..count / 2).map(|_| random.channel()).collect();
            let mut state = DefectState::basis(exchange, &channels).unwrap();
            let mut vector = comb.basis(&channels);
            let total = state.total();
            assert_eq!(total, channels.into_iter().sum());
            for _ in 0..24 {
                if random.below(3) < 2 {
                    let crossing = random.crossing(count);
                    state.cross(crossing).unwrap();
                    vector = comb.cross(crossing, &vector);
                } else {
                    let (i, j) = random.distinct(count);
                    let wanted = random.channel();
                    let before = state.clone();
                    let image = comb.project((i, j), wanted, &vector, exchange.chirality());
                    let probability = match state.project(i, j, wanted) {
                        Ok(probability) => probability,
                        Err(error) => {
                            let (first, second) = (i, j);
                            assert_eq!(error, DefectError::Impossible { first, second });
                            assert_eq!(state, before);
                            Dyadic::ZERO
                        }
                    };
                    assert_eq!(norm(&image), norm(&vector) * number(probability));
                    if !probability.is_zero() {
                        halvings += probability.halvings().unwrap();
                        vector = image;
                    }
                }
                comb.assert_describes(&state, &vector);
                assert_eq!(state.total(), total);
            }
        }
    }
    assert!(halvings > 100, "too few undecided measurements");
}

#[test]
fn an_odd_line_is_an_even_line_with_a_spectator() {
    let mut random = Random(2);
    for (signs, species) in theories() {
        let comb = Comb::new(signs, species, 5);
        let exchange = Exchange::new(signs, species);
        let channels: Vec<_> = (0..3).map(|_| random.channel()).collect();
        let mut state = DefectState::basis(exchange, &channels).unwrap();
        let mut vector = comb.basis(&channels);
        for _ in 0..30 {
            let crossing = random.crossing(5);
            state.cross(crossing).unwrap();
            vector = comb.cross(crossing, &vector);
            for (i, j, channel) in state.pairs().filter(|&(_, j, _)| j < 5) {
                let image = comb.channel(i, j, &vector, exchange.chirality());
                let sign = Phase::sign(channel == FER);
                assert!(image.iter().zip(&vector).all(|(&p, &v)| p == v * sign));
            }
        }
    }
}

/// All 12 states of four defects and all 120 states of six defects.
#[test]
fn overlaps_and_charges_are_exact_for_every_small_state() {
    let (signs, species) = (Signs::all()[5], Species::Plus);
    let exchange = Exchange::new(signs, species);
    let x = exchange.chirality();
    for (count, size) in [(4, 12), (6, 120)] {
        let comb = Comb::new(signs, species, count);
        let states = all_states(exchange, count);
        assert_eq!(states.len(), size);
        let vectors: Vec<_> = states.iter().map(|s| comb.matched(s)).collect();
        for (a, u) in states.iter().zip(&vectors) {
            comb.assert_describes(a, u);
            for (b, v) in states.iter().zip(&vectors) {
                let overlap = a.overlap(b).unwrap();
                let product = inner(u, v);
                assert_eq!(
                    product * product.conjugate(),
                    norm(u) * norm(v) * number(overlap.probability())
                );
                assert_eq!(
                    overlap.probability().is_zero(),
                    overlap.conflict().is_some()
                );
                if let Some(set) = overlap.conflict() {
                    let (left, right) = (a.parity(set).unwrap(), b.parity(set).unwrap());
                    assert_eq!(left.unwrap() ^ right.unwrap(), FER);
                }
                assert_eq!(a == b, overlap.probability() == Dyadic::ONE);
            }
            for bits in 0..1_u32 << count {
                let set: Vec<_> = (0..count).filter(|&i| bits >> i & 1 == 1).collect();
                if set.len() % 2 == 1 {
                    let size = set.len();
                    assert_eq!(a.parity(&set), Err(DefectError::OddSet { size }));
                    continue;
                }
                let image = set.chunks(2).fold(u.clone(), |vector, pair| {
                    comb.channel(pair[0], pair[1], &vector, x)
                });
                let expectation = inner(u, &image);
                let expected = match a.parity(&set).unwrap() {
                    None => Number::ZERO,
                    Some(charge) => norm(u) * Phase::sign(charge == FER),
                };
                assert_eq!(expectation, expected, "{set:?}");
                if let (Some(&first), Some(&last)) = (set.first(), set.last()) {
                    if last - first + 1 == set.len() {
                        assert_eq!(a.segment(first..last + 1), a.parity(&set));
                    }
                }
            }
        }
    }
}

/// Outcome probabilities of all pairs add to one for each of 1680 states.
#[test]
fn basis_probabilities_of_eight_defects_add_to_one() {
    let exchange = Exchange::new(Signs::default(), Species::Minus);
    let states = all_states(exchange, 8);
    assert_eq!(states.len(), 105 * 16);
    let basis: Vec<_> = (0..16)
        .map(|bits| {
            let channels: Vec<_> = (0..4).map(|j| Channel::new(bits >> j & 1 == 1)).collect();
            DefectState::basis(exchange, &channels).unwrap()
        })
        .collect();
    for state in &states {
        let probabilities = basis
            .iter()
            .map(|b| state.overlap(b).unwrap().probability());
        assert_eq!(probabilities.map(number).sum::<Number>(), Number::ONE);
    }
}

#[test]
fn braids_compose_and_agree_with_single_exchanges() {
    let mut random = Random(3);
    for (signs, species) in theories() {
        let exchange = Exchange::new(signs, species);
        for count in [2, 4, 10] {
            let mut word = |length| -> Vec<_> {
                (0..length)
                    .map(|_| random.crossing(count))
                    .collect::<Vec<_>>()
            };
            let (first, second) = (word(17), word(9));
            let make =
                |word: &[Crossing]| Braid::from_crossings(exchange, count, word.to_vec()).unwrap();
            let (a, b) = (make(&first), make(&second));
            let both = [first.clone(), second].concat();
            assert_eq!(a.then(&b).unwrap(), make(&both));
            let back: Vec<_> = first.iter().rev().map(|c| c.inverted()).collect();
            assert_eq!(a.inverse(), make(&back));
            let identity = Braid::identity(exchange, count).unwrap();
            assert_eq!(a.then(&a.inverse()).unwrap(), identity);

            let mut power = identity.clone();
            for exponent in 0..40 {
                assert_eq!(a.power(exponent), power, "{exponent}");
                assert_eq!(a.power(-exponent), power.inverse());
                power = power.then(&a).unwrap();
            }
            let (m, n) = (123_456_789_012_345_678_901_i128, 987_654_321);
            assert_eq!(a.power(m).then(&a.power(n)).unwrap(), a.power(m + n));
            assert_eq!(
                a.power(i128::MIN),
                a.power(i128::MAX).then(&a).unwrap().inverse()
            );

            let channels: Vec<_> = (0..count / 2).map(|j| Channel::new(j % 3 == 1)).collect();
            let mut stepwise = DefectState::basis(exchange, &channels).unwrap();
            let mut at_once = stepwise.clone();
            both.iter().for_each(|&c| stepwise.cross(c).unwrap());
            at_once.apply(&make(&both)).unwrap();
            assert_eq!(stepwise, at_once);
        }
    }
}

/// Decides equality up to a phase from matrices on the fusion trees.
#[test]
fn braid_equality_matches_exact_matrices_in_each_charge_sector() {
    let (signs, species) = (Signs::default(), Species::Plus);
    let exchange = Exchange::new(signs, species);
    let mut random = Random(4);
    for count in [2, 4, 6] {
        let comb = Comb::new(signs, species, count);
        let mut found = [0, 0];
        for _ in 0..60 {
            let length = random.below(6);
            let words: [Vec<Crossing>; 2] =
                std::array::from_fn(|_| (0..length).map(|_| random.crossing(count)).collect());
            let [a, b] = words
                .each_ref()
                .map(|w| Braid::from_crossings(exchange, count, w.iter().copied()).unwrap());
            for total in [VAC, FER] {
                let charge = if total == FER { PSI } else { VACUUM };
                let columns = |word: &[Crossing]| -> Vec<Number> {
                    let mut entries = Vec::new();
                    for (k, tree) in comb.trees.iter().enumerate() {
                        if tree[count] != charge {
                            continue;
                        }
                        let mut vector = vec![Number::ZERO; comb.trees.len()];
                        vector[k] = Number::ONE;
                        entries.extend(word.iter().fold(vector, |v, &c| comb.cross(c, &v)));
                    }
                    entries
                };
                let (u, v) = (columns(&words[0]), columns(&words[1]));
                // Unitaries are proportional exactly when |tr U* V| is maximal.
                let states = comb.trees.iter().filter(|t| t[count] == charge).count();
                let trace = inner(&u, &v);
                let equal = trace * trace.conjugate() == Number::from((states * states) as i32);
                let difference = a.difference(&b, total).unwrap();
                assert_eq!(difference.is_none(), equal, "{words:?} {total}");
                found[usize::from(equal)] += 1;
            }
        }
        assert!(found[1] > 5, "{count} {found:?}");
        assert!(count == 2 || found[0] > 5, "{count} {found:?}");
    }
}

#[test]
fn four_defects_do_not_distinguish_the_outer_exchanges() {
    let exchange = Exchange::new(Signs::default(), Species::Plus);
    let braid = |at| Braid::from_crossings(exchange, 4, [Crossing::positive(at)]).unwrap();
    // P_01 P_23 is the total sign, so B_0 = B_2 for total charge one.
    assert_eq!(braid(0).difference(&braid(2), VAC), Ok(None));
    assert!(braid(0).difference(&braid(2), FER).unwrap().is_some());
    assert_eq!(braid(0).difference(&braid(2).inverse(), FER), Ok(None));
    assert!(braid(0).difference(&braid(1), VAC).unwrap().is_some());
}

/// Exchanges any two defects by three projections with an auxiliary pair.
#[test]
fn projections_with_an_auxiliary_pair_exchange_defects() {
    for (signs, species) in theories() {
        let exchange = Exchange::new(signs, species);
        for (outcomes, data) in
            (0..8).flat_map(|k| all_states(exchange, 4).into_iter().map(move |s| (k, s)))
        {
            let bit = |k: usize| Channel::new(outcomes >> k & 1 == 1);
            // Defects 0 to 3 carry the state. Pair 4, 5 is auxiliary.
            let pair = DefectState::basis(exchange, &[bit(0)]).unwrap();
            for (i, j) in (0..4).flat_map(|j| (0..j).map(move |i| (i, j))) {
                let mut state = data.join(&pair).unwrap();
                let half = Ok(Dyadic::HALF);
                assert_eq!(state.project(i, 4, bit(1)), half);
                assert_eq!(state.project(j, 4, bit(2)), half);
                assert_eq!(state.project(4, 5, bit(0)), half);
                let (left, right) = state.separate(0..4).unwrap();
                assert_eq!(right, pair);

                // The sign along i-4-j is minus the product of both outcomes.
                // It sends g_i to -y g_j and g_j to y g_i.
                let positive = bit(1) != bit(2);
                let image = |a: usize| match a {
                    _ if a == i => (j, positive),
                    _ if a == j => (i, !positive),
                    _ => (a, false),
                };
                let pairs = data.pairs().map(|(a, b, channel)| {
                    let ((a, u), (b, v)) = (image(a), image(b));
                    (a, b, channel ^ Channel::new(u ^ v ^ (a > b)))
                });
                let expected = DefectState::from_pairs(exchange, 4, pairs).unwrap();
                assert_eq!(left, expected, "{outcomes:03b}");
                if j == i + 1 {
                    let mut crossed = data.clone();
                    let inverse = positive != (exchange.chirality() == 1);
                    crossed.cross(Crossing { at: i, inverse }).unwrap();
                    assert_eq!(left, crossed);
                }
            }
        }
    }
}

#[test]
fn separate_keeps_every_charge() {
    let exchange = Exchange::new(Signs::default(), Species::Plus);
    let mut separated = 0;
    for state in all_states(exchange, 6) {
        for start in 0..=4 {
            let range = start..start + 2;
            let Ok((inside, outside)) = state.separate(range.clone()) else {
                assert_eq!(state.split_pairs(range), Ok(2));
                assert_eq!(state.channel(start, start + 1), Ok(None));
                continue;
            };
            separated += 1;
            assert_eq!(inside.total(), state.segment(range).unwrap().unwrap());
            assert_eq!(inside.total() ^ outside.total(), state.total());
            for bits in (0..16_u32).filter(|bits| bits.count_ones() % 2 == 0) {
                let set: Vec<_> = (0..4).filter(|&i| bits >> i & 1 == 1).collect();
                let old = |i: usize| if i < start { i } else { i + 2 };
                let whole: Vec<_> = set.iter().map(|&i| old(i)).collect();
                assert_eq!(outside.parity(&set), state.parity(&whole));
            }
            if start == 4 {
                assert_eq!(outside.join(&inside).unwrap(), state);
            }
        }
    }
    assert_eq!(separated, 5 * 3 * 8);
}

/// Kitaev's eight Ising anyon theories, as crossed data for the trivial group.
fn ising(index: i32) -> CrossedData {
    let (one, sigma, psi) = (0, 1, 2);
    let fusion = CrossedFusion::new(
        Group::cyclic(1),
        vec![0; 3],
        vec![vec![0, 1, 2]],
        vec![
            vec![vec![0], vec![1], vec![2]],
            vec![vec![1], vec![0, 2], vec![1]],
            vec![vec![2], vec![1], vec![0]],
        ],
    )
    .unwrap();
    let schur = Phase::sign(index.rem_euclid(16) % 16 / 2 % 4 == 1 || index % 16 / 2 % 4 == 2);
    CrossedData::new(
        fusion,
        |[a, b, c, d, e, f]| match [a, b, c, d] {
            [1, 1, 1, 1] => Number::sqrt_two_power(-1) * (schur * Phase::sign(e == 2 && f == 2)),
            [2, 1, 2, 1] | [1, 2, 1, 2] => -Number::ONE,
            _ => Number::ONE,
        },
        |a, b, c| {
            if a == sigma && b == sigma {
                schur * Phase::new(if c == one { -index } else { 3 * index })
            } else if a == psi && b == psi {
                Phase::MINUS_ONE
            } else if a == one || b == one {
                Phase::ONE
            } else {
                Phase::I.pow(-index)
            }
        },
        |_, _, _, _| Phase::ONE,
        |_, _, _| Phase::ONE,
    )
    .unwrap()
}

#[test]
fn exchange_data_can_come_from_other_ising_theories() {
    for index in (1..16).step_by(2) {
        let data = ising(index);
        assert!(data.verify().holds(), "{index}\n{}", data.verify());
        let exchange = Exchange::from_data(&data, 1, 2).unwrap();
        assert_eq!(exchange.chirality(), if index % 4 == 3 { 1 } else { -1 });
        assert_eq!(
            exchange.phases(),
            [data.r(1, 1, 0), data.r(1, 1, 2)],
            "{index}"
        );
    }
}

#[test]
fn unsuitable_tables_are_rejected() {
    let data = toric_duality(Signs::default());
    let exchange = Exchange::from_data(&data, SIGMA_PLUS, PSI).unwrap();
    for (defect, fermion) in [
        (E, PSI),
        (PSI, PSI),
        (VACUUM, PSI),
        (SIGMA_PLUS, E),
        (SIGMA_PLUS, VACUUM),
        (SIGMA_PLUS, SIGMA_PLUS),
        (6, PSI),
        (SIGMA_PLUS, 6),
    ] {
        let error = DefectError::Fusion { defect, fermion };
        assert_eq!(Exchange::from_data(&data, defect, fermion), Err(error));
    }
    let s = SIGMA_PLUS;
    for labels in [
        [s, s, s, s, VACUUM, VACUUM],
        [s, s, s, s, PSI, PSI],
        [s, s, s, s, VACUUM, PSI],
        [PSI, s, s, VACUUM, s, PSI],
        [PSI, PSI, PSI, PSI, VACUUM, VACUUM],
    ] {
        let mut broken = data.clone();
        broken.set_f(labels, data.f(labels) * Phase::I).unwrap();
        let error = Exchange::from_data(&broken, s, PSI).unwrap_err();
        assert!(matches!(error, DefectError::FEntry { .. }), "{error}");
        // The other species and entries that are not used stay valid.
        assert!(Exchange::from_data(&broken, SIGMA_MINUS, PSI).is_ok() == (labels[1] == s));
    }
    let mut broken = data.clone();
    broken
        .set_f([E, s, M, s, SIGMA_MINUS, SIGMA_MINUS], -Number::ONE)
        .unwrap();
    assert_eq!(Exchange::from_data(&broken, s, PSI), Ok(exchange));
    broken.set_r([s, s, PSI], data.r(s, s, VACUUM)).unwrap();
    assert_eq!(
        Exchange::from_data(&broken, s, PSI),
        Err(DefectError::RRatio)
    );

    // This gauge gives the published data for the other sign s_e.
    let gauged = data.vertex_gauge(duality_gauge).unwrap();
    assert_eq!(Exchange::from_data(&gauged, s, PSI), Ok(exchange));
    // This one keeps the theory but leaves the Ising gauge.
    let turned = data
        .vertex_gauge(|a, b, c| {
            if [a, b, c] == [s, s, PSI] {
                Phase::I
            } else {
                Phase::ONE
            }
        })
        .unwrap();
    assert!(turned.verify().holds());
    assert!(matches!(
        Exchange::from_data(&turned, s, PSI),
        Err(DefectError::FEntry { .. })
    ));
    // A symmetry gauge changes the scalar and nothing else.
    let shifted = data
        .symmetry_gauge(|a, g| {
            if a == s && g == 1 {
                Phase::new(3)
            } else {
                Phase::ONE
            }
        })
        .unwrap();
    let shifted = Exchange::from_data(&shifted, s, PSI).unwrap();
    assert_eq!(shifted.scalar(), exchange.scalar() * Phase::new(3));
    assert_eq!(shifted.chirality(), exchange.chirality());
}

#[test]
fn malformed_requests_are_rejected_without_changes() {
    let exchange = Exchange::new(Signs::default(), Species::Plus);
    let other = Exchange::new(Signs::default(), Species::Minus);
    let make = |count, pairs: &[(usize, usize)]| {
        let pairs = pairs.iter().map(|&(i, j)| (i, j, VAC));
        DefectState::from_pairs(exchange, count, pairs)
    };
    let range = |defect, count| DefectError::Range { defect, count };
    assert_eq!(make(3, &[(0, 1)]), Err(DefectError::Count { count: 3 }));
    let count = MAX_DEFECTS + 2;
    assert_eq!(make(count, &[]), Err(DefectError::Count { count }));
    assert_eq!(
        DefectState::vacuum(exchange, usize::MAX),
        Err(DefectError::Count { count: usize::MAX })
    );
    assert_eq!(make(4, &[(0, 4)]), Err(range(4, 4)));
    assert_eq!(
        make(4, &[(0, 1), (2, 1)]),
        Err(DefectError::Repeated { defect: 1 })
    );
    assert_eq!(make(4, &[(2, 2)]), Err(DefectError::Repeated { defect: 2 }));
    assert_eq!(make(4, &[(3, 1)]), Err(DefectError::Unpaired { defect: 0 }));
    // The order within a pair and the order of the pairs do not matter.
    let state = make(4, &[(3, 1), (0, 2)]).unwrap();
    assert_eq!(state, make(4, &[(2, 0), (1, 3)]).unwrap());
    assert_eq!(state.partner(3), Ok((1, VAC)));

    let mut changed = state.clone();
    for at in [3, 4, usize::MAX] {
        let error = Err(DefectError::Crossing { at, count: 4 });
        assert_eq!(changed.cross(Crossing::positive(at)), error);
    }
    assert_eq!(changed.partner(4), Err(range(4, 4)));
    assert_eq!(changed.channel(0, 7), Err(range(7, 4)));
    assert_eq!(changed.channel(7, 0), Err(range(7, 4)));
    assert_eq!(
        changed.project(1, 1, VAC),
        Err(DefectError::Repeated { defect: 1 })
    );
    let error = DefectError::Impossible {
        first: 2,
        second: 0,
    };
    assert_eq!(changed.project(2, 0, FER), Err(error));
    assert_eq!(
        changed.parity(&[0, 0]),
        Err(DefectError::Repeated { defect: 0 })
    );
    assert_eq!(
        changed.parity(&[2, 0]),
        Err(DefectError::Repeated { defect: 0 })
    );
    assert_eq!(changed.parity(&[0, 4]), Err(range(4, 4)));
    assert_eq!(changed.segment(0..3), Err(DefectError::OddSet { size: 3 }));
    assert_eq!(changed.segment(2..6), Err(range(5, 4)));
    #[expect(clippy::reversed_empty_ranges)]
    let reversed = 3..1;
    assert_eq!(
        changed.segment(reversed),
        Err(DefectError::Repeated { defect: 3 })
    );
    assert_eq!(changed.segment(2..2), Ok(Some(VAC)));
    assert_eq!(
        changed.separate(0..2),
        Err(DefectError::Split { defect: 0 })
    );

    let foreign = DefectState::vacuum(other, 2).unwrap();
    let short = DefectState::vacuum(exchange, 1).unwrap();
    let size = DefectError::Size { left: 4, right: 2 };
    assert_eq!(changed.overlap(&foreign), Err(DefectError::Exchange));
    assert_eq!(changed.join(&foreign), Err(DefectError::Exchange));
    assert_eq!(changed.overlap(&short), Err(size.clone()));
    let braid = |exchange, count| Braid::identity(exchange, count).unwrap();
    assert_eq!(changed.apply(&braid(other, 4)), Err(DefectError::Exchange));
    assert_eq!(changed.apply(&braid(exchange, 2)), Err(size.clone()));
    let four = braid(exchange, 4);
    assert_eq!(four.then(&braid(exchange, 2)), Err(size.clone()));
    assert_eq!(four.difference(&braid(exchange, 2), VAC), Err(size));
    assert_eq!(
        Braid::identity(exchange, 5),
        Err(DefectError::Count { count: 5 })
    );
    assert_eq!(changed, state);

    // A coin is tossed only for an undecided channel.
    let sure = changed
        .measure(0, 2, || panic!("the channel is known"))
        .unwrap();
    assert_eq!((sure.channel, sure.probability), (VAC, Dyadic::ONE));
    let tossed = changed.measure(0, 1, || FER).unwrap();
    assert_eq!((tossed.channel, tossed.probability), (FER, Dyadic::HALF));

    // No defects at all is a valid line with one state.
    let mut empty = DefectState::vacuum(exchange, 0).unwrap();
    assert_eq!(empty.total(), VAC);
    assert_eq!(empty.overlap(&empty).unwrap().probability(), Dyadic::ONE);
    assert!(empty.cross(Crossing::positive(0)).is_err());
}

#[test]
fn dyadic_probabilities_are_ordered_by_value() {
    let sorted = [Dyadic::ZERO, Dyadic::new(700), Dyadic::HALF, Dyadic::ONE];
    assert!(sorted.is_sorted());
    assert_eq!(Dyadic::HALF * Dyadic::new(4), Dyadic::new(5));
    assert_eq!(Dyadic::HALF * Dyadic::ZERO, Dyadic::ZERO);
    let text = sorted.map(|p| p.to_string());
    assert_eq!(text, ["0", "2^-700", "2^-1", "1"]);
}

/// Complex conjugation reverses the chirality. It keeps the channels at odd
/// distance and reverses those at even distance.
#[test]
fn opposite_chirality_reverses_channels_at_even_distance() {
    let mut random = Random(6);
    let [plus, minus] =
        [Species::Plus, Species::Minus].map(|species| Exchange::new(Signs::default(), species));
    let mirror = |i: usize, j: usize| Channel::new((i + j) % 2 == 0);
    let mut state = DefectState::vacuum(plus, 6).unwrap();
    let mut image = DefectState::vacuum(minus, 6).unwrap();
    for _ in 0..500 {
        let crossing = random.crossing(12);
        state.cross(crossing).unwrap();
        image.cross(crossing).unwrap();
        let (i, j) = random.distinct(12);
        let found = state.measure(i, j, || random.channel()).unwrap();
        let probability = image.project(i, j, found.channel ^ mirror(i, j));
        assert_eq!(probability, Ok(found.probability));
        let expected = state.pairs().map(|(i, j, c)| (i, j, c ^ mirror(i, j)));
        assert!(image.pairs().eq(expected));
    }
}

/// The smallest calculation in which the chirality is visible.
#[test]
fn one_exchange_of_two_vacuum_pairs_shows_the_chirality() {
    for (signs, species) in theories() {
        let exchange = Exchange::new(signs, species);
        let mut state = DefectState::vacuum(exchange, 2).unwrap();
        state.cross(Crossing::positive(1)).unwrap();
        let negative = Channel::new(exchange.chirality() == 1);
        let pairs: Vec<_> = state.pairs().collect();
        assert_eq!(pairs, [(0, 2, negative), (1, 3, negative ^ FER)]);
    }
}

/// Every row matters for the final channels, and so does the chirality.
fn small_trace() -> Trace {
    let signs = Signs {
        fermion: true,
        ..Signs::default()
    };
    let mut run = Recorder::new(signs, Species::Plus, vec![VAC, FER, VAC]).unwrap();
    run.cross(Crossing::positive(1)).unwrap();
    run.cross(Crossing::negative(3)).unwrap();
    run.project(3, 0, FER).unwrap();
    run.cross(Crossing::positive(2)).unwrap();
    run.measure(1, 4, || unreachable!()).unwrap();
    run.measure(0, 4, || FER).unwrap();
    run.finish()
}

#[test]
fn traces_survive_text_and_replay() {
    let trace = small_trace();
    let text = trace.to_string();
    let read: Trace = text.parse().unwrap();
    assert_eq!(read, trace);
    assert_eq!(read.operations().len(), 6);
    assert_eq!(read.probability(), Dyadic::new(2));
    let state = read.verify().unwrap();
    assert_eq!(state.count(), read.count());
    // Leading zeros and other ASCII space are allowed.
    let loose = text
        .replace('\n', " \t\r\n")
        .replace("final 2", "final 002");
    assert_eq!(loose.parse(), Ok(trace));
}

/// The replay moves measurements back through the braid. The recorder does not.
#[test]
fn random_small_traces_replay_to_the_recorded_state() {
    let mut random = Random(7);
    for (signs, species) in theories() {
        for count in [2, 4, 6, 12] {
            let channels = (0..count / 2).map(|_| random.channel()).collect();
            let mut run = Recorder::new(signs, species, channels).unwrap();
            for _ in 0..40 {
                run.cross(random.crossing(count)).unwrap();
                run.cross(random.crossing(count)).unwrap();
                let (i, j) = random.distinct(count);
                run.measure(i, j, || random.channel()).unwrap();
            }
            let state = run.state().clone();
            assert_eq!(run.finish().verify(), Ok(state));
        }
    }
}

#[test]
fn every_changed_token_is_rejected() {
    let text = small_trace().to_string();
    let tokens: Vec<_> = text.split_ascii_whitespace().collect();
    let check = |tokens: &[&str]| -> Result<(), TraceError> {
        tokens.join(" ").parse::<Trace>()?.verify().map(|_| ())
    };
    assert_eq!(check(&tokens), Ok(()));
    let mut rejected = 0;
    for index in 0..tokens.len() {
        assert!(check(&tokens[..index]).is_err());
        for replacement in ["+", "-", "m", "0", "1", "2", "3", "4", "5", "6", "x"] {
            if tokens[index] == replacement {
                continue;
            }
            let mut changed = tokens.clone();
            changed[index] = replacement;
            let outcome = check(&changed);
            // The signs kappa and s_e change no channel and no probability.
            let harmless = (index == 2 || index == 3) && ["+", "-"].contains(&replacement);
            assert_eq!(outcome.is_ok(), harmless, "token {index} as {replacement}");
            rejected += usize::from(!harmless);
        }
    }
    assert!(rejected > 400);
    assert_eq!(
        format!("{text} 0").parse::<Trace>(),
        Err(TraceError::Token {
            index: tokens.len()
        })
    );
    for text in [
        "defect-v1 +4 + + + + 0",
        "defect-v1 3 + + + + 0",
        "defect-v1 -2",
    ] {
        assert!(text.parse::<Trace>().is_err());
    }
    // A large announced size costs nothing by itself.
    let huge = format!("defect-v1 {MAX_DEFECTS} + + + + {}", usize::MAX);
    assert_eq!(huge.parse::<Trace>(), Err(TraceError::End));
}

/// The first million-defect test. Two routes give one probability.
#[test]
fn a_million_defects_measure_consistently() {
    const COUNT: usize = 1_000_000;
    let mut random = Random(5);
    for (signs, species) in [
        (Signs::all()[7], Species::Minus),
        (Signs::all()[2], Species::Minus),
    ] {
        let exchange = Exchange::new(signs, species);
        let channels: Vec<_> = (0..COUNT / 2).map(|_| random.channel()).collect();
        let mut run = Recorder::new(signs, species, channels).unwrap();
        let start = run.state().clone();
        for _ in 0..COUNT / 2 {
            run.cross(random.crossing(COUNT)).unwrap();
            let (i, j) = random.distinct(COUNT);
            run.measure(i, j, || random.channel()).unwrap();
        }
        let state = run.state().clone();
        assert_eq!(state.total(), start.total());

        // Measure every original pair in turn. The product of the
        // probabilities must equal one overlap computed from cycles alone.
        let mut fused = state.clone();
        let mut probability = Dyadic::ONE;
        for j in 0..COUNT / 2 {
            let found = fused
                .measure(2 * j, 2 * j + 1, || random.channel())
                .unwrap();
            probability = probability * found.probability;
        }
        let overlap = state.overlap(&fused).unwrap();
        assert_eq!(overlap.probability(), probability);
        assert_eq!(
            overlap.cycles() as u64 + probability.halvings().unwrap(),
            COUNT as u64 / 2
        );
        assert!(probability.halvings().unwrap() > 300_000);

        let trace = run.finish();
        let crossings = trace.operations().iter();
        let crossings = crossings.filter(|x| matches!(x, Operation::Cross(_)));
        assert_eq!(crossings.count(), COUNT / 2);
        assert_eq!(trace.verify().as_ref(), Ok(&state));
        assert_eq!(state.exchange(), exchange);
    }
}

/// A full twist has 999,999,000,000 exchanges and acts as a phase.
#[test]
fn a_million_defects_twist_exactly() {
    const COUNT: usize = 1_000_000;
    let exchange = Exchange::new(Signs::all()[6], Species::Minus);
    // One defect passes all others.
    let turn = (0..COUNT - 1).rev().map(Crossing::positive);
    let turn = Braid::from_crossings(exchange, COUNT, turn).unwrap();
    let twist = turn.power(COUNT as i128);
    assert!((0..COUNT).all(|j| twist.origin(j) == (j, true)));
    let identity = Braid::identity(exchange, COUNT).unwrap();
    for total in [VAC, FER] {
        assert_eq!(twist.difference(&identity, total), Ok(None));
    }
    let exchanges = COUNT as i128 * (COUNT as i128 - 1);
    assert_eq!(
        twist.scalar(),
        exchange.scalar().pow((exchanges % 16) as i32)
    );

    let mut state = DefectState::vacuum(exchange, COUNT / 2).unwrap();
    let start = state.clone();
    state.apply(&twist).unwrap();
    assert_eq!(state, start);
    // One turn short of the full twist the defects have not come back.
    state.apply(&turn.inverse()).unwrap();
    assert_ne!(state, start);
    state.apply(&turn).unwrap();
    assert_eq!(state, start);
}
