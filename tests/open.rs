//! Checks open networks and gluings against direct enumeration.
//!
//! The oracles list group elements by closing the declared moves under
//! products, and list matchings one leg at a time. They share the encoding of
//! moves with the implementation but no search or stabiliser chain.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use canonicalisation::Sign;
use canonicalisation::coset;
use canonicalisation::group::Permutation;
use canonicalisation::network::boundary::{BoundaryGroup, BoundarySign};
use canonicalisation::network::glue::{
    Legs, SignedCount, classify_gluings, compile_gluing, count_gluings, counts_by_size, glue,
    replay,
};
use canonicalisation::network::open::{
    Boundary, OpenAnalysis, OpenError, OpenKind, OpenNetwork, Piece, PortType, Side,
};
use canonicalisation::network::{Exchange, Move, Port, Shape, SlotGenerator, Wire};
use canonicalisation::order::Order;
use canonicalisation::paired;

const BUDGET: usize = 100_000;
const EVEN: Exchange = Exchange::Exchangeable { negative: false };
const ODD: Exchange = Exchange::Exchangeable { negative: true };

fn x() -> PortType {
    PortType::self_dual("x")
}

fn kind(
    name: &str,
    slots: &[PortType],
    generators: &[(&[usize], bool)],
    exchange: Exchange,
) -> OpenKind {
    OpenKind {
        name: name.into(),
        slots: slots.to_vec(),
        slot_generators: generators
            .iter()
            .map(|&(pushforward, negative)| SlotGenerator {
                pushforward: pushforward.to_vec(),
                negative,
            })
            .collect(),
        exchange,
    }
}

fn vertex(name: &str, exchange: Exchange) -> OpenKind {
    kind(
        name,
        &[x(), x(), x()],
        &[(&[1, 0, 2], false), (&[0, 2, 1], false)],
        exchange,
    )
}

fn leg(factor: usize, slot: usize, label: usize) -> Wire {
    Wire::External {
        port: Port::new(factor, slot),
        label,
    }
}

fn wire(left: (usize, usize), right: (usize, usize)) -> Wire {
    Wire::Internal(Port::new(left.0, left.1), Port::new(right.0, right.1))
}

fn count(value: usize) -> Order {
    [value].into_iter().product()
}

/// All products of the generators.
fn elements(shape: Shape, generators: &[Move]) -> Vec<Move> {
    let mut found = vec![Move::identity(shape)];
    let mut seen: HashSet<_> = found.iter().cloned().collect();
    let mut next = 0;
    while next < found.len() {
        for generator in generators {
            let product = found[next].then(generator).unwrap();
            if seen.insert(product.clone()) {
                found.push(product);
            }
        }
        next += 1;
        assert!(
            found.len() <= 60_000,
            "the oracle is meant for small groups"
        );
    }
    found
}

fn group_elements(group: &BoundaryGroup) -> Vec<Move> {
    elements(group.shape(), &group.generators().collect::<Vec<_>>())
}

fn free(network: &OpenNetwork) -> OpenAnalysis {
    network.analyse(Boundary::Free, BUDGET).unwrap()
}

fn vanishes(group: &BoundaryGroup) -> bool {
    matches!(group.sign(), BoundarySign::Vanishing(_))
}

/// A linear congruential generator with a fixed seed.
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % bound as u64) as usize
    }
}

fn catalogue() -> Vec<OpenKind> {
    let (lower, upper) = (PortType::lower("s"), PortType::upper("s"));
    vec![
        kind("anti", &[x(), x()], &[(&[1, 0], true)], EVEN),
        kind("cyclic", &[x(), x(), x()], &[(&[1, 2, 0], false)], EVEN),
        kind("ghost", &[], &[], ODD),
        kind("line", &[lower, upper], &[], ODD),
        kind("scalar", &[], &[], EVEN),
        kind("vector", &[x()], &[], EVEN),
    ]
}

/// Joins random dual ports. The remaining ports become legs, sorted by type.
fn random_network(random: &mut Random, factors: &[&str], joins: usize) -> OpenNetwork {
    let kinds = catalogue();
    let mut free_ports = Vec::new();
    for (factor, name) in factors.iter().enumerate() {
        let kind = kinds.iter().find(|kind| kind.name == *name).unwrap();
        for (slot, port_type) in kind.slots.iter().enumerate() {
            free_ports.push((port_type.clone(), Port::new(factor, slot)));
        }
    }
    let mut wires = Vec::new();
    for _ in 0..joins {
        let mut candidates = Vec::new();
        for i in 0..free_ports.len() {
            for j in 0..i {
                if free_ports[i].0 == free_ports[j].0.dual() {
                    candidates.push((i, j));
                }
            }
        }
        if candidates.is_empty() {
            break;
        }
        let (i, j) = candidates[random.below(candidates.len())];
        let (_, left) = free_ports.remove(i);
        let (_, right) = free_ports.remove(j);
        wires.push(Wire::Internal(left, right));
    }
    for i in (1..free_ports.len()).rev() {
        free_ports.swap(i, random.below(i + 1));
    }
    free_ports.sort_by(|a, b| a.0.cmp(&b.0));
    for (label, &(_, port)) in free_ports.iter().enumerate() {
        wires.push(Wire::External { port, label });
    }
    OpenNetwork::new(kinds, factors, free_ports.len(), &wires).unwrap()
}

const SAMPLES: &[(&[&str], usize)] = &[
    (&[], 0),
    (&["scalar", "scalar", "scalar"], 0),
    (&["ghost", "ghost", "anti"], 0),
    (&["anti", "anti"], 0),
    (&["anti", "anti"], 1),
    (&["anti", "anti"], 2),
    (&["anti", "vector", "vector"], 1),
    (&["anti", "vector", "vector"], 2),
    (&["cyclic", "cyclic"], 0),
    (&["cyclic", "cyclic"], 1),
    (&["cyclic", "cyclic"], 2),
    (&["cyclic", "cyclic"], 3),
    (&["cyclic", "anti", "vector"], 2),
    (&["line", "line"], 0),
    (&["line", "line"], 1),
    (&["line", "line", "line"], 1),
    (&["line", "line", "scalar", "scalar"], 2),
    (&["line", "line", "vector", "vector"], 1),
];

#[test]
fn three_nullary_factors_keep_six_exchanges() {
    for (exchange, zero) in [(EVEN, false), (ODD, true)] {
        let unit = kind("unit", &[], &[], exchange);
        let network = OpenNetwork::new(vec![unit], &["unit"; 3], 0, &[]).unwrap();
        let analysis = free(&network);
        assert_eq!(analysis.symmetry().order().to_string(), "6");
        assert_eq!(analysis.symmetry().kernel_order(), count(6));
        assert_eq!(vanishes(analysis.symmetry()), zero);
        let rotation = Permutation::new(vec![1, 2, 0]).unwrap();
        assert!(
            group_elements(analysis.symmetry())
                .iter()
                .any(|g| *g.occurrences() == rotation && !g.negative())
        );

        // The orbit solver sees only the empty word. Its result is unchanged,
        // while the group order now includes the occurrence permutations.
        let plain = network.network().compile();
        let faithful = network.network().compile_faithful();
        let orders = [&plain, &faithful].map(|action| {
            canonicalisation::analysis::analyse(
                &action.word,
                action.label_count,
                &action.generators,
                2,
            )
            .unwrap()
        });
        assert_eq!(
            orders[0].canonicalisation().sign(),
            orders[1].canonicalisation().sign()
        );
        assert_eq!(
            orders[0].stabiliser_order_decimal(),
            if zero { "2" } else { "1" }
        );
        assert_eq!(orders[1].stabiliser_order_decimal(), "6");
    }
}

#[test]
fn faithful_and_plain_compilation_agree_on_ports() {
    let mut random = Random(1);
    for &(factors, joins) in SAMPLES {
        let open = random_network(&mut random, factors, joins);
        let network = open.network();
        let plain = network.compile();
        let faithful = network.compile_faithful();
        assert_eq!(plain.word, faithful.word);
        assert_eq!(plain.generators.len(), faithful.generators.len());
        for (a, b) in plain.generators.iter().zip(&faithful.generators) {
            assert_eq!(a.negative, b.negative);
            assert_eq!(a.positions, b.positions);
            assert_eq!(a.labels, b.labels[..plain.label_count]);
        }
    }
}

#[test]
fn an_antisymmetric_open_piece_survives_until_it_is_closed() {
    let a = kind("a", &[x(), x()], &[(&[1, 0], true)], EVEN);
    let b = kind("b", &[x(), x()], &[(&[1, 0], true)], EVEN);
    let s = kind("s", &[x(), x()], &[(&[1, 0], false)], EVEN);
    let piece = |kind: &OpenKind| {
        let name = kind.name.as_str();
        free(
            &OpenNetwork::new(
                vec![kind.clone()],
                &[name],
                2,
                &[leg(0, 0, 0), leg(0, 1, 1)],
            )
            .unwrap(),
        )
        .piece()
    };
    let (a, b, s) = (piece(&a), piece(&b), piece(&s));
    assert!(matches!(a.symmetry().sign(), BoundarySign::Alternating(_)));
    assert_eq!(a.symmetry().kernel_order(), Order::one());

    let pairs = [(0, 0), (1, 1)];
    let contracted = |right: &Piece| glue(&a, right, &pairs, BUDGET).unwrap();
    assert!(vanishes(contracted(&s).piece().symmetry()));
    let survivor = contracted(&b);
    assert_eq!(survivor.piece().symmetry().sign(), BoundarySign::Trivial);
    assert_eq!(survivor.piece().symmetry().order(), count(2));
}

#[test]
fn an_odd_kernel_is_kept_with_its_witness() {
    // The scalar A_ij v^i v^j multiplies a vector with one open leg.
    let kinds = vec![
        kind("anti", &[x(), x()], &[(&[1, 0], true)], EVEN),
        kind("spectator", &[x()], &[], EVEN),
        kind("v", &[x()], &[], EVEN),
    ];
    let network = OpenNetwork::new(
        kinds,
        &["anti", "v", "v", "spectator"],
        1,
        &[wire((0, 0), (1, 0)), wire((0, 1), (2, 0)), leg(3, 0, 0)],
    )
    .unwrap();
    let analysis = free(&network);
    let BoundarySign::Vanishing(odd) = analysis.symmetry().sign() else {
        panic!("expected an odd symmetry fixing the leg");
    };
    assert!(odd.negative() && odd.fixes_boundary());
    assert_eq!(network.apply(&odd).unwrap().word(), network.word());
    assert_eq!(analysis.symmetry().order(), count(2));
}

#[test]
fn a_marked_cut_has_fewer_symmetries_than_the_graph() {
    let half = OpenNetwork::new(
        vec![vertex("phi3", EVEN)],
        &["phi3"],
        3,
        &[leg(0, 0, 0), leg(0, 1, 1), leg(0, 2, 2)],
    )
    .unwrap();
    let half = free(&half).piece();
    let classes = classify_gluings(&half, &half, Legs::All, BUDGET).unwrap();
    assert_eq!(classes.classes().len(), 1);
    assert_eq!(*classes.total(), count(6));
    let marked = classes.classes()[0].piece().symmetry().order();
    let unmarked = classes.forget_cuts(BUDGET).unwrap();
    assert_eq!(marked, count(6));
    assert_eq!(unmarked[0].analysis().symmetry().order(), count(12));
    // Either vertex can be the left side.
    assert_eq!(*unmarked[0].cuts(), count(2));
}

#[test]
fn a_side_exchange_can_cancel_a_marked_survivor() {
    let fermion = kind("f", &[x(), x()], &[(&[1, 0], true)], ODD);
    let network =
        OpenNetwork::new(vec![fermion], &["f"], 2, &[leg(0, 0, 0), leg(0, 1, 1)]).unwrap();
    let piece = free(&network).piece();
    let classes = classify_gluings(&piece, &piece, Legs::All, BUDGET).unwrap();
    assert_eq!(classes.classes().len(), 1);
    let marked = classes.classes()[0].piece();
    assert_eq!(marked.symmetry().sign(), BoundarySign::Trivial);
    assert!(vanishes(marked.forget_cut(BUDGET).unwrap().symmetry()));
}

#[test]
fn the_open_sunset_separates_lines_from_legs() {
    let phi4 = kind(
        "phi4",
        &[x(), x(), x(), x()],
        &[
            (&[1, 0, 2, 3], false),
            (&[0, 2, 1, 3], false),
            (&[0, 1, 3, 2], false),
        ],
        EVEN,
    );
    let sunset = OpenNetwork::new(
        vec![phi4],
        &["phi4", "phi4"],
        2,
        &[
            leg(0, 0, 1),
            leg(1, 2, 0),
            wire((0, 1), (1, 3)),
            wire((0, 2), (1, 0)),
            wire((0, 3), (1, 1)),
        ],
    )
    .unwrap();
    let open = free(&sunset);
    assert_eq!(open.symmetry().kernel_order(), count(6));
    assert_eq!(open.symmetry().image_order(), count(2));
    let pinned = sunset.analyse(Boundary::Pinned, BUDGET).unwrap();
    assert_eq!(pinned.symmetry().order(), count(6));
    assert_eq!(pinned.canonical().word(), [4, 5, 6, 8, 0, 1, 2, 9]);
}

#[test]
fn a_sign_shared_by_both_pieces_is_counted_once() {
    // Each piece has a slot move that only changes the sign. The pair of both
    // moves acts trivially on the glued network, so |K_L| |K_R| = 4 counts
    // every symmetry twice.
    let zero = kind("zero", &[x()], &[(&[0], true)], EVEN);
    let network = OpenNetwork::new(vec![zero], &["zero"], 1, &[leg(0, 0, 0)]).unwrap();
    let analysis = free(&network);
    assert!(vanishes(analysis.symmetry()));
    assert_eq!(analysis.symmetry().kernel_order(), count(2));
    let piece = analysis.piece();
    let glued = glue(&piece, &piece, &[(0, 0)], BUDGET).unwrap();
    assert_eq!(glued.piece().symmetry().order(), count(2));
    assert!(vanishes(glued.piece().symmetry()));
}

/// Compares an analysis with the full list of group elements.
#[test]
fn analyses_match_enumerated_groups() {
    let mut random = Random(2);
    for round in 0..4 {
        for &(factors, joins) in SAMPLES {
            let network = random_network(&mut random, factors, joins);
            for boundary in [Boundary::Pinned, Boundary::Free] {
                let all = elements(network.shape(), &network.moves(boundary));
                let words: BTreeSet<_> = all
                    .iter()
                    .map(|g| network.apply(g).unwrap().word().to_vec())
                    .collect();
                let analysis = network.analyse(boundary, BUDGET).unwrap();
                let symmetry = analysis.symmetry();
                assert_eq!(
                    analysis.canonical().word(),
                    words.first().unwrap(),
                    "{round} {factors:?}"
                );
                assert_eq!(analysis.group_order(), count(all.len()));
                assert_eq!(analysis.orbit_len(), count(words.len()));

                let fixers: Vec<_> = all
                    .iter()
                    .filter(|g| network.apply(g).unwrap().word() == network.word())
                    .collect();
                assert_eq!(symmetry.order(), count(fixers.len()));
                assert!(
                    all.iter()
                        .all(|g| symmetry.contains(g) == fixers.contains(&g))
                );
                let kernel: Vec<_> = fixers.iter().filter(|g| g.fixes_boundary()).collect();
                assert_eq!(symmetry.kernel_order(), count(kernel.len()));
                assert_eq!(
                    group_elements(
                        &BoundaryGroup::generate(
                            network.shape(),
                            &symmetry.kernel_generators().collect::<Vec<_>>()
                        )
                        .unwrap()
                    )
                    .len(),
                    kernel.len()
                );
                let images: HashSet<_> = fixers.iter().map(|g| g.legs().clone()).collect();
                assert_eq!(symmetry.image_order(), count(images.len()));
                for g in &all {
                    let lift = symmetry.lift(g.legs());
                    assert_eq!(lift.is_some(), images.contains(g.legs()));
                    if let Some(lift) = lift {
                        assert!(symmetry.contains(&lift) && lift.legs() == g.legs());
                    }
                }
                match symmetry.sign() {
                    BoundarySign::Vanishing(odd) => {
                        assert!(kernel.iter().any(|&&g| *g == odd) && odd.negative());
                    }
                    BoundarySign::Alternating(odd) => {
                        assert!(kernel.iter().all(|g| !g.negative()));
                        assert!(fixers.contains(&&odd) && odd.negative());
                    }
                    BoundarySign::Trivial => assert!(fixers.iter().all(|g| !g.negative())),
                }

                // Every move to a relabelled copy, and no other, is a transport.
                let other = network.apply(&all[random.below(all.len())]).unwrap();
                let other_analysis = other.analyse(boundary, BUDGET).unwrap();
                let transports = analysis.transports_to(&other_analysis).unwrap();
                let expected: Vec<_> = all
                    .iter()
                    .filter(|g| network.apply(g).unwrap().word() == other.word())
                    .collect();
                assert_eq!(transports.order(), count(expected.len()));
                assert!(
                    all.iter()
                        .all(|g| transports.contains(g) == expected.contains(&g))
                );
                for g in &all {
                    let chosen = transports.with_legs(g.legs());
                    let matching: Vec<_> =
                        expected.iter().filter(|e| e.legs() == g.legs()).collect();
                    assert_eq!(chosen.is_some(), !matching.is_empty());
                    let Some(chosen) = chosen else { continue };
                    assert!(matching.iter().any(|e| ***e == chosen));
                    assert_eq!(
                        matching.iter().all(|e| e.negative() == chosen.negative()),
                        !vanishes(symmetry)
                    );
                }
            }
        }
    }
}

/// Lists every matching of the requested size that respects the types.
fn matchings(left: &OpenNetwork, right: &OpenNetwork, size: usize) -> Vec<Vec<(usize, usize)>> {
    let mut partial = vec![Vec::new()];
    for (a, leg_type) in left.leg_types().iter().enumerate() {
        let mut next = partial.clone();
        for pairs in &partial {
            for (b, other) in right.leg_types().iter().enumerate() {
                if leg_type.dual() == *other && pairs.iter().all(|&(_, used)| used != b) {
                    let mut pairs = pairs.clone();
                    pairs.push((a, b));
                    next.push(pairs);
                }
            }
        }
        partial = next;
    }
    partial.retain(|pairs| pairs.len() == size);
    partial
}

/// Relabels the two ends of every pair.
fn transported(pairs: &[(usize, usize)], a: &Move, b: &Move) -> Vec<(usize, usize)> {
    let mut image: Vec<_> = pairs
        .iter()
        .map(|&(i, j)| (a.legs().images()[i], b.legs().images()[j]))
        .collect();
    image.sort_unstable();
    image
}

/// Cuts a network along a choice of side for every occurrence. Legs are
/// sorted by type and joined only across the cut or left open.
fn cut(network: &OpenNetwork, sides: &[bool], side: bool) -> OpenNetwork {
    let inner = network.network();
    let ports = network.shape().ports;
    let kinds = catalogue();
    let mut names = Vec::new();
    let mut rename = BTreeMap::new();
    let mut port_types = Vec::new();
    // The compiled layout lists kinds by name and factors in input order.
    let mut port = 0;
    let mut arities = Vec::new();
    for (factor, &chosen) in sides.iter().enumerate() {
        let name = factor_name(network, factor);
        let kind = kinds.iter().find(|kind| kind.name == name).unwrap();
        arities.push(kind.slots.len());
        if chosen == side {
            rename.insert(factor, names.len());
            names.push(name);
        }
    }
    while port < ports {
        let Port { factor, slot } = inner.port_at(port).unwrap();
        let name = factor_name(network, factor);
        let kind = kinds.iter().find(|kind| kind.name == name).unwrap();
        port_types.push(kind.slots[slot].clone());
        port += 1;
    }
    let on_side = |index: usize| sides[inner.port_at(index).unwrap().factor] == side;
    let local = |index: usize| {
        let port = inner.port_at(index).unwrap();
        Port::new(rename[&port.factor], port.slot)
    };
    let mut wires = Vec::new();
    let mut open = Vec::new();
    for (index, &mate) in network.word().iter().enumerate() {
        if !on_side(index) {
            continue;
        }
        if mate < ports && on_side(mate) {
            if index < mate {
                wires.push(Wire::Internal(local(index), local(mate)));
            }
        } else {
            open.push((port_types[index].clone(), local(index)));
        }
    }
    open.sort_by(|a, b| a.0.cmp(&b.0));
    for (label, &(_, port)) in open.iter().enumerate() {
        wires.push(Wire::External { port, label });
    }
    let names: Vec<_> = names.iter().map(String::as_str).collect();
    OpenNetwork::new(kinds, &names, open.len(), &wires).unwrap()
}

fn factor_name(network: &OpenNetwork, factor: usize) -> String {
    network.factor_kind(factor).unwrap().name.clone()
}

/// Number of ways to divide the occurrences into copies of the two pieces.
fn count_cuts(network: &OpenNetwork, left: &OpenAnalysis, right: &OpenAnalysis) -> usize {
    let factors = network.shape().occurrences;
    (0..1usize << factors)
        .filter(|mask| {
            let sides: Vec<_> = (0..factors).map(|i| mask >> i & 1 == 1).collect();
            let halves = [false, true].map(|side| cut(network, &sides, side));
            halves.iter().zip([left, right]).all(|(half, whole)| {
                half.shape() == whole.network().shape() && free(half).transports_to(whole).is_some()
            })
        })
        .count()
}

#[test]
fn gluing_classes_match_enumeration() {
    const PAIRS: &[(usize, usize)] = &[
        (0, 0),
        (1, 2),
        (3, 3),
        (4, 3),
        (4, 4),
        (4, 6),
        (6, 6),
        (6, 12),
        (9, 4),
        (10, 10),
        (10, 3),
        (13, 13),
        (14, 14),
        (13, 14),
        (15, 14),
        (17, 17),
        (17, 6),
        (2, 12),
    ];
    let mut random = Random(3);
    let mut merged = 0;
    let mut complete = 0;
    let mut cancelled_only_unmarked = 0;
    for &(i, j) in PAIRS {
        let left = free(&random_network(&mut random, SAMPLES[i].0, SAMPLES[i].1));
        let right = free(&random_network(&mut random, SAMPLES[j].0, SAMPLES[j].1));
        let (piece, other) = (left.piece(), right.piece());
        let left_group = group_elements(left.symmetry());
        let right_group = group_elements(right.symmetry());
        let most = left
            .network()
            .shape()
            .legs
            .min(right.network().shape().legs);
        let (l, r) = (left.network().leg_types(), right.network().leg_types());
        let totals = counts_by_size(l, r);
        assert!(totals.len() <= most + 1);
        assert!(!totals.last().unwrap().is_zero());
        for size in 0..=most {
            let all = matchings(left.network(), right.network(), size);
            assert_eq!(
                totals.get(size).cloned().unwrap_or_default(),
                count(all.len())
            );
            assert_eq!(count_gluings(l, r, Legs::Exactly(size)), count(all.len()));
            let result = classify_gluings(&piece, &other, Legs::Exactly(size), BUDGET);
            if all.is_empty() {
                assert!(matches!(result, Err(OpenError::NoGluing)));
                continue;
            }
            let result = result.unwrap();
            assert_eq!(*result.total(), count(all.len()));
            let whole_boundary = [left.network(), right.network()]
                .iter()
                .all(|network| network.shape().legs == size);
            if whole_boundary {
                assert_eq!(count_gluings(l, r, Legs::All), count(all.len()));
                let again = classify_gluings(&piece, &other, Legs::All, BUDGET).unwrap();
                let words = [&result, &again].map(|found| {
                    let words = found.classes().iter().map(|c| c.canonical_pairs().to_vec());
                    words.collect::<Vec<_>>()
                });
                assert_eq!(words[0], words[1]);
                complete += 1;
            }

            // Partition the matchings by the listed elements alone.
            let orbit = |pairs: &[(usize, usize)]| -> BTreeSet<_> {
                left_group
                    .iter()
                    .flat_map(|a| right_group.iter().map(|b| transported(pairs, a, b)))
                    .collect()
            };
            let mut remaining: BTreeSet<_> = all.iter().cloned().collect();
            for class in result.classes() {
                assert_eq!(class.pairs(), class.canonical_pairs());
                let members = orbit(class.pairs());
                assert_eq!(*class.orbit_len(), count(members.len()));
                for member in &members {
                    assert!(remaining.remove(member), "two classes share a matching");
                }
                let member = members.iter().nth(random.below(members.len())).unwrap();
                let again = glue(&piece, &other, member, BUDGET).unwrap();
                assert_eq!(again.canonical_pairs(), class.canonical_pairs());
                let (a, b) = again.transport();
                assert!(left.symmetry().contains(a) && right.symmetry().contains(b));
                assert_eq!(transported(member, a, b), class.canonical_pairs());

                // Pairs of symmetries that fix the matching, with their signs.
                let mut fixers = 0;
                let (mut odd, mut odd_inside) = (false, false);
                for a in &left_group {
                    for b in &right_group {
                        if transported(class.pairs(), a, b) != class.pairs() {
                            continue;
                        }
                        fixers += 1;
                        if a.negative() ^ b.negative() {
                            odd = true;
                            odd_inside |= class.open_legs().iter().all(|&(side, leg)| {
                                let moved = if side == Side::Left { a } else { b };
                                moved.legs().images()[leg] == leg
                            });
                        }
                    }
                }
                let marked = class.piece().symmetry();
                assert_eq!(marked.order(), count(fixers));
                assert_eq!(marked.sign() != BoundarySign::Trivial, odd);
                assert_eq!(vanishes(marked), odd_inside);
                // Search again with every hidden point, without lifting.
                let action = compile_gluing(&piece, &other, class.pairs()).unwrap();
                let direct = coset::canonicalise(
                    &action.word,
                    action.label_count,
                    &action.generators,
                    BUDGET,
                )
                .unwrap();
                assert_eq!(
                    direct.stabiliser_chain().order_decimal(),
                    marked.order().to_string()
                );
                assert_eq!(direct.sign() == Sign::Zero, odd);
                let glued = class.piece().network();
                let whole = class.piece().forget_cut(BUDGET).unwrap();
                for generator in marked.generators() {
                    assert_eq!(glued.apply(&generator).unwrap().word(), glued.word());
                    assert!(whole.symmetry().contains(&generator));
                }
                cancelled_only_unmarked +=
                    usize::from(vanishes(whole.symmetry()) && !vanishes(marked));
            }
            assert!(remaining.is_empty(), "some matchings have no class");

            let outputs = result.forget_cuts(BUDGET).unwrap();
            let mut labelled = Order::zero();
            for output in &outputs {
                merged += output.members().len() - 1;
                labelled += output.labelled();
                assert_eq!(
                    *output.cuts(),
                    count(count_cuts(output.analysis().network(), &left, &right))
                );
            }
            assert_eq!(labelled, *result.total());

            // Add the sign of every labelled gluing without using classes.
            let mut sums: BTreeMap<Vec<usize>, i64> = BTreeMap::new();
            for pairs in &all {
                let whole = glue(&piece, &other, pairs, BUDGET)
                    .unwrap()
                    .piece()
                    .forget_cut(BUDGET)
                    .unwrap();
                let term = match (vanishes(whole.symmetry()), whole.transport().negative()) {
                    (true, _) => 0,
                    (false, negative) => 1 - 2 * i64::from(negative),
                };
                *sums.entry(whole.canonical().word().to_vec()).or_default() += term;
            }
            if outputs[0].signed_sum().is_some() {
                assert_eq!(sums.len(), outputs.len());
                for output in &outputs {
                    let SignedCount { positive, negative } = output.signed_sum().unwrap();
                    let value = |order: &Order| order.to_string().parse::<i64>().unwrap();
                    assert_eq!(
                        value(positive) - value(negative),
                        sums[output.analysis().canonical().word()]
                    );
                }
            }
        }
    }
    assert!(complete > 5);
    assert!(merged > 0, "some inequivalent cuts must give one network");
    assert!(cancelled_only_unmarked > 0);
}

#[test]
fn canonical_pieces_give_a_complete_marked_invariant() {
    let mut random = Random(4);
    for (factors, joins) in [(SAMPLES[4], SAMPLES[6]), (SAMPLES[14], SAMPLES[13])] {
        let left = random_network(&mut random, factors.0, factors.1);
        let right = random_network(&mut random, joins.0, joins.1);
        let left_moves = elements(left.shape(), &left.moves(Boundary::Free));
        let right_moves = elements(right.shape(), &right.moves(Boundary::Free));
        let base = matchings(&left, &right, 2);
        let mut keys: Vec<BTreeSet<_>> = Vec::new();
        for pairs in &base {
            let mut found = BTreeSet::new();
            for _ in 0..12 {
                // Relabel both pieces and carry the matching along.
                let a = &left_moves[random.below(left_moves.len())];
                let b = &right_moves[random.below(right_moves.len())];
                let new_left = free(&left.apply(a).unwrap());
                let new_right = free(&right.apply(b).unwrap());
                let glued = new_left
                    .glue(&new_right, &transported(pairs, a, b), BUDGET)
                    .unwrap();
                found.insert((
                    new_left.canonical().word().to_vec(),
                    new_right.canonical().word().to_vec(),
                    glued.canonical_pairs().to_vec(),
                ));
            }
            assert_eq!(found.len(), 1);
            keys.push(found);
        }
        // Matchings share a key exactly when the original pieces relate them.
        let (left, right) = (free(&left).piece(), free(&right).piece());
        let direct: Vec<_> = base
            .iter()
            .map(|pairs| {
                glue(&left, &right, pairs, BUDGET)
                    .unwrap()
                    .canonical_pairs()
                    .to_vec()
            })
            .collect();
        for i in 0..base.len() {
            for j in 0..i {
                assert_eq!(keys[i] == keys[j], direct[i] == direct[j]);
            }
        }
    }
}

#[test]
fn marked_gluing_is_associative() {
    let mut random = Random(5);
    for &(i, j, k) in &[(4, 9, 6), (14, 17, 13), (4, 4, 4), (6, 11, 4)] {
        let pieces = [i, j, k].map(|sample: usize| {
            let (factors, joins) = SAMPLES[sample];
            free(&random_network(&mut random, factors, joins)).piece()
        });
        let [left, middle, right] = &pieces;
        // Choose the two sets of pairs so that no middle leg is used twice.
        for first in matchings(
            left.network(),
            middle.network(),
            1.min(middle.network().shape().legs),
        ) {
            for second in matchings(middle.network(), right.network(), 1) {
                if first
                    .iter()
                    .any(|&(_, m)| second.iter().any(|&(n, _)| m == n))
                {
                    continue;
                }
                let relabel = |legs: &[(Side, usize)], side, leg| {
                    legs.iter().position(|&entry| entry == (side, leg)).unwrap()
                };
                let front = glue(left, middle, &first, BUDGET).unwrap();
                let moved: Vec<_> = second
                    .iter()
                    .map(|&(m, r)| (relabel(front.open_legs(), Side::Right, m), r))
                    .collect();
                let one = glue(front.piece(), right, &moved, BUDGET).unwrap();
                let back = glue(middle, right, &second, BUDGET).unwrap();
                let moved: Vec<_> = first
                    .iter()
                    .map(|&(l, m)| (l, relabel(back.open_legs(), Side::Left, m)))
                    .collect();
                let two = glue(left, back.piece(), &moved, BUDGET).unwrap();

                let groups = [&one, &two].map(|g| g.piece().symmetry());
                assert_eq!(groups[0].order(), groups[1].order());
                // The two results number their legs differently. Compare the
                // action on factors and ports, which determines the legs.
                let actions = groups.map(|group| {
                    group_elements(group)
                        .iter()
                        .map(|g| (g.occurrences().clone(), g.ports().clone(), g.negative()))
                        .collect::<HashSet<_>>()
                });
                assert_eq!(actions[0], actions[1]);
            }
        }
    }
}

fn pairs_piece(name: &str, negative: bool, copies: usize) -> Piece {
    let pair = kind(name, &[x(), x()], &[(&[1, 0], negative)], EVEN);
    let wires: Vec<_> = (0..2 * copies).map(|i| leg(i / 2, i % 2, i)).collect();
    let network = OpenNetwork::new(vec![pair], &vec![name; copies], 2 * copies, &wires).unwrap();
    free(&network).piece()
}

#[test]
fn pair_gluings_reproduce_the_cycle_classification() {
    for copies in 0..=5 {
        let left = pairs_piece("l", true, copies);
        let right = pairs_piece("r", false, copies);
        let classes = classify_gluings(&left, &right, Legs::All, BUDGET).unwrap();
        let mut found: Vec<_> = classes
            .classes()
            .iter()
            .map(|class| {
                let mut wiring = vec![0; 2 * copies];
                for &(a, b) in class.pairs() {
                    wiring[a] = b;
                }
                let signature = paired::canonicalise(&wiring).unwrap().signature().clone();
                assert_eq!(signature.survives(), !vanishes(class.piece().symmetry()));
                (signature.parts().to_vec(), class.orbit_len().to_string())
            })
            .collect();
        found.sort();
        let mut expected: Vec<_> = paired::signatures(copies)
            .unwrap()
            .map(|signature| {
                (
                    signature.parts().to_vec(),
                    signature.exact_orbit_size().to_string(),
                )
            })
            .collect();
        expected.sort();
        assert_eq!(found, expected);
    }
}

#[test]
fn invalid_types_and_gluings_are_rejected() {
    let (lower, upper) = (PortType::lower("s"), PortType::upper("s"));
    let line = kind("line", &[lower, upper], &[], EVEN);
    let swapped = kind("line", &line.slots.clone(), &[(&[1, 0], false)], EVEN);
    let legs = [leg(0, 0, 0), leg(0, 1, 1)];
    assert!(matches!(
        OpenNetwork::new(vec![swapped], &["line"], 2, &legs),
        Err(OpenError::SlotTypeMismatch { slot: 0, .. })
    ));
    assert!(matches!(
        OpenNetwork::new(
            vec![line.clone()],
            &["line", "line"],
            2,
            &[wire((0, 0), (1, 0)), leg(0, 1, 0), leg(1, 1, 1)]
        ),
        Err(OpenError::WireTypeMismatch { .. })
    ));

    let network = OpenNetwork::new(vec![line.clone()], &["line"], 2, &legs).unwrap();
    let piece = free(&network).piece();
    let attempt = |pairs: &[(usize, usize)]| glue(&piece, &piece, pairs, BUDGET).unwrap_err();
    assert!(matches!(
        attempt(&[(0, 0)]),
        OpenError::LegTypeMismatch { left: 0, right: 0 }
    ));
    assert!(matches!(
        attempt(&[(2, 0)]),
        OpenError::InvalidLeg {
            side: Side::Left,
            leg: 2,
            ..
        }
    ));
    assert!(matches!(
        attempt(&[(0, 1), (0, 1)]),
        OpenError::ReusedLeg {
            side: Side::Left,
            leg: 0
        }
    ));
    assert!(matches!(
        glue(&piece, &piece, &[(0, 1)], 0),
        Err(OpenError::Search(_))
    ));

    let mut other = line;
    other.exchange = ODD;
    let network = OpenNetwork::new(vec![other], &["line"], 2, &legs).unwrap();
    assert!(matches!(
        glue(&piece, &free(&network).piece(), &[], BUDGET),
        Err(OpenError::KindConflict { .. })
    ));
}

#[test]
fn gluing_certificate_is_all_or_nothing_and_reports_write_failures() {
    let a = pairs_piece("a", true, 1);
    let b = pairs_piece("b", false, 1);
    assert!(matches!(
        replay::certify(&a, &b, Legs::All, 0),
        Err(OpenError::Search(_))
    ));
    assert!(matches!(
        replay::certify(&a, &b, Legs::Exactly(3), BUDGET),
        Err(OpenError::NoGluing)
    ));
    let cert = replay::certify(&a, &b, Legs::All, BUDGET).unwrap();
    assert_eq!(cert.classes().total(), &count(2));
    assert_eq!(cert.classes().classes().len(), 1);
    let mut buffer = Vec::new();
    cert.write(&mut buffer).unwrap();
    assert!(buffer.starts_with(b"classes-v1 1\nmatching "));
    let mut short = [0; 8];
    assert!(cert.write(&mut &mut short[..]).is_err());
    assert!(replay::write_interface(&mut &mut short[..], &a, &b, 2).is_err());
}

#[test]
fn matching_polynomials_cover_all_types_and_capacities() {
    // At most two of each of three types on each side. Enumerate concrete
    // pairings by marking the available right slots in a bit mask.
    fn list(l: &[PortType], r: &[PortType], used: u32, table: &mut [usize]) {
        let Some((x, rest)) = l.split_first() else {
            table[used.count_ones() as usize] += 1;
            return;
        };
        list(rest, r, used, table);
        for (j, y) in r.iter().enumerate() {
            if used & (1 << j) == 0 && x.dual() == *y {
                list(rest, r, used | (1 << j), table);
            }
        }
    }

    let mut inputs = Vec::new();
    for mut n in 0..27 {
        let mut legs = Vec::new();
        for ty in [
            PortType::lower("V"),
            PortType::upper("V"),
            PortType::self_dual("V"),
        ] {
            legs.extend(std::iter::repeat_n(ty, n % 3));
            n /= 3;
        }
        inputs.push(legs);
    }
    for l in &inputs {
        for r in &inputs {
            let mut table = vec![0; l.len().min(r.len()) + 1];
            list(l, r, 0, &mut table);
            let all = if l.len() == r.len() {
                table[l.len()]
            } else {
                0
            };
            assert_eq!(count_gluings(l, r, Legs::All), count(all));
            for (k, &value) in table.iter().enumerate() {
                assert_eq!(count_gluings(l, r, Legs::Exactly(k)), count(value));
            }
            while table.last() == Some(&0) {
                table.pop();
            }
            assert_eq!(
                counts_by_size(l, r),
                table.into_iter().map(count).collect::<Vec<_>>()
            );
        }
    }
}

#[test]
fn many_types_and_large_types_are_exact() {
    let l: Vec<_> = (0..512).map(|i| PortType::upper(i.to_string())).collect();
    let r: Vec<_> = l.iter().rev().map(PortType::dual).collect();
    let middle = count_gluings(&l, &r, Legs::Exactly(256));
    // (1+z)^512. Enumerating just the nonzero summands would be infeasible.
    assert_eq!(
        middle.to_string(),
        "472553303154964924989004370051186389478210715642481882577328859153566070336566100844650299634054239969857431328433974960326174706663509667348266572071494"
    );
    assert_eq!(counts_by_size(&l, &r)[256], middle);
    assert_eq!(count_gluings(&l, &r, Legs::All), Order::one());
    assert!(count_gluings(&l, &r, Legs::Exactly(usize::MAX)).is_zero());
    assert!(count_gluings(&l, &l, Legs::All).is_zero());
    assert_eq!(counts_by_size(&l, &l), [Order::one()]);

    let v = vec![PortType::self_dual("V"); 100];
    let partial = count_gluings(&v, &v[..80], Legs::Exactly(50));
    assert_eq!(
        partial.to_string(),
        "27222095757633343817184100564657778963029815101032202909896255902694856473804533750451829768598193176576000000000000"
    );
}
