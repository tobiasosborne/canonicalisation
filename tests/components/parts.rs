//! Compares joins of parts with analyses of the whole marked networks.
//!
//! The networks are built by nested calls of [`Assembly::glue`], which knows
//! nothing about parts. Signs and legs are compared through the transports.

use canonicalisation::group::StabilizerChain;
use canonicalisation::network::components::{Composer, Part, PartSign};

use super::*;

/// A part and the same network, built independently.
struct Pair {
    part: Part,
    network: Assembly,
}

fn sign_of(analysis: &Analysis<'_>) -> PartSign {
    match analysis.sign() {
        ComponentSign::Trivial => PartSign::Trivial,
        ComponentSign::Alternating(_) => PartSign::Alternating,
        ComponentSign::Vanishing(_) => PartSign::Vanishing,
    }
}

/// Moves a leg number through a move between two networks.
fn legs_then(first: &[usize], second: &[usize]) -> Vec<usize> {
    first.iter().map(|&leg| second[leg]).collect()
}

fn inverse(images: &[usize]) -> Vec<usize> {
    let mut result = vec![0; images.len()];
    for (point, &image) in images.iter().enumerate() {
        result[image] = point;
    }
    result
}

fn leg_names(network: &Assembly) -> Vec<usize> {
    network.legs().map(|(name, _)| name).collect()
}

/// Whether a leg permutation is a symmetry, and its sign.
fn lifted_sign(analysis: &Analysis<'_>, legs: &[usize]) -> Option<bool> {
    let names = leg_names(analysis.assembly());
    let pairs = legs.iter().enumerate().filter(|(leg, image)| leg != *image);
    let moved: Vec<_> = pairs.map(|(a, &b)| (names[a], names[b])).collect();
    analysis.lift(&moved).map(|lift| lift.negative())
}

/// Checks orders, signs and the group on the legs of one part.
fn check_group(pair: &Pair, catalogue: &mut Catalogue, tag: &str) {
    let mut network = pair.network.clone();
    let analysis = network.analyse(catalogue, BUDGET).unwrap();
    let part = &pair.part;
    assert_eq!(part.legs(), leg_names(&pair.network).len(), "{tag}");
    assert_eq!(part.order(), analysis.order(), "{tag}: order");
    assert_eq!(
        part.kernel_order(),
        analysis.kernel_order(),
        "{tag}: kernel"
    );
    assert_eq!(part.image_order(), analysis.image_order(), "{tag}: image");
    assert_eq!(
        part.has_bare_sign(),
        analysis.has_bare_sign(),
        "{tag}: bare"
    );
    assert_eq!(part.sign(), sign_of(&analysis), "{tag}: sign");
    let vanishing = part.sign() == PartSign::Vanishing;
    let mut generators = Vec::new();
    for symmetry in part.leg_symmetries() {
        let mut images: Vec<_> = (0..part.legs()).collect();
        for &(leg, image) in &symmetry.legs {
            images[leg] = image;
        }
        assert!(
            !(vanishing && symmetry.negative),
            "{tag}: a vanishing part has no signs"
        );
        let sign = lifted_sign(&analysis, &images);
        assert!(sign.is_some(), "{tag}: {symmetry:?} is not a symmetry");
        assert!(
            vanishing || sign == Some(symmetry.negative),
            "{tag}: {symmetry:?}"
        );
        generators.push(Permutation::new(images).unwrap());
    }
    let group = StabilizerChain::build(part.legs(), &generators).unwrap();
    let order: SymbolicOrder = group.order_factors().iter().copied().collect();
    assert_eq!(order, part.image_order(), "{tag}: generators");
}

/// Checks that two networks differ by the given map of the legs and sign.
fn check_map(x: &Assembly, y: &Assembly, legs: &[usize], negative: bool, tag: &str) {
    let mut catalogue = Catalogue::new();
    let (mut x, mut y) = (x.clone(), y.clone());
    let first = x.analyse(&mut catalogue, BUDGET).unwrap();
    let second = y.analyse(&mut catalogue, BUDGET).unwrap();
    if matches!(first.sign(), ComponentSign::Vanishing(_)) {
        return;
    }
    let [to, from] = [first.transport(), second.transport().inverse()];
    let known = to.then(&from).unwrap();
    // Go forward by the claimed map and back by the known one.
    let round = legs_then(legs, &inverse(known.legs().images()));
    let sign = lifted_sign(&first, &round);
    assert_eq!(sign, Some(negative ^ known.negative()), "{tag}: map");
}

/// Compares every two networks made from the same factors. Parts have to be
/// equivalent exactly if the marked networks are. Returns the number of classes.
fn check_classes(pairs: &[Pair], tag: &str) -> usize {
    let mut catalogue = Catalogue::new();
    let mut classes: Vec<(usize, CanonicalForm)> = Vec::new();
    for (index, pair) in pairs.iter().enumerate() {
        check_group(pair, &mut catalogue, tag);
        let form = pair
            .network
            .clone()
            .analyse(&mut catalogue, BUDGET)
            .unwrap()
            .form();
        let mut known = None;
        for (first, other) in &classes {
            let same = pairs[*first].part.is_equivalent(&pair.part);
            assert_eq!(same, *other == form, "{tag}: networks {first} and {index}");
            if same {
                known = Some(*first);
            }
        }
        let Some(first) = known else {
            classes.push((index, form));
            continue;
        };
        let first = &pairs[first];
        let class = |part: &Part| -> Vec<_> {
            (0..part.legs())
                .map(|leg| part.class_leg(leg).unwrap())
                .collect()
        };
        let legs = legs_then(&class(&first.part), &inverse(&class(&pair.part)));
        let signs = [&first.part, &pair.part].map(Part::class_sign_is_negative);
        check_map(
            &first.network,
            &pair.network,
            &legs,
            signs[0] ^ signs[1],
            tag,
        );
    }
    classes.len()
}

/// Checks that a part written out equals the network built independently.
fn check_expansion(composer: &Composer, pair: &Pair, tag: &str) {
    let (mut expanded, negative) = composer.expand(&pair.part, 1000).unwrap();
    assert_eq!(
        leg_names(&expanded),
        (0..pair.part.legs()).collect::<Vec<_>>()
    );
    check_group(
        &Pair {
            part: pair.part.clone(),
            network: expanded.clone(),
        },
        &mut Catalogue::new(),
        tag,
    );
    // The two networks name their cuts differently.
    let mut network = pair.network.clone();
    expanded.forget_marks();
    network.forget_marks();
    let same: Vec<_> = (0..pair.part.legs()).collect();
    check_map(&expanded, &network, &same, negative, tag);
}

fn leaves(
    random: &mut Random,
    composer: &mut Composer,
    factors: &[&str],
    count: usize,
) -> Vec<Pair> {
    let mut pairs = Vec::new();
    for _ in 0..count {
        let joins = random.below(3);
        let network = random_network(random, factors, joins);
        let network = Assembly::from_network(&network, Boundary::Free).unwrap();
        let part = composer.leaf(network.clone(), BUDGET).unwrap();
        pairs.push(Pair { part, network });
    }
    pairs
}

/// Joins two parts along random legs of dual types.
fn random_join(random: &mut Random, composer: &mut Composer, left: &Pair, right: &Pair) -> Pair {
    let names = [&left.network, &right.network].map(leg_names);
    let legs = [&left.network, &right.network].map(|network| {
        let kind = |port: Port| network.factor_kind(port.factor).unwrap().slots[port.slot].clone();
        network
            .legs()
            .map(|(_, port)| kind(port))
            .collect::<Vec<_>>()
    });
    let mut free: Vec<_> = (0..legs[1].len()).collect();
    let mut pairs = Vec::new();
    for (leg, port_type) in legs[0].iter().enumerate() {
        random.shuffle(&mut free);
        let mate = free
            .iter()
            .position(|&mate| legs[1][mate] == port_type.dual());
        if let Some(mate) = mate.filter(|_| random.below(3) > 0) {
            pairs.push((leg, free.swap_remove(mate)));
        }
    }
    let part = composer
        .join(&left.part, &right.part, &pairs, BUDGET)
        .unwrap();
    let named: Vec<_> = pairs
        .iter()
        .map(|&(a, b)| (names[0][a], names[1][b]))
        .collect();
    let network = Assembly::glue(&left.network, &right.network, &named).unwrap();
    Pair { part, network }
}

fn random_factors(random: &mut Random, count: usize) -> Vec<&'static str> {
    // Kinds with a bare sign are rare, since they hide all other signs.
    let names = [
        "anti",
        "cyclic",
        "fermion",
        "oddpair",
        "riemann",
        "spin",
        "twist",
        "vector",
        "vectorodd",
        "vertex",
        "named",
        "ghost",
        "scalar",
        "bare",
    ];
    let bound = if random.below(5) == 0 {
        names.len()
    } else {
        11
    };
    let first = names[random.below(bound)];
    (0..count)
        .map(|_| {
            if random.below(2) == 0 {
                first
            } else {
                names[random.below(bound)]
            }
        })
        .collect()
}

#[test]
fn joins_of_parts_agree_with_the_marked_network() {
    let mut random = Random(0x5eed_0600);
    let mut composer = Composer::new();
    let (mut equivalent, mut signs) = (0, [0; 3]);
    for round in 0..40 {
        let tag = format!("round {round}");
        let mut sides = Vec::new();
        for _ in 0..3 {
            let count = 1 + random.below(3);
            let factors = random_factors(&mut random, count);
            sides.push(leaves(&mut random, &mut composer, &factors, 4));
        }
        for side in &sides {
            equivalent += side.len() - check_classes(side, &tag);
        }
        // Two leaves, then a third one on either side.
        let [first, second, third] = &sides[..] else {
            unreachable!()
        };
        let mut joined = Vec::new();
        let mut nested = [Vec::new(), Vec::new()];
        for index in 0..12 {
            let (a, b, c) = (index % 4, random.below(4), random.below(4));
            let pair = random_join(&mut random, &mut composer, &first[a], &second[b]);
            nested[0].push(random_join(&mut random, &mut composer, &pair, &third[c]));
            nested[1].push(random_join(&mut random, &mut composer, &third[c], &pair));
            joined.push(pair);
        }
        for list in [&joined, &nested[0], &nested[1]] {
            equivalent += list.len() - check_classes(list, &tag);
            for pair in &list[..4] {
                check_expansion(&composer, pair, &tag);
                signs[pair.part.sign() as usize] += 1;
            }
        }
    }
    // The random cases must contain what they are meant to test.
    assert!(equivalent > 100, "only {equivalent} equivalent networks");
    assert!(signs.iter().all(|&count| count > 40), "{signs:?}");
}

/// A regular graph with some open legs, whose symmetries need a real search.
fn hard_leaf(random: &mut Random, vertices: usize, legs: usize) -> Assembly {
    let kinds = vec![kind(
        "vertex",
        &[x(), x(), x()],
        &[(&[1, 0, 2], false), (&[0, 2, 1], false)],
        EVEN,
    )];
    let mut network = Assembly::new(kinds, Boundary::Free).unwrap();
    for _ in 0..vertices {
        network.add("vertex").unwrap();
    }
    // A ring makes the graph connected. The third slots are joined at random.
    for vertex in 0..vertices {
        let next = Port::new((vertex + 1) % vertices, 1);
        network.join(Port::new(vertex, 0), next).unwrap();
    }
    let mut ends: Vec<_> = (0..vertices).collect();
    random.shuffle(&mut ends);
    for pair in ends[legs..].chunks_exact(2) {
        network
            .join(Port::new(pair[0], 2), Port::new(pair[1], 2))
            .unwrap();
    }
    network
}

#[test]
fn changed_joins_never_search_the_parts_again() {
    let mut random = Random(0x5eed_0601);
    let mut composer = Composer::new();
    let parts: Vec<_> = (0..8)
        .map(|_| {
            composer
                .leaf(hard_leaf(&mut random, 40, 4), BUDGET)
                .unwrap()
        })
        .collect();
    let searched = composer.catalogue().stats().searched;

    // A balanced tree over the parts, each pair joined by two wires.
    let tree = |composer: &mut Composer, parts: &[Part]| {
        let mut level = parts.to_vec();
        while level.len() > 1 {
            level = level
                .chunks_exact(2)
                .map(|pair| {
                    composer
                        .join(&pair[0], &pair[1], &[(0, 1), (3, 2)], BUDGET)
                        .unwrap()
                })
                .collect();
        }
        level.remove(0)
    };
    let before = tree(&mut composer, &parts);
    assert_eq!(composer.stats().searched, 7);
    let again = tree(&mut composer, &parts);
    assert_eq!(composer.stats().searched, 7);
    assert!(before.is_equivalent(&again));

    // One new leaf changes the three joins above it.
    let mut changed = parts.clone();
    changed[5] = composer
        .leaf(hard_leaf(&mut random, 40, 4), BUDGET)
        .unwrap();
    let after = tree(&mut composer, &changed);
    assert_eq!(composer.stats().searched, 10);
    assert_eq!(composer.catalogue().stats().searched, searched + 1);
    assert!(!before.is_equivalent(&after));
    for part in [before, after] {
        let (mut network, _) = composer.expand(&part, 10_000).unwrap();
        let analysis = network.analyse(&mut Catalogue::new(), BUDGET).unwrap();
        assert_eq!(part.order(), analysis.order());
    }
}

#[test]
fn repeated_doubling_needs_one_search_for_each_level() {
    let mut composer = Composer::new();
    let mut leaf = Assembly::new(catalogue_of_kinds(), Boundary::Free).unwrap();
    leaf.add("riemann").unwrap();
    let mut part = composer.leaf(leaf, BUDGET).unwrap();
    // Contract the last pair of the left tensor with the first of the right.
    for level in 1..=60 {
        part = composer
            .join(&part, &part, &[(2, 0), (3, 1)], BUDGET)
            .unwrap();
        assert_eq!(composer.stats().searched, level);
        assert_eq!(part.size(), [1 << level, 1 << level, 4 << level]);
        if level <= 8 {
            let (mut network, _) = composer.expand(&part, 1 << 12).unwrap();
            let analysis = network.analyse(&mut Catalogue::new(), BUDGET).unwrap();
            assert_eq!(part.order(), analysis.order(), "level {level}");
            assert_eq!(part.sign(), sign_of(&analysis));
        }
    }
    // Both signs of each of the 2^60 - 1 cuts, and the two outer pairs.
    let mut order = number(4);
    order.multiply_power(2, (1 << 60) - 1);
    assert_eq!(part.order(), order);
    assert_eq!(part.sign(), PartSign::Alternating);
    let error = composer.expand(&part, 1 << 20);
    assert!(matches!(error, Err(ComponentError::TooLarge)));
}

#[test]
fn invalid_joins_are_rejected() {
    let mut composer = Composer::new();
    let network = |name: &str, boundary| {
        let mut network = Assembly::new(catalogue_of_kinds(), boundary).unwrap();
        network.add(name).unwrap();
        network
    };
    let pinned = composer.leaf(network("spin", Boundary::Pinned), BUDGET);
    assert!(matches!(pinned, Err(ComponentError::PinnedPart)));
    let spin = composer
        .leaf(network("spin", Boundary::Free), BUDGET)
        .unwrap();
    for pairs in [
        &[(0, 0)][..],
        &[(0, 3)],
        &[(0, 1), (0, 1)],
        &[(0, 1), (2, 1)],
    ] {
        let error = composer.join(&spin, &spin, pairs, BUDGET);
        assert!(matches!(error, Err(ComponentError::Open(_))), "{pairs:?}");
    }
    let mut other = Composer::new();
    let foreign = other.leaf(network("spin", Boundary::Free), BUDGET).unwrap();
    assert!(!foreign.is_equivalent(&spin));
    let error = composer.join(&spin, &foreign, &[], BUDGET);
    assert!(matches!(error, Err(ComponentError::ForeignPart)));
    let error = composer.expand(&foreign, 10);
    assert!(matches!(error, Err(ComponentError::ForeignPart)));
    // One name with two meanings.
    let new = |slots: &[PortType]| kind("new", slots, &[], EVEN);
    let conflict = vec![new(&[]), kind("spin", &[x()], &[], EVEN)];
    let conflict = Assembly::new(conflict, Boundary::Free).unwrap();
    let error = composer.leaf(conflict, BUDGET);
    assert!(matches!(error, Err(ComponentError::Open(_))));
    // The rejected network has not declared anything.
    let accepted = Assembly::new(vec![new(&[x()])], Boundary::Free).unwrap();
    assert!(composer.leaf(accepted, BUDGET).is_ok());
}
