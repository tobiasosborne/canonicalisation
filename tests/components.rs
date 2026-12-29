//! Checks component analyses against direct enumeration of all moves, and
//! against the dense coset search where enumeration is too long.
//!
//! The first oracle closes the declared moves of the whole network under
//! products and applies every element to the mate word. It knows nothing about
//! components, refinement or stabiliser chains.

use std::collections::{BTreeMap, HashMap, HashSet};

use canonicalisation::group::Permutation;
use canonicalisation::network::boundary::BoundarySign;
use canonicalisation::network::components::{
    Analysis, Assembly, CanonicalForm, Catalogue, ComponentError, ComponentSign, Cut, SparseMove,
    SymbolicOrder,
};
use canonicalisation::network::glue::{Legs, classify_gluings, glue};
use canonicalisation::network::open::{Boundary, OpenKind, OpenNetwork, PortType};
use canonicalisation::network::{Exchange, Move, Port, Shape, SlotGenerator, Wire};

#[path = "components/parts.rs"]
mod parts;

const BUDGET: usize = 100_000;
const EVEN: Exchange = Exchange::Exchangeable { negative: false };
const ODD: Exchange = Exchange::Exchangeable { negative: true };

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

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for last in (1..items.len()).rev() {
            items.swap(last, self.below(last + 1));
        }
    }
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

fn x() -> PortType {
    PortType::self_dual("x")
}

fn catalogue_of_kinds() -> Vec<OpenKind> {
    let (lower, upper) = (PortType::lower("s"), PortType::upper("s"));
    vec![
        kind("anti", &[x(), x()], &[(&[1, 0], true)], EVEN),
        kind("bare", &[x()], &[(&[0], true)], EVEN),
        kind("cyclic", &[x(), x(), x()], &[(&[1, 2, 0], false)], EVEN),
        kind("fermion", &[lower.clone(), upper.clone()], &[], ODD),
        kind("ghost", &[], &[], ODD),
        kind(
            "named",
            &[x(), x()],
            &[(&[1, 0], false)],
            Exchange::Distinct,
        ),
        kind("nothing", &[], &[(&[], true)], EVEN),
        kind("oddpair", &[x(), x()], &[(&[1, 0], false)], ODD),
        kind(
            "riemann",
            &[x(), x(), x(), x()],
            &[
                (&[1, 0, 2, 3], true),
                (&[0, 1, 3, 2], true),
                (&[2, 3, 0, 1], false),
            ],
            EVEN,
        ),
        kind("scalar", &[], &[], EVEN),
        kind("spin", &[lower, upper, x()], &[], EVEN),
        kind(
            "twist",
            &[x(), x(), x(), x()],
            &[(&[1, 2, 3, 0], true)],
            EVEN,
        ),
        kind("vector", &[x()], &[], EVEN),
        kind("vectorodd", &[x()], &[], ODD),
        kind(
            "vertex",
            &[x(), x(), x()],
            &[(&[1, 0, 2], false), (&[0, 2, 1], false)],
            EVEN,
        ),
    ]
}

/// Joins random dual ports. The remaining ports become legs, sorted by type.
fn random_network(random: &mut Random, factors: &[&str], joins: usize) -> OpenNetwork {
    let kinds = catalogue_of_kinds();
    let mut free_ports = Vec::new();
    for (factor, name) in factors.iter().enumerate() {
        let kind = kinds.iter().find(|kind| kind.name == *name).unwrap();
        for (slot, port_type) in kind.slots.iter().enumerate() {
            free_ports.push((port_type.clone(), Port::new(factor, slot)));
        }
    }
    random.shuffle(&mut free_ports);
    let mut wires = Vec::new();
    let mut open = Vec::new();
    while let Some((port_type, port)) = free_ports.pop() {
        let mate = free_ports
            .iter()
            .position(|(other, _)| *other == port_type.dual());
        match mate {
            Some(mate) if wires.len() < joins => {
                wires.push(Wire::Internal(port, free_ports.remove(mate).1));
            }
            _ => open.push((port_type, port)),
        }
    }
    open.sort_by(|a, b| a.0.cmp(&b.0));
    for (label, &(_, port)) in open.iter().enumerate() {
        wires.push(Wire::External { port, label });
    }
    OpenNetwork::new(kinds, factors, open.len(), &wires).unwrap()
}

/// All products of the generators, or `None` if there are more than `limit`.
fn elements(shape: Shape, generators: &[Move], limit: usize) -> Option<Vec<Move>> {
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
        if found.len() > limit {
            return None;
        }
    }
    Some(found)
}

fn number(value: usize) -> SymbolicOrder {
    [value].into_iter().collect()
}

fn dense(element: &SparseMove, shape: Shape) -> Move {
    element.to_move(shape).unwrap()
}

/// Compares everything an analysis says with an explicit list of symmetries.
fn check_symmetries(analysis: &Analysis<'_>, shape: Shape, symmetries: &[Move], tag: &str) {
    let kernel: Vec<_> = symmetries.iter().filter(|g| g.fixes_boundary()).collect();
    let image: HashSet<_> = symmetries.iter().map(|g| g.legs().clone()).collect();
    assert_eq!(analysis.order(), number(symmetries.len()), "order {tag}");
    assert_eq!(
        analysis.kernel_order(),
        number(kernel.len()),
        "kernel {tag}"
    );
    assert_eq!(analysis.image_order(), number(image.len()), "image {tag}");

    let listed: HashSet<_> = symmetries.iter().cloned().collect();
    let generators: Vec<_> = analysis.generators().collect();
    assert!(
        generators
            .iter()
            .all(|g| analysis.assembly().is_symmetry(g))
    );
    let generators: Vec<_> = generators.iter().map(|g| dense(g, shape)).collect();
    let generated = elements(shape, &generators, symmetries.len()).expect("too many products");
    assert_eq!(generated.len(), symmetries.len(), "generators {tag}");
    assert!(generated.iter().all(|g| listed.contains(g)), "{tag}");
    let generators: Vec<_> = analysis
        .kernel_generators()
        .map(|g| dense(&g, shape))
        .collect();
    let generated = elements(shape, &generators, kernel.len()).expect("too many products");
    assert_eq!(generated.len(), kernel.len(), "kernel generators {tag}");
    assert!(generated.iter().all(Move::fixes_boundary));

    match analysis.sign() {
        ComponentSign::Trivial => assert!(symmetries.iter().all(|g| !g.negative()), "{tag}"),
        ComponentSign::Alternating(odd) => {
            assert!(kernel.iter().all(|g| !g.negative()), "{tag}");
            let odd = dense(&odd, shape);
            assert!(odd.negative() && !odd.fixes_boundary() && listed.contains(&odd));
        }
        ComponentSign::Vanishing(odd) => {
            let odd = dense(&odd, shape);
            assert!(odd.negative() && odd.fixes_boundary() && listed.contains(&odd));
        }
    }

    // Every element of the image lifts, and nothing else does.
    for images in permutations(shape.legs.min(5)) {
        let legs = images.iter().copied().chain(images.len()..shape.legs);
        let legs = Permutation::new(legs.collect()).unwrap();
        let moved: Vec<_> = images
            .iter()
            .copied()
            .enumerate()
            .filter(|(leg, image)| leg != image)
            .collect();
        match analysis.lift(&moved) {
            Some(lifted) => {
                let lifted = dense(&lifted, shape);
                assert_eq!(*lifted.legs(), legs, "{tag}");
                assert!(listed.contains(&lifted), "lift {tag}");
            }
            None => assert!(!image.contains(&legs), "missing lift {tag}"),
        }
    }
}

fn permutations(len: usize) -> Vec<Vec<usize>> {
    let mut result = vec![Vec::new()];
    for next in 0..len {
        result = result
            .iter()
            .flat_map(|old| {
                (0..=old.len()).map(move |place| {
                    let mut new = old.clone();
                    new.insert(place, next);
                    new
                })
            })
            .collect();
    }
    result
}

const SAMPLES: &[(&[&str], usize)] = &[
    (&[], 0),
    (&["scalar", "scalar", "scalar"], 0),
    (&["ghost", "ghost", "vector"], 0),
    (&["nothing", "scalar"], 0),
    (&["nothing", "nothing", "anti"], 1),
    (&["bare", "bare"], 0),
    (&["bare", "bare", "vector"], 1),
    (&["anti", "anti"], 0),
    (&["anti", "anti"], 1),
    (&["anti", "anti"], 2),
    (&["anti", "anti", "anti"], 3),
    (&["anti", "vector", "vector"], 1),
    (&["anti", "vector", "vector"], 2),
    (&["cyclic", "cyclic"], 0),
    (&["cyclic", "cyclic"], 1),
    (&["cyclic", "cyclic"], 2),
    (&["cyclic", "cyclic"], 3),
    (&["cyclic", "anti", "vector"], 2),
    (&["fermion", "fermion", "fermion"], 0),
    (&["fermion", "fermion", "fermion"], 1),
    (&["fermion", "fermion", "fermion"], 2),
    (&["fermion", "fermion", "fermion"], 3),
    (&["fermion", "fermion", "spin", "scalar"], 2),
    (&["named", "named", "vector", "vector"], 2),
    (&["named", "named", "vector", "vector"], 3),
    (&["oddpair", "oddpair"], 0),
    (&["oddpair", "oddpair", "oddpair"], 1),
    (&["oddpair", "oddpair", "oddpair"], 3),
    (&["riemann"], 0),
    (&["riemann"], 1),
    (&["riemann"], 2),
    (&["riemann", "vector", "vector"], 2),
    (&["riemann", "riemann"], 4),
    (&["spin", "spin", "vector"], 2),
    (&["spin", "spin", "spin"], 4),
    (&["twist"], 2),
    (&["twist", "twist"], 3),
    (&["twist", "twist"], 4),
    (&["twist", "anti", "anti"], 4),
    (&["vectorodd", "vectorodd", "vectorodd"], 0),
    (&["vectorodd", "vectorodd", "vectorodd", "vectorodd"], 1),
    (&["vectorodd", "vectorodd", "vectorodd", "vectorodd"], 2),
    (&["vertex"], 0),
    (&["vertex", "vertex"], 2),
    (&["vertex", "vertex"], 3),
    (&["vertex", "vector", "vector", "scalar"], 2),
];

#[test]
fn analyses_agree_with_enumeration_of_all_moves() {
    let mut random = Random(0x5eed_0501);
    let mut catalogue = Catalogue::new();
    let mut compared = 0;
    for &(factors, joins) in SAMPLES {
        for boundary in [Boundary::Free, Boundary::Pinned] {
            let network = random_network(&mut random, factors, joins);
            let tag = format!("{factors:?} {boundary:?} {:?}", network.word());
            let shape = network.shape();
            let Some(group) = elements(shape, &network.moves(boundary), 3_000) else {
                continue;
            };
            compared += 1;
            let same = |g: &&Move| network.apply(g).unwrap().word() == network.word();
            let symmetries: Vec<_> = group.iter().filter(same).cloned().collect();

            let mut assembly = Assembly::from_network(&network, boundary).unwrap();
            let analysis = assembly.analyse(&mut catalogue, BUDGET).unwrap();
            assert_eq!(analysis.group_order(), number(group.len()), "group {tag}");
            check_symmetries(&analysis, shape, &symmetries, &tag);

            // All images have one canonical network, reached by their transport.
            let form = analysis.form();
            let canonical = network.apply(&analysis.transport()).unwrap();
            let listed: HashMap<_, bool> = group
                .iter()
                .map(|g| (without_sign(g), g.negative()))
                .collect();
            let vanishing = symmetries.iter().any(Move::negative);
            let mut words = HashSet::new();
            for element in &group {
                let image = network.apply(element).unwrap();
                if !words.insert(image.word().to_vec()) || words.len() % 7 != 1 {
                    continue;
                }
                let mut assembly = Assembly::from_network(&image, boundary).unwrap();
                let analysis = assembly.analyse(&mut catalogue, BUDGET).unwrap();
                assert_eq!(analysis.form(), form, "{tag}");
                let transport = analysis.transport();
                let result = image.apply(&transport).unwrap();
                assert_eq!(result.word(), canonical.word(), "{tag}");
                let sign = listed.get(&without_sign(&transport));
                let sign = *sign.expect("a transport is a permitted move");
                assert!(vanishing || sign == transport.negative(), "sign {tag}");
            }
            assert_eq!(
                analysis_len(&network, boundary, &mut catalogue),
                number(words.len())
            );
        }
    }
    assert!(compared >= 60, "only {compared} networks were small enough");
}

fn analysis_len(
    network: &OpenNetwork,
    boundary: Boundary,
    catalogue: &mut Catalogue,
) -> SymbolicOrder {
    let mut assembly = Assembly::from_network(network, boundary).unwrap();
    assembly.analyse(catalogue, BUDGET).unwrap().orbit_len()
}

fn without_sign(element: &Move) -> [Permutation; 3] {
    [element.occurrences(), element.ports(), element.legs()].map(Clone::clone)
}

fn form(network: &OpenNetwork, boundary: Boundary, catalogue: &mut Catalogue) -> CanonicalForm {
    let mut assembly = Assembly::from_network(network, boundary).unwrap();
    assembly.analyse(catalogue, BUDGET).unwrap().form()
}

#[test]
fn larger_networks_agree_with_the_coset_search() {
    let mut random = Random(0x5eed_0502);
    let mut catalogue = Catalogue::new();
    let names: Vec<_> = catalogue_of_kinds()
        .iter()
        .map(|k| k.name.clone())
        .collect();
    for round in 0..120 {
        let count = 3 + random.below(6);
        let variety = 1 + random.below(3);
        let choice: Vec<_> = (0..variety).map(|_| random.below(names.len())).collect();
        let factors: Vec<_> = (0..count)
            .map(|_| names[choice[random.below(variety)]].as_str())
            .collect();
        let joins = random.below(2 * count + 1);
        let boundary = [Boundary::Free, Boundary::Pinned][round % 2];
        let network = random_network(&mut random, &factors, joins);
        let tag = format!("{factors:?} {boundary:?} {:?}", network.word());
        let reference = network.analyse(boundary, BUDGET).unwrap();
        let mut assembly = Assembly::from_network(&network, boundary).unwrap();
        let analysis = assembly.analyse(&mut catalogue, BUDGET).unwrap();
        let symmetry = reference.symmetry();
        assert_eq!(analysis.order().expand(), symmetry.order(), "{tag}");
        assert_eq!(analysis.kernel_order().expand(), symmetry.kernel_order());
        assert_eq!(analysis.image_order().expand(), symmetry.image_order());
        assert_eq!(analysis.group_order().expand(), reference.group_order());
        assert_eq!(
            analysis.orbit_len().expand(),
            reference.orbit_len(),
            "{tag}"
        );
        let kind = match analysis.sign() {
            ComponentSign::Trivial => 0,
            ComponentSign::Alternating(_) => 1,
            ComponentSign::Vanishing(_) => 2,
        };
        let expected = match symmetry.sign() {
            BoundarySign::Trivial => 0,
            BoundarySign::Alternating(_) => 1,
            BoundarySign::Vanishing(_) => 2,
        };
        assert_eq!(kind, expected, "{tag}");
        for generator in analysis.generators() {
            assert!(
                symmetry.contains(&dense(&generator, network.shape())),
                "{tag}"
            );
            assert!(analysis.assembly().is_symmetry(&generator));
        }
        for generator in symmetry.generators().filter(|g| !g.fixes_boundary()) {
            let legs = generator.legs().images().iter().copied().enumerate();
            let moved: Vec<_> = legs.filter(|(leg, image)| leg != image).collect();
            let lifted = dense(
                &analysis.lift(&moved).expect("the image lifts"),
                network.shape(),
            );
            assert!(symmetry.contains(&lifted) && lifted.legs() == generator.legs());
        }
        // The two canonical forms separate the same networks.
        let known = analysis.form();
        let moves = network.moves(boundary);
        let mut element = Move::identity(network.shape());
        for _ in 0..3 * moves.len() {
            element = element.then(&moves[random.below(moves.len())]).unwrap();
        }
        let image = network.apply(&element).unwrap();
        assert_eq!(form(&image, boundary, &mut catalogue), known, "{tag}");
        let other = random_network(&mut random, &factors, joins);
        if other.leg_types() == network.leg_types() {
            let same = other.analyse(boundary, BUDGET).unwrap().canonical().word()
                == reference.canonical().word();
            assert_eq!(
                form(&other, boundary, &mut catalogue) == known,
                same,
                "{tag}"
            );
        }
    }
}

/// Everything an analysis reports that does not depend on numbering.
fn report(analysis: &Analysis<'_>) -> (CanonicalForm, [SymbolicOrder; 4], u8) {
    let orders = [
        analysis.order(),
        analysis.kernel_order(),
        analysis.image_order(),
        analysis.group_order(),
    ];
    let sign = match analysis.sign() {
        ComponentSign::Trivial => 0,
        ComponentSign::Alternating(_) => 1,
        ComponentSign::Vanishing(_) => 2,
    };
    (analysis.form(), orders, sign)
}

#[test]
fn edits_agree_with_a_fresh_analysis() {
    let mut random = Random(0x5eed_0503);
    let kinds = catalogue_of_kinds();
    let mut shared = Catalogue::new();
    let mut forgetful = Catalogue::with_limit(0);
    for boundary in [Boundary::Free, Boundary::Pinned] {
        let mut assembly = Assembly::new(kinds.clone(), boundary).unwrap();
        for step in 0..260 {
            let legs: Vec<_> = assembly.legs().map(|(_, port)| port).collect();
            match random.below(8) {
                0 | 1 => {
                    let kind = &kinds[random.below(kinds.len())];
                    assembly.add(&kind.name).unwrap();
                }
                2..=5 if legs.len() > 1 => {
                    let (a, b) = (random.below(legs.len()), random.below(legs.len()));
                    let (a, b) = (legs[a], legs[b]);
                    let before = assembly.legs().count();
                    let result = match random.below(3) {
                        0 => assembly.join_marked(a, b, Cut(random.below(2) as u32)),
                        _ => assembly.join(a, b),
                    };
                    let joined = if result.is_ok() { 2 } else { 0 };
                    assert_eq!(assembly.legs().count(), before - joined);
                }
                6 if assembly.port_count() > 0 => {
                    let port = random.below(assembly.port_count());
                    let port = (0..assembly.factor_count())
                        .flat_map(|factor| {
                            let slots = assembly.factor_kind(factor).unwrap().slots.len();
                            (0..slots).map(move |slot| Port::new(factor, slot))
                        })
                        .nth(port)
                        .unwrap();
                    if let Some(mate) = assembly.mate(port).unwrap() {
                        let [a, b] = assembly.cut(port).unwrap();
                        assert_eq!(assembly.leg_port(a), Some(port));
                        assert_eq!(assembly.leg_port(b), Some(mate));
                    }
                }
                _ if assembly.factor_count() > 0 => {
                    let factor = random.below(assembly.factor_count());
                    assembly.mark(factor, random.below(3) as u64).unwrap();
                }
                _ => (),
            }
            if step % 3 != 0 {
                continue;
            }
            let mut fresh = assembly.clone();
            let known = report(&assembly.analyse(&mut shared, BUDGET).unwrap());
            // Another catalogue forces every component to be found again.
            assert_eq!(
                report(&fresh.analyse(&mut forgetful, BUDGET).unwrap()),
                known
            );
            assert_eq!(
                report(&fresh.analyse(&mut Catalogue::new(), BUDGET).unwrap()),
                known
            );
            let analysis = assembly
                .analyse(&mut shared, 0)
                .expect("nothing has changed");
            assert_eq!(report(&analysis), known);
            assert!(
                analysis
                    .generators()
                    .all(|g| analysis.assembly().is_symmetry(&g))
            );
            if !assembly.is_marked() {
                let (network, _) = assembly.to_network().unwrap();
                let reference = network.analyse(boundary, 1_000).ok();
                if let Some(reference) = reference {
                    assert_eq!(known.1[0].expand(), reference.symmetry().order());
                    assert_eq!(known.1[1].expand(), reference.symmetry().kernel_order());
                }
            }
        }
        assert!(assembly.factor_count() > 40);
        assembly.forget_marks();
        assert!(!assembly.is_marked());
        let mut fresh = assembly.clone();
        let known = report(&assembly.analyse(&mut shared, BUDGET).unwrap());
        assert_eq!(
            report(&fresh.analyse(&mut Catalogue::new(), BUDGET).unwrap()),
            known
        );
        let (network, _) = assembly.to_network().unwrap();
        let mut plain = Assembly::from_network(&network, boundary).unwrap();
        let plain = report(&plain.analyse(&mut shared, BUDGET).unwrap());
        if boundary == Boundary::Free {
            assert_eq!(plain, known);
        } else {
            // The legs of the copy have other names in the same order.
            assert_eq!(plain.1, known.1);
        }
    }
    assert_eq!(forgetful.stats().reused, 0);
    assert!(shared.stats().reused > 0);
}

/// Every complete or partial typed matching of `size` pairs.
fn matchings(left: &[PortType], right: &[PortType], size: usize) -> Vec<Vec<(usize, usize)>> {
    fn extend(
        left: &[PortType],
        right: &[PortType],
        from: usize,
        size: usize,
        pairs: &mut Vec<(usize, usize)>,
        found: &mut Vec<Vec<(usize, usize)>>,
    ) {
        if pairs.len() == size {
            found.push(pairs.clone());
            return;
        }
        for a in from..left.len() {
            for b in 0..right.len() {
                if left[a].dual() == right[b] && pairs.iter().all(|pair| pair.1 != b) {
                    pairs.push((a, b));
                    extend(left, right, a + 1, size, pairs, found);
                    pairs.pop();
                }
            }
        }
    }
    let mut found = Vec::new();
    extend(left, right, 0, size, &mut Vec::new(), &mut found);
    found
}

#[test]
fn marked_gluings_have_the_marked_group_and_classes() {
    let mut random = Random(0x5eed_0504);
    let mut catalogue = Catalogue::new();
    type Piece<'a> = &'a [&'a str];
    let cases: &[(Piece, usize, Piece, usize, usize)] = &[
        (&["vertex"], 0, &["vertex"], 0, 3),
        (&["vertex", "scalar"], 0, &["vertex", "scalar"], 0, 2),
        (&["anti", "anti"], 0, &["anti", "vector"], 0, 3),
        (&["anti", "anti"], 1, &["anti", "anti"], 1, 2),
        (&["bare", "anti"], 0, &["bare", "ghost"], 0, 1),
        (&["ghost", "vector"], 0, &["ghost", "vector"], 0, 1),
        (&["ghost", "ghost", "vector"], 0, &["vector"], 0, 1),
        (&["fermion", "fermion"], 0, &["fermion", "fermion"], 0, 2),
        (&["fermion", "fermion"], 1, &["fermion", "spin"], 0, 1),
        (&["named", "vector"], 0, &["named", "named"], 1, 2),
        (&["riemann"], 1, &["riemann"], 1, 2),
        (&["cyclic", "vector"], 1, &["cyclic", "vector"], 1, 2),
        (&["twist"], 0, &["vectorodd", "vectorodd"], 0, 2),
        (
            &["vectorodd", "vectorodd"],
            0,
            &["vectorodd", "vectorodd"],
            0,
            1,
        ),
        (&["vertex", "vertex"], 1, &["vertex"], 0, 3),
    ];
    let mut merged = 0;
    for &(left, left_joins, right, right_joins, size) in cases {
        let networks = [
            random_network(&mut random, left, left_joins),
            random_network(&mut random, right, right_joins),
        ];
        let pieces = networks
            .clone()
            .map(|network| network.analyse(Boundary::Free, BUDGET).unwrap().piece());
        let classes =
            classify_gluings(&pieces[0], &pieces[1], Legs::Exactly(size), BUDGET).unwrap();
        let sides = networks
            .clone()
            .map(|network| Assembly::from_network(&network, Boundary::Free).unwrap());
        let mut marked: HashMap<_, Vec<_>> = HashMap::new();
        for pairs in matchings(networks[0].leg_types(), networks[1].leg_types(), size) {
            let mut glued = Assembly::glue(&sides[0], &sides[1], &pairs).unwrap();
            assert!(glued.is_marked());
            let analysis = glued.analyse(&mut catalogue, BUDGET).unwrap();
            let form = analysis.form().to_string() + &format!("{:?}", names(&analysis));
            let reference = glue(&pieces[0], &pieces[1], &pairs, BUDGET).unwrap();
            let symmetry = reference.piece().symmetry();
            assert_eq!(analysis.order().expand(), symmetry.order());
            assert_eq!(analysis.kernel_order().expand(), symmetry.kernel_order());
            assert_eq!(analysis.image_order().expand(), symmetry.image_order());
            assert_eq!(
                matches!(analysis.sign(), ComponentSign::Vanishing(_)),
                matches!(symmetry.sign(), BoundarySign::Vanishing(_)),
            );
            assert_eq!(
                matches!(analysis.sign(), ComponentSign::Trivial),
                symmetry.sign() == BoundarySign::Trivial
            );
            let entry = marked.entry(form).or_default();
            entry.push(reference.canonical_pairs().to_vec());

            // Without marks the network is an ordinary one, with more symmetry.
            let small = analysis.order();
            let marked_form = analysis.form();
            glued.forget_marks();
            let analysis = glued.analyse(&mut catalogue, BUDGET).unwrap();
            let whole = reference.piece().forget_cut(BUDGET).unwrap();
            assert_eq!(analysis.order().expand(), whole.symmetry().order());
            assert!(analysis.order().divide(&small).is_some());
            assert_ne!(analysis.form(), marked_form, "marks must stay visible");
            merged += usize::from(analysis.order() != small);
        }
        // Equal marked forms mean equal canonical matchings, and conversely.
        assert_eq!(marked.len(), classes.classes().len());
        for pairs in marked.values() {
            assert!(pairs.iter().all(|other| *other == pairs[0]));
            let class = classes
                .classes()
                .iter()
                .find(|class| class.canonical_pairs() == pairs[0]);
            assert_eq!(class.unwrap().orbit_len(), &number(pairs.len()).expand());
        }
    }
    assert!(
        merged > 0,
        "some cut has to be forgotten to gain a symmetry"
    );
}

fn names(analysis: &Analysis<'_>) -> Vec<Vec<u64>> {
    analysis
        .classes()
        .iter()
        .map(|class| class.names().to_vec())
        .collect()
}

/// A closed network of vertices with fully symmetric slots.
fn graph(vertices: usize, edges: &[(usize, usize)], random: &mut Random) -> OpenNetwork {
    let mut labels: Vec<_> = (0..vertices).collect();
    random.shuffle(&mut labels);
    let mut degrees = vec![0; vertices];
    for &(a, b) in edges {
        degrees[labels[a]] += 1;
        degrees[labels[b]] += 1;
    }
    let kinds: BTreeMap<usize, OpenKind> = degrees
        .iter()
        .map(|&degree| {
            let swaps: Vec<_> = (1..degree)
                .map(|slot| {
                    let mut images: Vec<_> = (0..degree).collect();
                    images.swap(slot - 1, slot);
                    (images, false)
                })
                .collect();
            let swaps: Vec<_> = swaps
                .iter()
                .map(|(images, sign)| (&images[..], *sign))
                .collect();
            let name = format!("v{degree}");
            (degree, kind(&name, &vec![x(); degree], &swaps, EVEN))
        })
        .collect();
    let mut slots: Vec<Vec<_>> = degrees
        .iter()
        .map(|&degree| (0..degree).collect())
        .collect();
    for list in &mut slots {
        random.shuffle(list);
    }
    let mut port = |vertex: usize| {
        let vertex = labels[vertex];
        Port::new(vertex, slots[vertex].pop().unwrap())
    };
    let wires: Vec<_> = edges
        .iter()
        .map(|&(a, b)| Wire::Internal(port(a), port(b)))
        .collect();
    let names: Vec<_> = degrees
        .iter()
        .map(|&degree| kinds[&degree].name.as_str())
        .collect();
    OpenNetwork::new(kinds.values().cloned().collect(), &names, 0, &wires).unwrap()
}

fn relation(points: usize, related: impl Fn(usize, usize) -> bool) -> Vec<(usize, usize)> {
    (0..points)
        .flat_map(|a| (0..a).map(move |b| (a, b)))
        .filter(|&(a, b)| related(a, b))
        .collect()
}

/// Replaces every vertex by the even subsets of its edges.
fn twisted(vertices: usize, base: &[(usize, usize)], twist: bool) -> (usize, Vec<(usize, usize)>) {
    let mut count = 0;
    let mut edges = Vec::new();
    let mut outer = vec![Vec::new(); base.len()];
    for vertex in 0..vertices {
        let incident: Vec<_> = (0..base.len())
            .filter(|&edge| base[edge].0 == vertex || base[edge].1 == vertex)
            .collect();
        let first = count;
        count += 2 * incident.len();
        for (place, &edge) in incident.iter().enumerate() {
            outer[edge].push(first + 2 * place);
        }
        for subset in 0..1usize << incident.len() {
            if subset.count_ones() % 2 == 0 {
                for place in 0..incident.len() {
                    edges.push((count, first + 2 * place + (subset >> place & 1)));
                }
                count += 1;
            }
        }
    }
    for (edge, ends) in outer.iter().enumerate() {
        for value in 0..2 {
            let flip = usize::from(twist && edge == 0);
            edges.push((ends[0] + value, ends[1] + (value ^ flip)));
        }
    }
    (count, edges)
}

/// Graphs whose vertices all look alike to repeated colouring by neighbours.
/// The group orders are textbook values.
#[test]
fn refinement_alone_cannot_decide_these_graphs() {
    let mut random = Random(0x5eed_0505);
    let k4: Vec<_> = relation(4, |_, _| true);
    let petersen = {
        // Two-element subsets of five points, joined if disjoint.
        let sets: Vec<_> = (0..5).flat_map(|a| (0..a).map(move |b| (a, b))).collect();
        relation(10, move |i, j| {
            let (a, b) = (sets[i], sets[j]);
            a.0 != b.0 && a.0 != b.1 && a.1 != b.0 && a.1 != b.1
        })
    };
    let rook = relation(16, |a, b| a / 4 == b / 4 || a % 4 == b % 4);
    let shrikhande = relation(16, |a, b| {
        let (r, c) = ((4 + a / 4 - b / 4) % 4, (4 + a % 4 - b % 4) % 4);
        matches!((r, c), (0, 1 | 3) | (1 | 3, 0) | (1, 1) | (3, 3))
    });
    let paley = relation(13, |a, b| [1, 3, 4, 9, 10, 12].contains(&(a - b)));
    let two_triangles = vec![(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)];
    let hexagon: Vec<_> = (0..6).map(|i| (i, (i + 1) % 6)).collect();
    let (plain, straight) = twisted(4, &k4, false);
    let (_, crossed) = twisted(4, &k4, true);
    let (_, moved) = {
        // The position of the twist does not matter.
        let mut base = k4.clone();
        base.rotate_left(3);
        twisted(4, &base, true)
    };
    // Cycles of the base graph act without moving a vertex. K4 has 2³ of them.
    let cases = [
        (4, k4.clone(), 24),
        (10, petersen, 120),
        (16, rook, 1152),
        (16, shrikhande, 192),
        (13, paley, 78),
        (6, two_triangles, 72),
        (6, hexagon, 12),
        (plain, straight, 8 * 24),
        (plain, crossed.clone(), 8 * 24),
    ];
    let mut catalogue = Catalogue::new();
    let mut forms = Vec::new();
    for (vertices, edges, order) in &cases {
        let mut known = None;
        for _ in 0..4 {
            let network = graph(*vertices, edges, &mut random);
            let mut assembly = Assembly::from_network(&network, Boundary::Free).unwrap();
            let analysis = assembly.analyse(&mut catalogue, BUDGET).unwrap();
            assert_eq!(analysis.order(), number(*order));
            assert!(
                analysis
                    .generators()
                    .all(|g| analysis.assembly().is_symmetry(&g))
            );
            let form = analysis.form();
            assert!(known.as_ref().is_none_or(|known| *known == form));
            known = Some(form);
        }
        forms.extend(known);
    }
    for (index, form) in forms.iter().enumerate() {
        assert!(!forms[..index].contains(form));
    }
    let network = graph(plain, &moved, &mut random);
    assert_eq!(form(&network, Boundary::Free, &mut catalogue), forms[8]);
    assert_ne!(form(&network, Boundary::Free, &mut catalogue), forms[7]);
}

#[test]
fn an_exhausted_budget_can_be_raised() {
    let mut random = Random(0x5eed_0506);
    let rook = relation(16, |a, b| a / 4 == b / 4 || a % 4 == b % 4);
    let network = graph(16, &rook, &mut random);
    let mut assembly = Assembly::from_network(&network, Boundary::Free).unwrap();
    let mut catalogue = Catalogue::new();
    for budget in [0, 1, 5] {
        let error = assembly.analyse(&mut catalogue, budget).unwrap_err();
        assert!(matches!(error, ComponentError::Search(_)), "{error}");
        assert!(catalogue.classes().is_empty());
    }
    let order = assembly.analyse(&mut catalogue, BUDGET).unwrap().order();
    assert_eq!(order, number(1152));
}

/// Regular graphs with few symmetries reach many leaves that refinement does
/// not tell apart. The least one must not depend on the numbering.
#[test]
fn numbering_never_changes_the_form_of_a_regular_graph() {
    let mut random = Random(0x5eed_0507);
    let mut catalogue = Catalogue::with_limit(0);
    let mut forms: Vec<(CanonicalForm, OpenNetwork)> = Vec::new();
    for round in 0..60 {
        let vertices = 6 + 2 * (round % 6);
        let mut order: Vec<_> = (0..vertices).collect();
        let mut edges: Vec<_> = (0..vertices).map(|i| (i, (i + 1) % vertices)).collect();
        for _ in 0..1 + round % 3 {
            random.shuffle(&mut order);
            edges.extend(order.chunks_exact(2).map(|pair| (pair[0], pair[1])));
        }
        let network = graph(vertices, &edges, &mut random);
        let known = form(&network, Boundary::Free, &mut catalogue);
        for _ in 0..8 {
            let other = graph(vertices, &edges, &mut random);
            assert_eq!(form(&other, Boundary::Free, &mut catalogue), known);
        }
        forms.push((known, network));
    }
    // Different forms mean different graphs, by the dense search.
    let mut equal = 0;
    for (index, (a, left)) in forms.iter().enumerate() {
        for (b, right) in &forms[..index] {
            let small = left.shape().ports <= 24 && left.shape() == right.shape();
            if small && left.shape().occurrences == 6 {
                let word = |n: &OpenNetwork| {
                    n.analyse(Boundary::Free, BUDGET)
                        .unwrap()
                        .canonical()
                        .word()
                        .to_vec()
                };
                assert_eq!(a == b, word(left) == word(right));
            }
            equal += usize::from(a == b);
        }
    }
    assert!(equal > 0);
}
