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
