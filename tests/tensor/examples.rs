//! Identities known by hand, counts from closed formulas, and large inputs.

use std::collections::BTreeSet;

use canonicalisation::blocks::SlotMove;
use canonicalisation::coset::{self, CosetError};
use canonicalisation::order::Order;
use canonicalisation::tensor::{
    Algebra, Canonical, Declarations, Factor, Grade, Method, Metric, Monomial, Name, Space,
    TensorError, TensorKind, symmetry,
};
use canonicalisation::{Generator, Sign};

use crate::random::{Limits, Random, problem, scramble};

const BUDGET: usize = 1_000_000;

/// One symmetric index type with some common tensors.
fn algebra() -> Algebra {
    let mut algebra = Algebra::new();
    algebra.index_type("V", Metric::Symmetric).unwrap();
    for (name, rank, moves) in [
        ("R", 4, symmetry::riemann()),
        ("F", 2, symmetry::antisymmetric(2)),
        ("f", 3, symmetry::antisymmetric(3)),
        ("S", 2, symmetry::symmetric(2)),
        ("M", 2, Vec::new()),
        ("p", 1, Vec::new()),
        ("q", 1, Vec::new()),
        ("m", 0, Vec::new()),
    ] {
        algebra
            .tensor(name, &vec!["V"; rank], moves, Grade::Even)
            .unwrap();
    }
    algebra.tensor("c", &[], Vec::new(), Grade::Odd).unwrap();
    algebra
        .tensor("eta", &["V"], Vec::new(), Grade::Odd)
        .unwrap();
    for name in ["i", "j", "k"] {
        algebra.free(name, "V").unwrap();
    }
    algebra
}

fn without_names(mut algebra: Algebra, names: &[(&str, bool)]) -> Algebra {
    let declarations = algebra.declarations().clone();
    assert_eq!(declarations.names.len(), 3);
    algebra = Algebra::new();
    algebra.index_type("V", Metric::Symmetric).unwrap();
    let kinds = ["R", "F", "f", "S", "M", "p", "q", "m", "c", "eta"];
    for (name, kind) in kinds.iter().zip(declarations.kinds) {
        let slots = vec!["V"; kind.slots.len()];
        algebra
            .tensor(name, &slots, kind.moves, kind.grade)
            .unwrap();
    }
    for &(name, component) in names {
        if component {
            algebra.component(name, "V").unwrap();
        } else {
            algebra.free(name, "V").unwrap();
        }
    }
    algebra
}

fn check(algebra: &Algebra, cases: &[(&str, &str)]) {
    for (product, expected) in cases {
        let term = algebra.canonicalise(product, BUDGET).unwrap();
        assert_eq!(term.to_string(), *expected, "{product}");
        let certified = algebra.certify(product, BUDGET).unwrap();
        assert_eq!(certified.monomial(), term.result().monomial(), "{product}");
        assert_eq!(certified.sign(), term.sign(), "{product}");
    }
}

#[test]
fn contractions_without_free_indices() {
    check(
        &without_names(algebra(), &[]),
        &[
            ("", "1"),
            ("p(x) p(x)", "p(d0) p(d0)"),
            ("q(x) * p(x)", "p(d0) q(d0)"),
            ("F(x, y) p(x) p(y)", "0"),
            ("F(x, y) p(x) q(y)", "F(d0, d1) p(d0) q(d1)"),
            ("F(x, y) q(x) p(y)", "-F(d0, d1) p(d0) q(d1)"),
            // Two different antisymmetric tensors do not cancel, nor do equal ones.
            ("F(x, y) F(x, y)", "F(d0, d1) F(d0, d1)"),
            ("F(x, y) F(y, x)", "-F(d0, d1) F(d0, d1)"),
            ("F(x, y) S(y, x)", "0"),
            // Tr F³ vanishes, Tr F⁴ does not.
            ("F(x, y) F(y, z) F(z, x)", "0"),
            (
                "F(x, y) F(y, z) F(z, w) F(w, x)",
                "F(d0, d1) F(d0, d2) F(d1, d3) F(d2, d3)",
            ),
            ("R(x, x, y, z) S(y, z)", "0"),
            ("R(x, y, x, y)", "R(d0, d1, d0, d1)"),
            ("R(x, y, y, x)", "-R(d0, d1, d0, d1)"),
            ("M(x, y) M(y, x)", "M(d0, d1) M(d1, d0)"),
            ("M(x, y) M(x, y)", "M(d0, d1) M(d0, d1)"),
            // Odd factors anticommute, also without any slot.
            ("c c", "0"),
            ("m m", "m m"),
            ("eta(x) eta(x)", "0"),
            ("eta(x) p(x) c m", "-p(d0) m c eta(d0)"),
            ("eta(x) eta(y) S(x, y)", "0"),
            ("eta(x) eta(y) F(x, y)", "F(d0, d1) eta(d0) eta(d1)"),
            // The structure constants on a triangle, and on two joined triangles.
            ("f(a, b, c) f(a, b, c)", "f(d0, d1, d2) f(d0, d1, d2)"),
        ],
    );
}

#[test]
fn free_indices_and_components() {
    let free = without_names(algebra(), &[("i", false), ("j", false)]);
    check(
        &free,
        &[
            ("F(j, i)", "-F(i, j)"),
            ("F(i, x) F(x, j)", "-F(i, d0) F(j, d0)"),
            ("p(j) p(i)", "p(i) p(j)"),
            ("eta(j) eta(i)", "-eta(i) eta(j)"),
            ("R(x, j, i, x)", "-R(i, d0, j, d0)"),
        ],
    );
    let fixed = without_names(algebra(), &[("0", true), ("d0", true), ("i", false)]);
    check(
        &fixed,
        &[
            ("F(0, 0) p(i)", "0"),
            ("S(0, 0) p(i)", "S(0, 0) p(i)"),
            // Declared names are not used for dummies.
            ("F(x, 0) F(0, x) p(i)", "-F(0, d1) F(0, d1) p(i)"),
            ("R(0, x, 0, x) p(d0) p(i)", "R(0, d1, 0, d1) p(d0) p(i)"),
        ],
    );
}

#[test]
fn metrics_and_operators() {
    let mut algebra = Algebra::new();
    algebra.index_type("spinor", Metric::Antisymmetric).unwrap();
    algebra.index_type("matrix", Metric::None).unwrap();
    algebra.index_type("vector", Metric::Symmetric).unwrap();
    let matrix = ["matrix"; 2];
    for (name, slots, grade) in [
        ("phi", &["spinor"][..], Grade::Even),
        ("chi", &["spinor"], Grade::Even),
        ("psi", &["spinor"], Grade::Odd),
        ("A", &matrix, Grade::Even),
        ("B", &matrix, Grade::Even),
        ("Q", &matrix, Grade::Odd),
        ("p", &["vector"], Grade::Even),
        ("theta", &[], Grade::Odd),
    ] {
        algebra.tensor(name, slots, Vec::new(), grade).unwrap();
    }
    algebra
        .operator("G", &["vector"], Vec::new(), Grade::Even)
        .unwrap();
    algebra
        .operator("a", &["vector"], Vec::new(), Grade::Odd)
        .unwrap();
    check(
        &algebra,
        &[
            // An antisymmetric metric turns the rules for the grades round.
            ("phi(-x) chi(x)", "-phi(d0) chi(-d0)"),
            ("phi(x) phi(-x)", "0"),
            ("psi(x) psi(-x)", "psi(d0) psi(-d0)"),
            ("psi(-x) psi(x)", "-psi(d0) psi(-d0)"),
            // Traces are cyclic, but they are not symmetric under reversal.
            ("B(x, -y) A(y, -x)", "A(d0, -d1) B(d1, -d0)"),
            (
                "A(x, -y) A(y, -z) B(z, -x)",
                "A(d0, -d1) A(d1, -d2) B(d2, -d0)",
            ),
            (
                "A(x, -y) B(y, -z) A(z, -x)",
                "A(d0, -d1) A(d1, -d2) B(d2, -d0)",
            ),
            ("Q(x, -y) Q(y, -x)", "0"),
            (
                "Q(x, -y) Q(y, -z) Q(z, -x)",
                "Q(d0, -d1) Q(d1, -d2) Q(d2, -d0)",
            ),
            // Operators keep their order but pass other factors.
            ("G(x) p(x) G(y) p(y)", "G(d0) G(d1) p(d0) p(d1)"),
            ("G(x) G(y) G(x) G(y)", "G(d0) G(d1) G(d0) G(d1)"),
            ("G(x) G(y) G(y) G(x)", "G(d0) G(d1) G(d1) G(d0)"),
            ("theta a(x) p(x)", "-a(d0) p(d0) theta"),
            ("a(x) a(x)", "a(d0) a(d0)"),
        ],
    );
}

#[test]
fn notation_errors() {
    let algebra = algebra();
    for product in [
        "p(i",
        "p i)",
        "p()",
        "p(x, y)",
        "p",
        "z(i)",
        "p(x)",
        "p(x) p(x) p(x)",
        "p(i) *",
        "* p(i)",
        "p(i) ** p(j)",
        "p(--i)",
        "p(i j)",
        "m(i)",
        "(i)",
    ] {
        let error = algebra.parse(product).unwrap_err();
        assert!(
            matches!(error, TensorError::Notation(_)),
            "{product}: {error}"
        );
    }
    // Free indices are checked with the declarations.
    for product in ["p(i)", "p(i) p(j) p(k) p(k)"] {
        let error = algebra.canonicalise(product, BUDGET).unwrap_err();
        assert!(
            matches!(error, TensorError::Occurrences { .. }),
            "{product}: {error}"
        );
    }
    let mut spinors = Algebra::new();
    spinors.index_type("s", Metric::Antisymmetric).unwrap();
    spinors.index_type("v", Metric::Symmetric).unwrap();
    spinors
        .tensor("e", &["s", "v"], Vec::new(), Grade::Even)
        .unwrap();
    assert!(spinors.parse("e(a, b) e(-a, b)").is_ok());
    assert!(spinors.parse("e(a, b) e(a, b)").is_err());
    assert!(spinors.parse("e(a, b) e(-b, a)").is_err());
    assert!(spinors.index_type("s", Metric::None).is_err());
    assert!(spinors.index_type("a b", Metric::None).is_err());
    assert!(spinors.tensor("e", &[], Vec::new(), Grade::Even).is_err());
    assert!(
        spinors
            .tensor("g", &["w"], Vec::new(), Grade::Even)
            .is_err()
    );
    assert!(spinors.free("i", "w").is_err());
    // Exchanging slots of different types is not a symmetry.
    let moves = symmetry::symmetric(2);
    assert!(
        spinors
            .tensor("g", &["s", "v"], moves, Grade::Even)
            .is_err()
    );
    assert_eq!(spinors.declarations().kinds.len(), 1);
}

#[test]
fn numeric_errors() {
    let kind = TensorKind::new(vec![0, 0], symmetry::antisymmetric(2), Grade::Even);
    let good = Declarations {
        types: vec![Metric::Symmetric, Metric::None],
        kinds: vec![kind.clone()],
        names: vec![Name {
            index_type: 0,
            component: false,
        }],
    };
    let mut bad = good.clone();
    bad.names[0].index_type = 2;
    assert!(matches!(Space::new(bad), Err(TensorError::UnknownType(2))));
    let mut bad = good.clone();
    bad.kinds[0].slots[1] = 1;
    assert!(matches!(
        Space::new(bad),
        Err(TensorError::MixedTypes { kind: 0, index: 0 })
    ));
    for positions in [vec![0, 0], vec![0], vec![0, 2], vec![1, 0, 2]] {
        let mut bad = good.clone();
        bad.kinds[0].moves[0].positions = positions;
        assert!(matches!(
            Space::new(bad),
            Err(TensorError::InvalidMove { kind: 0, index: 0 })
        ));
    }

    let space = Space::new(good).unwrap();
    let solve = |pairs: &[usize], factors: &[(usize, &[usize])]| {
        let monomial = Monomial {
            pairs: pairs.to_vec(),
            factors: factors
                .iter()
                .map(|&(kind, labels)| Factor {
                    kind,
                    labels: labels.to_vec(),
                })
                .collect(),
        };
        let compiled = space
            .compile(&monomial)
            .err()
            .map(|error| error.to_string());
        let result = space.canonicalise(&monomial, BUDGET);
        assert_eq!(
            compiled,
            result.as_ref().err().map(|error| error.to_string())
        );
        result
    };
    assert!(solve(&[1, 0], &[(0, &[0, 1]), (0, &[0, 2])]).is_err());
    let count = usize::MAX;
    for (pairs, factors) in [
        (&[1][..], &[(0, &[0, 1][..])][..]),
        (&[1, 0, 0], &[(0, &[0, 1])]),
        // Pairs that cannot fit must not cause a large allocation.
        (&[count, 0], &[(0, &[0, 1])]),
        (&[count / 2, 1], &[(0, &[0, 1])]),
        (&[1, 0], &[(1, &[0, 1])]),
        (&[1, 0], &[(0, &[0, 1, 2])]),
        (&[1, 0], &[(0, &[0])]),
        (&[1, 0], &[(0, &[0, 1])]),
        (&[1, 0], &[(0, &[0, 3])]),
        (&[1, 0], &[(0, &[0, count])]),
        // The pair belongs to the other type.
        (&[0, 1], &[(0, &[0, 1])]),
        (&[0, 0], &[]),
    ] {
        assert!(solve(pairs, factors).is_err(), "{pairs:?} {factors:?}");
    }
    let budget = space.canonicalise(
        &Monomial {
            pairs: vec![1, 0],
            factors: vec![Factor {
                kind: 0,
                labels: vec![1, 2],
            }],
        },
        0,
    );
    assert!(matches!(
        budget,
        Err(TensorError::Occurrences { label: 0, count: 0 })
    ));
}

/// All ways to join an even number of slots in pairs.
fn pairings(slots: &[usize]) -> Vec<Vec<(usize, usize)>> {
    let Some((&first, rest)) = slots.split_first() else {
        return vec![Vec::new()];
    };
    (0..rest.len())
        .flat_map(|index| {
            let mut others = rest.to_vec();
            let partner = others.remove(index);
            pairings(&others).into_iter().map(move |mut pairs| {
                pairs.push((first, partner));
                pairs
            })
        })
        .collect()
}

/// The monomial with equal tensors whose slots are joined as given.
fn contracted(rank: usize, pairs: &[(usize, usize)]) -> Monomial {
    let mut labels = vec![0; 2 * pairs.len()];
    for (index, &(first, second)) in pairs.iter().enumerate() {
        labels[first] = 2 * index;
        labels[second] = 2 * index + 1;
    }
    Monomial {
        pairs: vec![pairs.len()],
        factors: labels
            .chunks(rank)
            .map(|labels| Factor {
                kind: 0,
                labels: labels.to_vec(),
            })
            .collect(),
    }
}

fn one_tensor(rank: usize, moves: Vec<canonicalisation::blocks::SlotMove>, grade: Grade) -> Space {
    Space::new(Declarations {
        types: vec![Metric::Symmetric],
        kinds: vec![TensorKind::new(vec![0; rank], moves, grade)],
        names: Vec::new(),
    })
    .unwrap()
}

/// The classes of all contractions of equal tensors. The class sizes, which
/// follow from the group orders, have to add up to the number of pairings.
fn classes(space: &Space, rank: usize, count: usize) -> BTreeSet<(Vec<usize>, bool)> {
    let slots: Vec<_> = (0..rank * count).collect();
    let all = pairings(&slots);
    let mut result = BTreeSet::new();
    let mut total = Order::zero();
    let names: Order = (1..=slots.len() / 2).map(|pair| 2 * pair).product();
    for pairs in &all {
        let found = space
            .canonicalise(&contracted(rank, pairs), BUDGET)
            .unwrap();
        if result.insert((found.word().to_vec(), found.sign() == Sign::Zero)) {
            // Each class has |G| / |stabiliser| words, and `names` of them
            // belong to the same pairing.
            let mut size: u128 = found.group_order().to_string().parse().unwrap();
            size /= found
                .stabiliser_order()
                .to_string()
                .parse::<u128>()
                .unwrap();
            size /= names.to_string().parse::<u128>().unwrap();
            total += &[usize::try_from(size).unwrap()].into_iter().product();
        }
    }
    assert_eq!(total.to_string(), all.len().to_string());
    result
}

#[test]
fn curvature_invariants_are_counted() {
    // Complete contractions of one, two and three curvature tensors up to the
    // exchange symmetries. The cyclic identity would relate some of them.
    let space = one_tensor(4, symmetry::riemann(), Grade::Even);
    for (count, survivors) in [(1, 1), (2, 4), (3, 13)] {
        let found = classes(&space, 4, count);
        let nonzero = found.iter().filter(|(_, zero)| !zero).count();
        assert_eq!(nonzero, survivors, "{count} factors");
    }
}

#[test]
fn cubic_graphs_are_counted() {
    // Multigraphs with loops in which every vertex has degree three.
    let space = one_tensor(3, symmetry::symmetric(3), Grade::Even);
    assert_eq!(classes(&space, 3, 2).len(), 2);
    assert_eq!(classes(&space, 3, 4).len(), 8);
}

/// Three slots on each vertex, joined along the edges of a cubic graph.
fn cubic(edges: &[(usize, usize)]) -> Monomial {
    let mut used = vec![0; 2 * edges.len() / 3];
    let mut slot = |vertex: usize| {
        used[vertex] += 1;
        3 * vertex + used[vertex] - 1
    };
    let pairs: Vec<_> = edges.iter().map(|&(a, b)| (slot(a), slot(b))).collect();
    contracted(3, &pairs)
}

/// The automorphisms of a connected simple cubic graph.
///
/// Returns their number, and whether one of them is odd on the slots. Each
/// vertex contributes the sign with which its slots go to those of its image.
/// The images are chosen breadth first, so that cycles close early.
fn automorphisms(edges: &[(usize, usize)]) -> (usize, bool) {
    let count = 2 * edges.len() / 3;
    // The neighbours in the order in which `cubic` hands out the slots.
    let mut neighbours: Vec<Vec<usize>> = vec![Vec::new(); count];
    for &(a, b) in edges {
        neighbours[a].push(b);
        neighbours[b].push(a);
    }
    let mut order = vec![0];
    for next in 0..count {
        for &vertex in &neighbours[order[next]] {
            if !order.contains(&vertex) {
                order.push(vertex);
            }
        }
    }
    let mut found = (0, false);
    // The images of the first vertices in this order.
    let mut open: Vec<Vec<usize>> = vec![Vec::new()];
    while let Some(images) = open.pop() {
        if images.len() == count {
            let mut image_of = vec![0; count];
            for (&vertex, &image) in order.iter().zip(&images) {
                image_of[vertex] = image;
            }
            let odd = (0..count).filter(|&vertex| {
                let there = &neighbours[image_of[vertex]];
                let place = |n: &usize| there.iter().position(|&m| m == image_of[*n]);
                let places: Vec<_> = neighbours[vertex].iter().map(place).collect();
                (places[0] > places[1]) ^ (places[0] > places[2]) ^ (places[1] > places[2])
            });
            found.1 |= odd.count() % 2 == 1;
            found.0 += 1;
            continue;
        }
        let vertex = order[images.len()];
        for image in (0..count).filter(|image| !images.contains(image)) {
            let fits = images.iter().zip(&order).all(|(other_image, other)| {
                neighbours[vertex].contains(other) == neighbours[image].contains(other_image)
            });
            if fits {
                let mut longer = images.clone();
                longer.push(image);
                open.push(longer);
            }
        }
    }
    found
}

#[test]
fn symmetric_graphs_have_known_groups() {
    let ring = |n: usize, start: usize, step: usize| {
        (0..n).map(move |i| (start + i, start + (i + step) % n))
    };
    let prism = |n: usize, step: usize| -> Vec<(usize, usize)> {
        let rungs = (0..n).map(move |i| (i, n + i));
        ring(n, 0, 1).chain(ring(n, n, step)).chain(rungs).collect()
    };
    let cube: Vec<_> = (0..8)
        .flat_map(|v| (0..3).map(move |bit| (v, v ^ 1 << bit)))
        .filter(|(a, b)| a < b)
        .collect();
    let complete = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].to_vec();
    let bipartite: Vec<_> = (0..9).map(|i| (i / 3, 3 + i % 3)).collect();
    let mut outcomes = [false; 2];
    for (name, edges, order) in [
        ("K4", complete, 24),
        ("K33", bipartite, 72),
        ("cube", cube, 48),
        ("Petersen", prism(5, 2), 120),
        ("Möbius-Kantor", prism(8, 3), 96),
        ("dodecahedron", prism(10, 2), 120),
        ("Desargues", prism(10, 3), 240),
        ("Nauru", prism(12, 5), 144),
        ("prism 7", prism(7, 1), 28),
        ("prism 40", prism(40, 1), 160),
    ] {
        // The group orders are well known and are also counted here.
        let (counted, zero) = automorphisms(&edges);
        assert_eq!(counted, order, "{name}");
        outcomes[usize::from(zero)] = true;
        let monomial = cubic(&edges);
        for negative in [false, true] {
            let moves = if negative {
                symmetry::antisymmetric(3)
            } else {
                symmetry::symmetric(3)
            };
            let space = one_tensor(3, moves, Grade::Even);
            let result = space.canonicalise(&monomial, 20_000).unwrap();
            assert_eq!(result.method(), Method::Slots);
            assert_eq!(
                result.stabiliser_order().to_string(),
                order.to_string(),
                "{name}"
            );
            assert_eq!(
                result.sign() == Sign::Zero,
                negative && zero,
                "{name} {negative}"
            );
        }
    }
    assert_eq!(outcomes, [true; 2]);
}

/// Checks that a rewritten monomial has the same canonical form and that the
/// signs differ by that of the route.
fn check_scrambled(random: &mut Random, declarations: &Declarations, monomial: &Monomial) {
    let space = Space::new(declarations.clone()).unwrap();
    let first = space.canonicalise(monomial, BUDGET).unwrap();
    let (other, negative) = scramble(random, declarations, monomial, 60);
    let second = space.canonicalise(&other, BUDGET).unwrap();
    assert_eq!(first.monomial(), second.monomial(), "{monomial:?}");
    assert_eq!(first.stabiliser_order(), second.stabiliser_order());
    let expected = match first.sign() {
        Sign::Zero => Sign::Zero,
        sign if (sign == Sign::Negative) == negative => Sign::Positive,
        _ => Sign::Negative,
    };
    assert_eq!(second.sign(), expected, "{monomial:?}");
}

#[test]
fn rewritten_products_keep_their_form() {
    let mut random = Random(0x7e_0301);
    let limits = Limits {
        types: 3,
        kinds: 4,
        factors: 14,
        rank: 5,
        width: 32,
    };
    for _ in 0..150 {
        let (declarations, monomial) = problem(&mut random, &limits);
        check_scrambled(&mut random, &declarations, &monomial);
    }
}

/// Compares the result with the general coset search on the compiled action,
/// and checks the witnesses with it. Returns false if that search gives up.
fn agrees_with_cosets(space: &Space, monomial: &Monomial, result: &Canonical) -> bool {
    let action = space.compile(monomial).unwrap();
    let search = |word: &[usize], generators: &[Generator]| match coset::canonicalise(
        word,
        action.label_count,
        generators,
        10_000,
    ) {
        Ok(general) => Some(general),
        Err(CosetError::NodeBudgetExceeded { .. }) => None,
        Err(error) => panic!("{error}"),
    };
    let act = |step: &Generator| -> Vec<usize> {
        let labels = step.positions.iter().map(|&slot| action.word[slot]);
        labels.map(|label| step.labels[label]).collect()
    };
    let transport = result.transport_generator();
    assert_eq!(act(&transport), result.word(), "{monomial:?}");
    let fixers: Vec<_> = result
        .symmetries()
        .iter()
        .map(|symmetry| result.symmetry_generator(symmetry))
        .collect();
    assert!(fixers.iter().all(|fixer| act(fixer) == action.word));

    let Some(general) = search(&action.word, &action.generators) else {
        return false;
    };
    assert_eq!(result.word(), general.word(), "{monomial:?}");
    assert_eq!(result.group_order(), general.group_order());
    assert_eq!(result.stabiliser_order(), general.stabiliser_order());
    // The symmetries generate a group of the same order.
    if let Some(generated) = search(&action.word, &fixers) {
        assert_eq!(generated.group_order(), general.stabiliser_order());
    }
    let sign = match general.sign() {
        Sign::Zero => Sign::Zero,
        sign if (sign == Sign::Negative) == action.layout.negative => Sign::Positive,
        _ => Sign::Negative,
    };
    assert_eq!(result.sign(), sign, "{monomial:?}");
    true
}

#[test]
fn methods_agree_on_larger_products() {
    let mut random = Random(0x7e_0302);
    let limits = Limits {
        types: 2,
        kinds: 3,
        factors: 8,
        rank: 5,
        width: 14,
    };
    let mut compared = 0;
    for _ in 0..400 {
        let (declarations, monomial) = problem(&mut random, &limits);
        let space = Space::new(declarations).unwrap();
        let result = space.canonicalise(&monomial, BUDGET).unwrap();
        assert_eq!(result.method(), Method::Slots);
        compared += usize::from(agrees_with_cosets(&space, &monomial, &result));
    }
    assert!(compared > 350);
}

#[test]
fn methods_agree_on_larger_tensors() {
    let mut random = Random(0x7e_0303);
    let limits = Limits {
        types: 1,
        kinds: 2,
        factors: 5,
        rank: 9,
        width: 26,
    };
    let mut compared = 0;
    let mut zeros = 0;
    for _ in 0..600 {
        let (declarations, monomial) = problem(&mut random, &limits);
        let space = Space::new(declarations).unwrap();
        let result = space.canonicalise(&monomial, BUDGET).unwrap();
        assert_eq!(result.method(), Method::Slots);
        compared += usize::from(agrees_with_cosets(&space, &monomial, &result));
        zeros += usize::from(result.sign() == Sign::Zero);
    }
    assert!(compared > 500, "{compared}");
    assert!((100..500).contains(&zeros), "{zeros}");
}

#[test]
fn many_equal_factors() {
    // Scalars have no slots, so their exchanges are symmetries by themselves.
    let algebra = without_names(algebra(), &[]);
    let factorial = |n: usize| (1..=n).product::<Order>();
    let many = algebra.canonicalise(&"m ".repeat(300), 1_000).unwrap();
    assert_eq!(many.sign(), Sign::Positive);
    assert_eq!(many.result().group_order(), factorial(300));
    assert_eq!(many.result().stabiliser_order(), factorial(300));

    // A product of k independent squares F(x, y) F(x, y).
    let count = 24;
    let product: String = (0..count)
        .map(|i| format!("F(x{i}, y{i}) F(y{i}, x{i}) "))
        .collect();
    let result = algebra.canonicalise(&product, 1_000).unwrap();
    assert_eq!(result.sign(), Sign::Positive);
    // Each square has four symmetries, and they can be exchanged.
    let order: Order = (1..=count).map(|copy| 4 * copy).product();
    assert_eq!(result.result().stabiliser_order(), order);
}

#[test]
fn large_slot_groups_use_the_other_methods() {
    let mut algebra = Algebra::new();
    algebra.index_type("V", Metric::Symmetric).unwrap();
    let slots = ["V"; 9];
    // Five slots and four slots can be exchanged among themselves.
    let blocks = |negative: bool| -> Vec<SlotMove> {
        let mut moves = if negative {
            symmetry::antisymmetric(9)
        } else {
            symmetry::symmetric(9)
        };
        moves.remove(4);
        moves
    };
    algebra
        .tensor("E", &slots, blocks(true), Grade::Even)
        .unwrap();
    algebra
        .tensor("S", &slots, blocks(false), Grade::Odd)
        .unwrap();
    algebra.tensor("p", &["V"], Vec::new(), Grade::Odd).unwrap();
    let dummies = "a, b, c, d, e, f, g, h, i";
    let square = algebra
        .canonicalise(&format!("E({dummies}) E({dummies})"), BUDGET)
        .unwrap();
    assert_eq!(square.result().method(), Method::Cosets);
    assert_eq!(square.sign(), Sign::Positive);
    assert_eq!(square.result().stabiliser_order().to_string(), "5760");
    let mixed = algebra
        .canonicalise(&format!("E({dummies}) S({dummies})"), BUDGET)
        .unwrap();
    assert_eq!(mixed.sign(), Sign::Zero);

    // Free indices alone are sorted. The transport has to be valid as well.
    let names = ["k", "j", "a", "b", "z", "y", "m", "n", "c"];
    for name in names {
        algebra.component(name, "V").unwrap();
    }
    let list = names.join(", ");
    let sorted = algebra
        .canonicalise(&format!("p(y) S({list}) E({list}) p(k)"), BUDGET)
        .unwrap();
    let result = sorted.result();
    assert_eq!(result.method(), Method::Blocks);
    assert_eq!(result.visited(), 0);
    let certified = algebra
        .certify(&format!("p(y) S({list}) E({list}) p(k)"), BUDGET)
        .unwrap();
    assert_eq!(certified.monomial(), result.monomial());
    assert_eq!(certified.sign(), result.sign());
    assert_eq!(certified.certificate().group_order(), result.group_order());
    let compiled = certified.compiled();
    let act = |step: &Generator| -> Vec<usize> {
        let labels = step.positions.iter().map(|&slot| compiled.word[slot]);
        labels.map(|label| step.labels[label]).collect()
    };
    assert_eq!(act(&result.transport_generator()), result.word());
    let repeated = algebra
        .canonicalise(
            "E(k, j, a, b, z, y, m, n, c) E(z, j, a, b, k, y, m, n, c)",
            BUDGET,
        )
        .unwrap();
    assert_eq!(repeated.result().method(), Method::Blocks);
    assert_eq!(repeated.result().symmetries().len(), 1);
    let [symmetry] = repeated.result().symmetries() else {
        panic!("equal factors can be exchanged");
    };
    assert_eq!(symmetry.factors, [(0, 1), (1, 0)]);
    assert_eq!(symmetry.slots.len(), 18);
    assert!(!symmetry.negative);
}

#[test]
fn exhausted_budgets_and_sizes_are_reported() {
    let space = one_tensor(3, symmetry::symmetric(3), Grade::Even);
    let edges: Vec<_> = (0..10)
        .flat_map(|i| [(i, (i + 1) % 10), (10 + i, 10 + (i + 3) % 10), (i, 10 + i)])
        .collect();
    let monomial = cubic(&edges);
    let needed = space.canonicalise(&monomial, BUDGET).unwrap().visited();
    assert_eq!(
        space.canonicalise(&monomial, needed).unwrap().visited(),
        needed
    );
    let short = space.canonicalise(&monomial, needed - 1);
    assert!(matches!(
        short,
        Err(TensorError::Search(CosetError::NodeBudgetExceeded { .. }))
    ));

    // A long chain can be solved, but its action is too large to write down.
    let space = one_tensor(2, symmetry::antisymmetric(2), Grade::Even);
    let count = 3_000;
    let pairs: Vec<_> = (0..count)
        .map(|i| (2 * i + 1, 2 * ((i + 1) % count)))
        .collect();
    let monomial = contracted(2, &pairs);
    assert!(matches!(
        space.compile(&monomial),
        Err(TensorError::TooLarge)
    ));
    assert!(matches!(
        space.certify(&monomial, BUDGET),
        Err(TensorError::TooLarge)
    ));
}
