//! Exhaustive transport queries in small ambient groups. None of the oracles
//! use stabiliser chains, sifting, the selector or a canonical search.

use canonicalisation::answer::{Check, Outcome, Request, Submission, Word, check_sparse};
use canonicalisation::group::Permutation;
use canonicalisation::network::open::{Boundary, OpenKind, OpenNetwork, PortType};
use canonicalisation::network::{Exchange, Move, Port, SlotGenerator, Wire};
use canonicalisation::order::Order;
use canonicalisation::sparse::{Graph, Labelling};
use canonicalisation::{Generator, Sign};

const S3: [[usize; 3]; 6] = [
    [0, 1, 2],
    [0, 2, 1],
    [1, 0, 2],
    [1, 2, 0],
    [2, 0, 1],
    [2, 1, 0],
];

fn closure<T: Eq>(one: T, gens: &[T], then: impl Fn(&T, &T) -> T) -> Vec<T> {
    let mut group = vec![one];
    let mut i = 0;
    while i < group.len() {
        for g in gens {
            let product = then(&group[i], g);
            if !group.contains(&product) {
                group.push(product);
            }
        }
        i += 1;
    }
    group
}

fn element(positions: usize, labels: usize, negative: bool) -> Generator {
    Generator {
        positions: S3[positions].to_vec(),
        labels: S3[labels].to_vec(),
        negative,
    }
}

fn then(a: &Generator, b: &Generator) -> Generator {
    Generator {
        positions: b.positions.iter().map(|&i| a.positions[i]).collect(),
        labels: a.labels.iter().map(|&j| b.labels[j]).collect(),
        negative: a.negative ^ b.negative,
    }
}

fn image(g: &Generator, word: &[usize]) -> Vec<usize> {
    g.positions.iter().map(|&i| g.labels[word[i]]).collect()
}

#[test]
fn signed_maps_in_the_displayed_and_complete_cosets() {
    let one = element(0, 0, false);
    let mut ambient = Vec::new();
    for i in 0..S3.len() {
        for j in 0..S3.len() {
            ambient.extend([element(i, j, false), element(i, j, true)]);
        }
    }
    let swap = element(2, 0, true);
    let rotate = element(3, 0, false);
    let rename = element(0, 3, false);
    let cases = [
        vec![swap.clone()],
        vec![swap.clone(), rotate.clone()],
        vec![swap.clone(), rotate.clone(), rename.clone()],
        vec![
            swap,
            rotate,
            rename,
            element(0, 0, true),
            element(0, 2, false),
        ],
        vec![element(3, 4, true), element(1, 2, false)],
    ];
    for generators in cases {
        let group = closure(one.clone(), &generators, then);
        for input in [[2, 0, 1], [2, 1, 1], [0, 0, 0]] {
            let word = Word {
                input: &input,
                label_count: 3,
                generators: &generators,
            };
            let least = group.iter().map(|g| image(g, &input)).min().unwrap();
            let request = Request {
                node_budget: 1024,
                check: Some(Check::Complete { image_budget: 27 }),
            };
            let Outcome::Answer(answer) = word.solve(request).unwrap() else {
                panic!()
            };
            let view = answer.canon();
            assert_eq!(view.representative(), least);
            let all = view.transports().unwrap();
            for g in &ambient {
                let expected = group.contains(g) && image(g, &input) == least;
                assert_eq!(all.contains(g).unwrap(), expected, "{word:?} {g:?}");
            }

            // A proper subgroup can have a smaller support than the transport.
            // Every prefix of the displayed list gives a legal witness claim.
            let t = view.transporter();
            let fixers = view.stabiliser_generators();
            for len in 0..=fixers.len() {
                let prefix = &fixers[..len];
                let subgroup = closure(one.clone(), prefix, then);
                let coset: Vec<_> = subgroup.iter().map(|k| then(k, t)).collect();
                let plus = coset.iter().any(|g| !g.negative);
                let minus = coset.iter().any(|g| g.negative);
                let proposal = Submission {
                    representative: &least,
                    transporter: t,
                    generators: prefix,
                    order: Order::from(coset.len() as u64),
                    sign: match (plus, minus) {
                        (true, true) => Sign::Zero,
                        (true, false) => Sign::Positive,
                        (false, true) => Sign::Negative,
                        _ => unreachable!(),
                    },
                };
                let Outcome::Answer(witness) = word.check(&proposal, Check::Witnesses).unwrap()
                else {
                    panic!()
                };
                let subset = witness.transports().unwrap();
                for g in &ambient {
                    assert_eq!(
                        subset.contains(g).unwrap(),
                        coset.contains(g),
                        "{word:?} {prefix:?} {g:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn vertex_maps_act_before_the_chosen_transport() {
    // The centre is vertex 1 in the input and vertex 0 in the target.
    let source = Graph::new(vec![2; 3], &[(0, 1), (1, 2)]).unwrap();
    let target = Graph::new(vec![2; 3], &[(0, 1), (0, 2)]).unwrap();
    let proposal = Labelling {
        image: vec![1, 0, 2],
        generators: vec![vec![2, 1, 0]],
        order: Order::from(2),
    };
    let view = check_sparse(&source, &target, &proposal).unwrap();
    let fibre = view.transports().unwrap();
    for p in S3 {
        assert_eq!(fibre.contains(&p).unwrap(), p[1] == 0);
    }
}

#[test]
fn noncommuting_leg_maps_and_nullary_kernel() {
    let labels = [2, 0, 1];
    let wires = [0, 1, 2].map(|slot| Wire::External {
        port: Port::new(0, slot),
        label: labels[slot],
    });
    let kind = OpenKind {
        name: "A".into(),
        slots: vec![PortType::self_dual("x"); 3],
        slot_generators: vec![SlotGenerator {
            pushforward: vec![1, 0, 2],
            negative: true,
        }],
        exchange: Exchange::Distinct,
    };
    let ghost = OpenKind {
        name: "G".into(),
        slots: vec![],
        slot_generators: vec![],
        exchange: Exchange::Exchangeable { negative: true },
    };
    for factors in [&["A"][..], &["A", "G", "G"][..]] {
        let piece =
            OpenNetwork::new(vec![kind.clone(), ghost.clone()], factors, 3, &wires).unwrap();
        for boundary in [Boundary::Pinned, Boundary::Free] {
            let moves = piece.moves(boundary);
            let group = closure(Move::identity(piece.shape()), &moves, |a, b| {
                a.then(b).unwrap()
            });
            let image = |g: &Move| {
                let mut out = [0; 3];
                for (port, &label) in labels.iter().enumerate() {
                    out[g.ports().images()[port]] = 3 + g.legs().images()[label];
                }
                out
            };
            // All leg types coincide, so both modes minimise the literal mate word.
            let minimum = group.iter().map(image).min().unwrap();
            let solved = piece.analyse(boundary, 64).unwrap();
            let view = solved.canon();
            assert_eq!(view.representative().word(), minimum);
            let mut reaching = Vec::new();
            for g in &group {
                let hit = image(g) == minimum;
                assert_eq!(view.contains_transport(g), hit);
                if hit {
                    reaching.push(g);
                }
            }
            assert_eq!(
                view.stabiliser_order().to_u128(),
                Some(reaching.len() as u128)
            );
            for permutation in S3 {
                let legs = Permutation::new(permutation.to_vec()).unwrap();
                let has = |bit| {
                    reaching
                        .iter()
                        .any(|g| g.legs() == &legs && g.negative() == bit)
                };
                let expected = match (has(false), has(true)) {
                    (false, false) => None,
                    (false, true) => Some(Sign::Negative),
                    (true, false) => Some(Sign::Positive),
                    (true, true) => Some(Sign::Zero),
                };
                assert_eq!(view.coefficient().with_legs(&legs), expected);
            }
            assert_eq!(
                view.coefficient().with_legs(&Permutation::identity(2)),
                None
            );
        }
    }
}
