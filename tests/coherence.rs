//! Cross-check special-purpose normal forms against the general group action.
//! Only the orbit, transporter and automorphism claims are shared. The two
//! engines deliberately order representatives differently.

use canonicalisation::group::{Permutation, StabilizerChain};
use canonicalisation::network::{Exchange, FactorKind, Network, Port, SlotGenerator, Wire};
use canonicalisation::{Generator, Sign, coset, quartic};
use std::collections::{BTreeMap, BTreeSet};

fn network(mates: &[usize]) -> Network {
    let v = FactorKind {
        name: "v".to_owned(),
        arity: 4,
        slot_generators: (1..4)
            .map(|j| {
                let mut pushforward = vec![0, 1, 2, 3];
                pushforward.swap(j - 1, j);
                SlotGenerator {
                    pushforward,
                    negative: false,
                }
            })
            .collect(),
        exchange: Exchange::Exchangeable { negative: false },
    };
    let port = |i| Port::new(i / 4, i % 4);
    let wires: Vec<_> = mates
        .iter()
        .enumerate()
        .filter(|&(i, &j)| i < j)
        .map(|(i, &j)| Wire::Internal(port(i), port(j)))
        .collect();
    Network::new(vec![v], &vec!["v"; mates.len() / 4], 0, &wires).unwrap()
}

fn label(p: Vec<usize>) -> Generator {
    let g = Permutation::new(p.clone()).unwrap();
    Generator {
        positions: g.inverse().images().to_vec(),
        labels: p,
        negative: false,
    }
}

fn relabel(input: &[usize], g: &Generator) -> Vec<usize> {
    g.positions.iter().map(|&i| g.labels[input[i]]).collect()
}

#[test]
fn quartic_networks_have_the_same_transports_and_flag_groups() {
    for n in 0..=3 {
        let mut words = BTreeSet::new();
        quartic::visit(n, |graph| {
            let mates = graph.mates();
            let input = network(&mates).compile();
            assert_eq!(input.word, mates);
            let generic =
                coset::canonicalise(&input.word, input.label_count, &input.generators, 100_000)
                    .unwrap();
            assert_eq!(generic.sign(), Sign::Positive);
            assert!(words.insert(generic.word().to_vec()));
            let group = generic.stabiliser_chain();
            let automorphisms = generic.transporters_to(&generic).unwrap().unwrap();
            let generators = graph
                .flag_generators()
                .into_iter()
                .map(|g| {
                    assert!(automorphisms.contains(&label(g.clone())).unwrap());
                    Permutation::new(g).unwrap()
                })
                .collect::<Vec<_>>();
            let flags = StabilizerChain::build(mates.len(), &generators).unwrap();
            assert_eq!(flags.order_decimal(), graph.flag_order().to_string());
            assert_eq!(flags.order_decimal(), group.order_decimal());
            for g in generic.stabiliser_generators() {
                assert!(flags.contains(&Permutation::new(g.labels.clone()).unwrap()));
            }

            // Rotate the slots and reverse the vertices. A labelling returned
            // by the graph engine must be in the general transporter coset.
            let p = label(
                (0..4 * n)
                    .map(|i| 4 * (n - 1 - i / 4) + (i + 1) % 4)
                    .collect(),
            );
            let changed = relabel(&mates, &p);
            let (topology, transport) = quartic::canonicalise(&changed).unwrap();
            assert_eq!(topology.mates(), mates);
            let other =
                coset::canonicalise(&changed, input.label_count, &input.generators, 100_000)
                    .unwrap();
            let back = other.transporters_to(&generic).unwrap().unwrap();
            assert!(back.contains(&label(transport)).unwrap());
            assert_eq!(relabel(&changed, back.witness()), mates);
            assert_eq!(back.sign(), Sign::Positive);
        })
        .unwrap();
    }
}

// Exhaust the actual labelled flags, independently of the row generator.
fn pair(mates: &mut [usize], visit: &mut impl FnMut(&[usize])) {
    let Some(i) = mates.iter().position(|&x| x == usize::MAX) else {
        visit(mates);
        return;
    };
    for j in i + 1..mates.len() {
        if mates[j] == usize::MAX {
            mates[i] = j;
            mates[j] = i;
            pair(mates, visit);
            mates[j] = usize::MAX;
            mates[i] = usize::MAX;
        }
    }
}

#[test]
fn every_small_mate_word_has_one_class_with_the_predicted_size() {
    for n in 0..=3 {
        let mut actual = BTreeMap::<Vec<usize>, u128>::new();
        pair(&mut vec![usize::MAX; 4 * n], &mut |input| {
            let (g, p) = quartic::canonicalise(input).unwrap();
            let mates = g.mates();
            assert_eq!(relabel(input, &label(p)), mates);
            *actual.entry(mates).or_default() += 1;
        });
        quartic::visit(n, |g| {
            assert_eq!(actual.remove(&g.mates()), Some(g.orbit_size()));
        })
        .unwrap();
        assert!(actual.is_empty());
    }
}

#[test]
fn pointed_internal_homs_are_the_full_transporter_sets_in_written_order() {
    use canonicalisation::pointed::{Basis, Group, Phase};

    // S3 on three binary slots. Some stabilisers are noncommutative, the
    // action on a repeated word can be trivial, and some Hom spaces vanish.
    let perms = [
        [0, 1, 2],
        [1, 0, 2],
        [0, 2, 1],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ];
    let moves: Vec<_> = perms
        .iter()
        .map(|p| Generator {
            positions: p.to_vec(),
            labels: vec![0, 1],
            negative: false,
        })
        .collect();
    let group = Group::new(
        perms
            .iter()
            .map(|p| {
                perms
                    .iter()
                    .map(|q| {
                        let pq = q.map(|i| p[i]);
                        perms.iter().position(|v| *v == pq).unwrap()
                    })
                    .collect()
            })
            .collect(),
    )
    .unwrap();
    let words: Vec<_> = (0usize..8)
        .map(|k| [k & 1, (k >> 1) & 1, (k >> 2) & 1])
        .collect();
    let action = group
        .action(
            words
                .iter()
                .map(|x| {
                    moves
                        .iter()
                        .map(|p| {
                            let y = relabel(x, p);
                            words.iter().position(|w| y == w).unwrap()
                        })
                        .collect()
                })
                .collect(),
        )
        .unwrap();
    let module = action
        .module(&group.untwisted().unwrap(), vec![Phase::ZERO; 8 * 6 * 6])
        .unwrap();
    let forms: Vec<_> = words
        .iter()
        .map(|x| coset::canonicalise(x, 2, &moves[1..3], 32).unwrap())
        .collect();
    for (x, src) in forms.iter().enumerate() {
        for (y, dst) in forms.iter().enumerate() {
            let basis = action.internal_hom(x, y).unwrap();
            let Some(arrows) = src.transporters_to(dst).unwrap() else {
                assert!(basis.is_empty());
                continue;
            };
            assert_eq!(basis.len().to_string(), arrows.order_decimal());
            for g in basis {
                assert!(arrows.contains(&moves[g]).unwrap());
                for h in 0..group.order() {
                    let (product, coefficient) = module
                        .compose(
                            Basis {
                                source: x,
                                degree: g,
                            },
                            Basis {
                                source: y,
                                degree: h,
                            },
                        )
                        .unwrap();
                    let z = action.target(y, h).unwrap();
                    assert_eq!(coefficient, Phase::ZERO);
                    assert_eq!(product.source, x);
                    assert!(
                        src.transporters_to(&forms[z])
                            .unwrap()
                            .unwrap()
                            .contains(&moves[product.degree])
                            .unwrap()
                    );
                }
            }
        }
    }
}

#[test]
fn a_projective_minus_distinguishes_products_with_the_same_positive_stabiliser() {
    use canonicalisation::pointed::{Certificate, Group, Phase};
    // The full Klein four group stabilises aabb. The two independent
    // exchanges commute on positions. Their lifts need not commute.
    let moves = (0..4)
        .map(|g| Generator {
            positions: (0..4).map(|i| i ^ ((g >> (i / 2)) & 1)).collect(),
            labels: vec![0, 1],
            negative: false,
        })
        .collect::<Vec<_>>();
    let form = coset::canonicalise(&[0, 0, 1, 1], 2, &moves[1..3], 16).unwrap();
    let end = form.transporters_to(&form).unwrap().unwrap();
    assert_eq!(end.sign(), Sign::Positive);
    assert_eq!(end.order_decimal(), "4");
    let group = Group::new((0..4).map(|g| (0..4).map(|h| g ^ h).collect()).collect()).unwrap();
    let ordinary = group.projective(vec![Phase::ZERO; 16]).unwrap();
    let twisted = group
        .projective(
            (0..16)
                .map(|i| {
                    if (i / 4) & 1 == 1 && (i % 4) & 2 == 2 {
                        Phase::HALF
                    } else {
                        Phase::ZERO
                    }
                })
                .collect(),
        )
        .unwrap();
    for model in [&ordinary, &twisted] {
        let basis = model.action().internal_hom(0, 0).unwrap();
        assert_eq!(basis.len().to_string(), end.order_decimal());
        for g in basis {
            assert!(end.contains(&moves[g]).unwrap());
        }
    }
    assert_eq!(ordinary.commutator(0, 1, 2).unwrap(), Phase::ZERO);
    assert_eq!(twisted.commutator(0, 1, 2).unwrap(), Phase::HALF);
    let proof = ordinary.compare(&twisted).unwrap();
    assert!(matches!(proof, Certificate::Obstruction(_)));
    assert!(ordinary.verify(&twisted, &proof).unwrap());
    assert!(!ordinary.verify(&ordinary, &proof).unwrap());
}
