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
