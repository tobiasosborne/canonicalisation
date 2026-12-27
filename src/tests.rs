use std::collections::BTreeSet;

use super::{
    Canonicalisation, CanonicalisationError, DiscoveryEdge, Generator, PermutationDomain, Sign,
    canonicalise,
};

fn generator(negative: bool, positions: &[usize], labels: &[usize]) -> Generator {
    Generator {
        negative,
        positions: positions.to_vec(),
        labels: labels.to_vec(),
    }
}

#[test]
fn rejects_input_labels_outside_the_alphabet() {
    assert_eq!(
        canonicalise(&[0, 3], 3, &[], 0),
        Err(CanonicalisationError::InputLabelOutOfBounds {
            position: 1,
            label: 3,
            label_count: 3,
        })
    );
    assert_eq!(
        canonicalise(&[0], 0, &[], 1),
        Err(CanonicalisationError::InputLabelOutOfBounds {
            position: 0,
            label: 0,
            label_count: 0,
        })
    );
}

#[test]
fn validates_length_range_and_bijection_of_both_permutations() {
    let identity = [0, 1];
    for domain in [PermutationDomain::Positions, PermutationDomain::Labels] {
        let valid = generator(false, &identity, &identity);
        let check = |invalid: &[usize]| {
            let invalid_generator = match domain {
                PermutationDomain::Positions => generator(false, invalid, &identity),
                PermutationDomain::Labels => generator(false, &identity, invalid),
            };
            canonicalise(&identity, 2, &[valid.clone(), invalid_generator], 1)
        };

        assert_eq!(
            check(&[0]),
            Err(CanonicalisationError::InvalidPermutationLength {
                generator: 1,
                domain,
                expected: 2,
                actual: 1,
            })
        );
        assert_eq!(
            check(&[0, usize::MAX]),
            Err(CanonicalisationError::PermutationValueOutOfBounds {
                generator: 1,
                domain,
                index: 1,
                value: usize::MAX,
                bound: 2,
            })
        );
        assert_eq!(
            check(&[1, 1]),
            Err(CanonicalisationError::DuplicatePermutationValue {
                generator: 1,
                domain,
                index: 1,
                value: 1,
            })
        );
    }
}

#[test]
fn handles_empty_and_trivial_actions() {
    for (input, label_count) in [(&[][..], 0), (&[2, 1][..], 3)] {
        let result = canonicalise(input, label_count, &[], 1).unwrap();
        assert_eq!(result.word(), input);
        assert_eq!(result.sign(), Sign::Positive);
        assert!(result.transporter().is_empty());
        assert_eq!(result.opposite_transporter(), None);
        assert_eq!(result.signed_orbit_len(), 1);
        assert!(result.discovery_edges().is_empty());
    }

    let result = canonicalise(&[], 0, &[generator(true, &[], &[])], 2).unwrap();
    assert_eq!(result.word(), &[]);
    assert_eq!(result.sign(), Sign::Zero);
    assert!(result.transporter().is_empty());
    assert_eq!(result.opposite_transporter(), Some(vec![0]));
    assert_eq!(result.signed_orbit_len(), 2);
}

#[test]
fn counts_the_root_and_both_signs_against_the_budget() {
    assert_eq!(
        canonicalise(&[], 0, &[], 0),
        Err(CanonicalisationError::StateBudgetExceeded { state_budget: 0 })
    );

    let duplicate = generator(false, &[0], &[0]);
    let flip = generator(true, &[0], &[0]);
    assert_eq!(
        canonicalise(&[0], 1, &[duplicate.clone(), flip.clone()], 1),
        Err(CanonicalisationError::StateBudgetExceeded { state_budget: 1 })
    );
    let result = canonicalise(&[0], 1, &[duplicate, flip], 2).unwrap();
    assert_eq!(result.signed_orbit_len(), 2);
    assert_eq!(result.opposite_transporter(), Some(vec![1]));
}

#[test]
fn applies_position_pullback_and_label_pushforward_in_the_same_step() {
    let cycle = generator(false, &[1, 2, 0], &[1, 2, 0]);
    let result = canonicalise(&[2, 2, 0], 3, &[cycle], 3).unwrap();
    assert_eq!(result.word(), &[0, 1, 0]);
    assert_eq!(result.sign(), Sign::Positive);
    assert_eq!(result.transporter(), vec![0]);
    assert_eq!(result.signed_orbit_len(), 3);
}

#[test]
fn reports_a_negative_only_minimum() {
    let swap = generator(true, &[1, 0], &[0, 1]);
    let result = canonicalise(&[1, 0], 2, &[swap], 2).unwrap();
    assert_eq!(result.word(), &[0, 1]);
    assert_eq!(result.sign(), Sign::Negative);
    assert_eq!(result.transporter(), vec![0]);
    assert_eq!(result.opposite_transporter(), None);
}

#[test]
fn keeps_fifo_discovery_edges_and_lists_the_positive_path_first_for_zero() {
    let swap = generator(true, &[1, 0], &[0, 1]);
    let flip = generator(true, &[0, 1], &[0, 1]);
    let result = canonicalise(&[1, 0], 2, &[swap, flip], 4).unwrap();
    assert_eq!(result.word(), &[0, 1]);
    assert_eq!(result.sign(), Sign::Zero);
    assert_eq!(result.transporter(), vec![0, 1]);
    assert_eq!(result.opposite_transporter(), Some(vec![0]));
    assert_eq!(
        result.discovery_edges(),
        &[
            DiscoveryEdge {
                parent: 0,
                generator: 0,
            },
            DiscoveryEdge {
                parent: 0,
                generator: 1,
            },
            DiscoveryEdge {
                parent: 1,
                generator: 1,
            },
        ]
    );
}

#[test]
fn sunset_signed_orbits_match_the_explicit_permutations() {
    let identity = [0, 1, 2];
    let first = [1, 0, 2];
    let second = [0, 2, 1];
    let permutations = [
        (identity, false),
        ([0, 2, 1], true),
        ([1, 0, 2], true),
        ([1, 2, 0], false),
        ([2, 0, 1], false),
        ([2, 1, 0], true),
    ];

    for position_negative in [false, true] {
        for label_negative in [false, true] {
            let generators = [
                generator(position_negative, &first, &identity),
                generator(position_negative, &second, &identity),
                generator(label_negative, &identity, &first),
                generator(label_negative, &identity, &second),
            ];
            let zero = position_negative != label_negative;
            let budget = if zero { 12 } else { 6 };
            let result = canonicalise(&identity, 3, &generators, budget).unwrap();
            assert_eq!(result.word(), &identity);
            assert_eq!(
                result.sign(),
                if zero { Sign::Zero } else { Sign::Positive }
            );
            assert_eq!(result.signed_orbit_len(), budget);
            assert!(result.transporter().is_empty());
            assert_eq!(result.opposite_transporter(), zero.then(|| vec![0, 2]));

            let mut expected = BTreeSet::new();
            for (word, odd) in permutations {
                expected.insert((word.to_vec(), position_negative && label_negative && odd));
                if zero {
                    expected.insert((word.to_vec(), true));
                }
            }
            assert_eq!(
                replay_certificate(&identity, &generators, &result),
                expected
            );

            let too_small = budget - 1;
            assert_eq!(
                canonicalise(&identity, 3, &generators, too_small),
                Err(CanonicalisationError::StateBudgetExceeded {
                    state_budget: too_small,
                })
            );
        }
    }
}

type State = (Vec<usize>, bool);

fn replay_certificate(
    input: &[usize],
    generators: &[Generator],
    result: &Canonicalisation,
) -> BTreeSet<State> {
    let root = (input.to_vec(), false);
    let mut states = vec![root.clone()];
    let mut distinct = BTreeSet::from([root.clone()]);
    for edge in result.discovery_edges() {
        let next = replay_step(&states[edge.parent], &generators[edge.generator]);
        assert!(distinct.insert(next.clone()));
        states.push(next);
    }
    for state in &states {
        for generator in generators {
            assert!(distinct.contains(&replay_step(state, generator)));
        }
    }

    let replay_path = |path: Vec<usize>| {
        path.into_iter().fold(root.clone(), |state, index| {
            replay_step(&state, &generators[index])
        })
    };
    assert_eq!(
        replay_path(result.transporter()),
        (result.word().to_vec(), result.sign() == Sign::Negative)
    );
    if let Some(path) = result.opposite_transporter() {
        assert_eq!(replay_path(path), (result.word().to_vec(), true));
    }
    distinct
}

fn replay_step((word, negative): &State, generator: &Generator) -> State {
    let mut next = vec![0; word.len()];
    for (source, &label) in word.iter().enumerate() {
        let destination = generator
            .positions
            .iter()
            .position(|&i| i == source)
            .unwrap();
        next[destination] = generator.labels[label];
    }
    (next, *negative != generator.negative)
}

#[test]
fn odd_cycle_requires_a_second_lap_even_when_the_word_returns() {
    // Words repeat after three applications. Signed states repeat after six.
    let rotate = generator(true, &[1, 2, 0], &[0, 1, 2]);
    let input = [2, 0, 1];
    let steps = [rotate];
    let answer = canonicalise(&input, 3, &steps, 6).unwrap();
    assert_eq!(answer.signed_orbit_len(), 6);
    assert_eq!(answer.sign(), Sign::Zero);
    assert_eq!(answer.word(), [0, 1, 2]);
    assert_eq!(answer.transporter(), [0, 0, 0, 0]);
    assert_eq!(answer.opposite_transporter(), Some(vec![0]));
    assert_eq!(replay_certificate(&input, &steps, &answer).len(), 6);
    assert!(matches!(
        canonicalise(&input, 3, &steps, 5),
        Err(CanonicalisationError::StateBudgetExceeded { .. })
    ));
}

#[test]
fn fixed_word_can_require_both_a_position_and_a_label_permutation() {
    let identity = [0, 1, 2];
    let negative = generator(true, &[1, 2, 0], &[2, 0, 1]);
    let steps = [
        generator(false, &identity, &identity),
        negative.clone(),
        negative,
    ];
    let answer = canonicalise(&identity, 3, &steps, 2).unwrap();
    assert_eq!(answer.opposite_transporter(), Some(vec![1]));
    assert_eq!(answer.sign(), Sign::Zero);
    assert_eq!(replay_certificate(&identity, &steps, &answer).len(), 2);
    assert!(matches!(
        canonicalise(&identity, 3, &steps, 1),
        Err(CanonicalisationError::StateBudgetExceeded { .. })
    ));
}
