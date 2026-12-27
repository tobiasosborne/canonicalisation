use std::collections::HashSet;

use canonicalisation::analysis::{Analysis, AnalysisError, analyse};
use canonicalisation::group::Permutation;
use canonicalisation::{CanonicalisationError, Generator, Sign, canonicalise};

fn identity(position_count: usize, label_count: usize) -> Generator {
    Generator {
        negative: false,
        positions: (0..position_count).collect(),
        labels: (0..label_count).collect(),
    }
}

fn apply(word: &[usize], generator: &Generator) -> Vec<usize> {
    generator
        .positions
        .iter()
        .map(|&position| generator.labels[word[position]])
        .collect()
}

fn compose(first: &Generator, second: &Generator) -> Generator {
    Generator {
        negative: first.negative ^ second.negative,
        positions: second
            .positions
            .iter()
            .map(|&position| first.positions[position])
            .collect(),
        labels: first
            .labels
            .iter()
            .map(|&label| second.labels[label])
            .collect(),
    }
}

fn enumerate(unit: &Generator, generators: &[Generator]) -> Vec<Generator> {
    let mut group = vec![unit.clone()];
    let mut index = 0;
    while index < group.len() {
        for generator in generators {
            let successor = compose(&group[index], generator);
            if !group.contains(&successor) {
                group.push(successor);
            }
        }
        index += 1;
    }
    group
}

fn embed(element: &Generator) -> Permutation {
    let position_count = element.positions.len();
    let sign_point = position_count + element.labels.len();
    let images = (0..position_count)
        .map(|point| {
            element
                .positions
                .iter()
                .position(|&image| image == point)
                .unwrap()
        })
        .chain(element.labels.iter().map(|&label| position_count + label))
        .chain([sign_point, sign_point + 1]);
    let mut images: Vec<_> = images.collect();
    if element.negative {
        images.swap(sign_point, sign_point + 1);
    }
    Permutation::new(images).unwrap()
}

fn check_against_enumeration(input: &[usize], label_count: usize, gens: &[Generator]) -> Analysis {
    let unit = identity(input.len(), label_count);
    let group = enumerate(&unit, gens);
    let expected_stabiliser: Vec<_> = group
        .iter()
        .filter(|element| apply(input, element) == input)
        .collect();
    let expected_orbit: HashSet<_> = group.iter().map(|element| apply(input, element)).collect();
    let budget = group.len();
    let result = analyse(input, label_count, gens, budget).unwrap();

    assert_eq!(
        result.canonicalisation(),
        &canonicalise(input, label_count, gens, budget).unwrap()
    );
    assert_eq!(result.unsigned_orbit_len(), expected_orbit.len());
    assert_eq!(result.group_order_decimal(), group.len().to_string());
    assert_eq!(
        result.stabiliser_order_decimal(),
        expected_stabiliser.len().to_string()
    );
    assert_eq!(
        result.canonicalisation().sign() == Sign::Zero,
        expected_stabiliser.iter().any(|element| element.negative)
    );

    for (index, fixer) in result.stabiliser_generators().iter().enumerate() {
        assert_ne!(fixer, &unit);
        assert!(!result.stabiliser_generators()[..index].contains(fixer));
        assert!(expected_stabiliser.contains(&fixer));
    }
    let generated = enumerate(&unit, result.stabiliser_generators());
    assert_eq!(generated.len(), expected_stabiliser.len());
    for element in &group {
        let embedded = embed(element);
        let is_fixer = expected_stabiliser.contains(&element);
        assert!(result.group_chain().contains(&embedded));
        assert_eq!(result.stabiliser_chain().contains(&embedded), is_fixer);
        assert_eq!(generated.contains(element), is_fixer);
    }
    if let Some(odd) = result.odd_stabiliser() {
        assert!(odd.negative);
        assert!(expected_stabiliser.contains(&odd));
    }
    assert_eq!(
        result.odd_stabiliser().is_some(),
        result.canonicalisation().sign() == Sign::Zero
    );
    result
}

#[test]
fn signed_sunset_counts_the_full_stabiliser_for_every_endpoint_sign() {
    for left_negative in [false, true] {
        for right_negative in [false, true] {
            let unit = identity(3, 3);
            let generators = [
                Generator {
                    negative: left_negative,
                    positions: vec![1, 0, 2],
                    ..unit.clone()
                },
                Generator {
                    negative: left_negative,
                    positions: vec![0, 2, 1],
                    ..unit.clone()
                },
                Generator {
                    negative: right_negative,
                    labels: vec![1, 0, 2],
                    ..unit.clone()
                },
                Generator {
                    negative: right_negative,
                    labels: vec![0, 2, 1],
                    ..unit
                },
            ];
            let result = check_against_enumeration(&[0, 1, 2], 3, &generators);
            assert_eq!(result.group_order_decimal(), "36");
            assert_eq!(result.stabiliser_order_decimal(), "6");
            assert_eq!(result.unsigned_orbit_len(), 6);
            let has_odd = left_negative != right_negative;
            assert_eq!(result.odd_stabiliser().is_some(), has_odd);
            assert_eq!(
                result.canonicalisation().signed_orbit_len(),
                if has_odd { 12 } else { 6 }
            );
        }
    }
}

#[test]
fn nonfaithful_label_action_retains_its_kernel() {
    let generators = [
        Generator {
            labels: vec![0, 1, 3, 4, 2],
            ..identity(2, 5)
        },
        Generator {
            negative: true,
            labels: vec![1, 0, 2, 3, 4],
            ..identity(2, 5)
        },
    ];
    let result = check_against_enumeration(&[1, 0], 5, &generators);
    assert_eq!(result.group_order_decimal(), "6");
    assert_eq!(result.stabiliser_order_decimal(), "3");
    assert_eq!(result.unsigned_orbit_len(), 2);
    assert_eq!(result.canonicalisation().sign(), Sign::Negative);
}

#[test]
fn odd_identity_is_a_nonidentity_signed_fixer() {
    let odd = Generator {
        negative: true,
        ..identity(0, 0)
    };
    let result = check_against_enumeration(&[], 0, std::slice::from_ref(&odd));
    assert_eq!(result.odd_stabiliser(), Some(&odd));
    assert_eq!(result.stabiliser_generators(), &[odd]);
    assert_eq!(result.stabiliser_order_decimal(), "2");
    assert_eq!(result.canonicalisation().signed_orbit_len(), 2);
    assert_eq!(result.unsigned_orbit_len(), 1);
}

#[test]
fn noncommuting_simultaneous_position_and_label_moves_match_enumeration() {
    let generators = [
        Generator {
            negative: true,
            positions: vec![1, 2, 3, 0],
            labels: vec![1, 2, 3, 0, 4],
        },
        Generator {
            negative: true,
            positions: vec![1, 0, 2, 3],
            labels: vec![0, 2, 1, 3, 4],
        },
    ];
    assert_ne!(
        compose(&generators[0], &generators[1]),
        compose(&generators[1], &generators[0])
    );
    let input = [3, 0, 1, 1];
    let result = check_against_enumeration(&input, 5, &generators);
    let repeated = analyse(
        &input,
        5,
        &generators,
        result.canonicalisation().signed_orbit_len(),
    )
    .unwrap();
    assert_eq!(
        result.stabiliser_generators(),
        repeated.stabiliser_generators()
    );
}

#[test]
fn huge_group_with_one_orbit_word_uses_exact_orders() {
    let position_count = 35;
    let mut swap = identity(position_count, 1);
    swap.positions.swap(0, 1);
    let mut cycle = identity(position_count, 1);
    cycle.positions.rotate_left(1);
    let result = analyse(&[0; 35], 1, &[swap, cycle], 1).unwrap();
    assert_eq!(result.unsigned_orbit_len(), 1);
    assert_eq!(result.canonicalisation().signed_orbit_len(), 1);
    assert_eq!(
        result.group_order_decimal(),
        "10333147966386144929666651337523200000000"
    );
    assert_eq!(
        result.stabiliser_order_decimal(),
        result.group_order_decimal()
    );
}

#[test]
fn empty_generators_produce_trivial_chains() {
    let result = check_against_enumeration(&[1, 0], 3, &[]);
    assert_eq!(result.group_chain().degree(), 7);
    assert_eq!(result.stabiliser_chain().degree(), 7);
    assert!(result.stabiliser_generators().is_empty());
}

#[test]
fn empty_generators_need_no_dense_storage_for_an_enormous_alphabet() {
    let label_count = isize::MAX as usize / size_of::<usize>() / 2;
    let result = analyse(&[1], label_count, &[], 1).unwrap();
    assert_eq!(result.canonicalisation().word(), &[1]);
    assert_eq!(result.unsigned_orbit_len(), 1);
    assert_eq!(result.group_chain().degree(), label_count + 3);
    assert_eq!(result.stabiliser_chain().degree(), label_count + 3);
    assert_eq!(result.group_order_decimal(), "1");
    assert_eq!(result.stabiliser_order_decimal(), "1");
}

#[test]
fn invalid_actions_budget_failures_and_unsupported_degrees_return_errors() {
    let invalid = Generator {
        labels: vec![0, 0],
        ..identity(1, 2)
    };
    assert!(matches!(
        analyse(&[0], 2, &[invalid], 0),
        Err(AnalysisError::Canonicalisation(
            CanonicalisationError::DuplicatePermutationValue { .. }
        ))
    ));
    assert!(matches!(
        analyse(&[1], 1, &[], 0),
        Err(AnalysisError::Canonicalisation(
            CanonicalisationError::InputLabelOutOfBounds { .. }
        ))
    ));
    let odd = Generator {
        negative: true,
        ..identity(0, 0)
    };
    assert!(matches!(
        analyse(&[], 0, &[odd], 1),
        Err(AnalysisError::Canonicalisation(
            CanonicalisationError::StateBudgetExceeded { state_budget: 1 }
        ))
    ));
    for labels in [usize::MAX, isize::MAX as usize] {
        assert!(matches!(
            analyse(&[], labels, &[], 1),
            Err(AnalysisError::UnsupportedDegree { .. })
        ));
    }
}
