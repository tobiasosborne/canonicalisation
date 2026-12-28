use super::{CosetError, SearchStats, canonicalise};
use crate::analysis::AnalysisError;
use crate::{CanonicalisationError, Generator, PermutationDomain, Sign};

fn apply(generator: &Generator, word: &[usize]) -> Vec<usize> {
    generator
        .positions
        .iter()
        .map(|&position| generator.labels[word[position]])
        .collect()
}

#[test]
fn non_involutive_coupled_action_transports_with_its_actual_sign() {
    let input = [1, 2, 3, 0];
    let generator = Generator {
        negative: true,
        positions: vec![3, 0, 1, 2],
        labels: vec![0, 2, 1, 3],
    };
    let result = canonicalise(&input, 4, std::slice::from_ref(&generator), 5).unwrap();
    assert_eq!(result.word(), [0, 2, 1, 3]);
    assert_eq!(result.sign(), Sign::Negative);
    assert_eq!(result.transporter(), &generator);
    assert_eq!(apply(result.transporter(), &input), result.word());
    assert_eq!(result.group_chain().order_decimal(), "4");
    assert_eq!(result.stabiliser_chain().order_decimal(), "1");
    assert!(result.odd_stabiliser().is_none());
}

#[test]
fn a_fixed_word_collapses_the_root_and_keeps_invisible_actions() {
    let input = [0, 0];
    let generators = [
        Generator {
            negative: false,
            positions: vec![1, 0],
            labels: vec![0, 1, 2],
        },
        Generator {
            negative: true,
            positions: vec![0, 1],
            labels: vec![0, 2, 1],
        },
    ];
    let result = canonicalise(&input, 3, &generators, 1).unwrap();
    assert_eq!(result.word(), input);
    assert_eq!(result.sign(), Sign::Zero);
    assert_eq!(result.group_chain().order_decimal(), "4");
    assert_eq!(result.stabiliser_chain().order_decimal(), "4");
    let odd = result.odd_stabiliser().unwrap();
    assert!(odd.negative);
    assert_eq!(apply(odd, &input), input);
    assert_eq!(
        result.stats(),
        SearchStats {
            visited: 1,
            leaves: 1,
            ..SearchStats::default()
        }
    );
}

#[test]
fn memoising_equal_unsigned_images_keeps_an_odd_fixer() {
    let input = [1, 0];
    let generators = [
        Generator {
            negative: true,
            positions: vec![1, 0],
            labels: vec![0, 1],
        },
        Generator {
            negative: false,
            positions: vec![0, 1],
            labels: vec![1, 0],
        },
    ];
    let result = canonicalise(&input, 2, &generators, 7).unwrap();
    assert_eq!(result.word(), [0, 1]);
    assert_eq!(result.sign(), Sign::Zero);
    assert_eq!(apply(result.transporter(), &input), result.word());
    assert_eq!(result.group_chain().order_decimal(), "4");
    assert_eq!(result.stabiliser_chain().order_decimal(), "2");
    let odd = result.odd_stabiliser().unwrap();
    assert!(odd.negative);
    assert_eq!(odd.positions, [1, 0]);
    assert_eq!(odd.labels, [1, 0]);
    assert_eq!(apply(odd, &input), input);
    assert_eq!(
        result.stats(),
        SearchStats {
            visited: 7,
            expanded: 3,
            pruned: 2,
            reused: 1,
            leaves: 1,
        }
    );
    assert!(matches!(
        canonicalise(&input, 2, &generators, 6),
        Err(CosetError::NodeBudgetExceeded { node_budget: 6 })
    ));
}

#[test]
fn repeated_labels_can_reuse_a_coset_before_its_leaf() {
    let input = [0, 0, 1];
    let generators = [
        Generator {
            negative: true,
            positions: vec![1, 0, 2],
            labels: vec![0, 1],
        },
        Generator {
            negative: true,
            positions: vec![0, 2, 1],
            labels: vec![0, 1],
        },
        Generator {
            negative: false,
            positions: vec![0, 1, 2],
            labels: vec![1, 0],
        },
    ];
    let result = canonicalise(&input, 2, &generators, 20).unwrap();
    assert_eq!(result.word(), input);
    assert_eq!(result.sign(), Sign::Zero);
    assert_eq!(result.group_chain().order_decimal(), "12");
    assert_eq!(result.stabiliser_chain().order_decimal(), "2");
    assert!(result.stats().reused > 0);
    for fixer in result.stabiliser_generators() {
        assert_eq!(apply(fixer, &input), input);
    }
}

#[test]
fn the_empty_action_and_validation_obey_the_root_budget() {
    let result = canonicalise(&[], 3, &[], 1).unwrap();
    assert_eq!(result.word(), []);
    assert_eq!(result.transporter().labels, [0, 1, 2]);
    assert_eq!(result.sign(), Sign::Positive);
    assert_eq!(result.stats().visited, 1);
    assert!(matches!(
        canonicalise(&[], 0, &[], 0),
        Err(CosetError::NodeBudgetExceeded { node_budget: 0 })
    ));
    assert!(matches!(
        canonicalise(&[], usize::MAX, &[], 1),
        Err(CosetError::Analysis(AnalysisError::UnsupportedDegree {
            position_count: 0,
            label_count: usize::MAX,
        }))
    ));

    let malformed = Generator {
        negative: false,
        positions: vec![],
        labels: vec![],
    };
    assert!(matches!(
        canonicalise(&[], usize::MAX, &[malformed], 0),
        Err(CosetError::InvalidAction(
            CanonicalisationError::InvalidPermutationLength {
                domain: PermutationDomain::Labels,
                actual: 0,
                ..
            }
        ))
    ));
}
