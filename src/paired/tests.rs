use super::*;
use std::collections::HashMap;

fn for_each_permutation(values: &mut [usize], first: usize, f: &mut impl FnMut(&[usize])) {
    if first == values.len() {
        f(values);
        return;
    }
    for other in first..values.len() {
        values.swap(first, other);
        for_each_permutation(values, first + 1, f);
        values.swap(first, other);
    }
}

fn preserves_pairs(permutation: &[usize]) -> bool {
    let mut seen = vec![false; permutation.len()];
    for &port in permutation {
        let Some(entry) = seen.get_mut(port) else {
            return false;
        };
        if *entry {
            return false;
        }
        *entry = true;
    }
    permutation
        .chunks_exact(2)
        .all(|pair| pair[0] ^ 1 == pair[1])
}

fn left_parity(positions: &[usize]) -> bool {
    positions.iter().step_by(2).filter(|&&p| p % 2 == 1).count() % 2 == 1
}

fn assert_transports(input: &[usize], result: &CanonicalWiring) {
    let witness = result.transporter();
    assert!(preserves_pairs(&witness.positions));
    assert!(preserves_pairs(&witness.labels));
    let transported: Vec<_> = witness
        .positions
        .iter()
        .map(|&position| witness.labels[input[position]])
        .collect();
    assert_eq!(transported, result.wiring());
    assert_eq!(witness.negative, left_parity(&witness.positions));
    match result.sign() {
        Sign::Positive => assert!(!witness.negative),
        Sign::Negative => assert!(witness.negative),
        Sign::Zero => assert!(!result.signature().survives()),
    }
}

#[test]
fn exhaustive_wirings_through_four_pairs() {
    for pair_count in 0..=4 {
        let port_count = 2 * pair_count;
        let mut counts = HashMap::new();
        let mut input: Vec<_> = (0..port_count).collect();
        for_each_permutation(&mut input, 0, &mut |wiring| {
            let result = canonicalise(wiring).unwrap();
            assert_transports(wiring, &result);
            assert_eq!(result.wiring(), result.signature().representative());
            *counts.entry(result.signature().clone()).or_insert(0_u128) += 1;
        });

        for signature in signatures(pair_count).unwrap() {
            let representative = signature.representative();
            let result = canonicalise(&representative).unwrap();
            assert_eq!(result.signature(), &signature);
            assert_eq!(result.wiring(), representative);
            assert_eq!(result.sign() == Sign::Positive, signature.survives());
            let orbit_size = counts.remove(&signature).unwrap();
            assert_eq!(signature.orbit_size(), Some(orbit_size));
            assert_eq!(
                signature.exact_orbit_size().to_string(),
                orbit_size.to_string()
            );
            if let Some(reflection) = result.odd_stabiliser() {
                assert_eq!(result.sign(), Sign::Zero);
                assert!(preserves_pairs(&reflection.positions));
                assert!(preserves_pairs(&reflection.labels));
                assert!(left_parity(&reflection.positions));
                assert!(reflection.negative);
                let reflected: Vec<_> = reflection
                    .positions
                    .iter()
                    .map(|&position| reflection.labels[representative[position]])
                    .collect();
                assert_eq!(reflected, representative);
            } else {
                assert!(signature.survives());
            }

            let mut positive = 0;
            let mut negative = 0;
            // A left pullback determines the unique candidate right
            // pushforward that would fix the representative.
            for_each_permutation(&mut input, 0, &mut |p| {
                if preserves_pairs(p) {
                    let mut q = vec![0; port_count];
                    for (left, &source) in p.iter().enumerate() {
                        q[representative[source]] = representative[left];
                    }
                    if preserves_pairs(&q) {
                        if left_parity(p) {
                            negative += 1;
                        } else {
                            positive += 1;
                        }
                    }
                }
            });
            assert_eq!(signature.stabiliser_order(), Some(positive + negative));
            assert_eq!(
                signature.exact_stabiliser_order().to_string(),
                (positive + negative).to_string()
            );
            if signature.survives() {
                assert_eq!(negative, 0);
            } else {
                assert_eq!(positive, negative);
                assert!(negative > 0);
            }
        }
        assert!(counts.is_empty());
    }
}

#[test]
fn sign_depends_only_on_left_slot_exchanges_for_a_survivor() {
    let representative = Signature::new(vec![2, 2]).unwrap().representative();
    assert_eq!(representative, [0, 3, 2, 1, 4, 7, 6, 5]);

    let mut input = representative.clone();
    input.swap(0, 1);
    let result = canonicalise(&input).unwrap();
    assert_transports(&input, &result);
    assert_eq!(result.sign(), Sign::Negative);

    for label in &mut input {
        if *label < 2 {
            *label ^= 1;
        }
    }
    let result = canonicalise(&input).unwrap();
    assert_transports(&input, &result);
    assert_eq!(result.sign(), Sign::Negative);

    input.swap(0, 2);
    input.swap(1, 3);
    let result = canonicalise(&input).unwrap();
    assert_transports(&input, &result);
    assert_eq!(result.sign(), Sign::Negative);

    input.swap(4, 5);
    let result = canonicalise(&input).unwrap();
    assert_transports(&input, &result);
    assert_eq!(result.sign(), Sign::Positive);
}

#[test]
fn ten_pairs_and_checked_counts() {
    let classes: Vec<_> = signatures(10).unwrap().collect();
    assert_eq!(classes.len(), 42);
    assert!(
        classes
            .windows(2)
            .all(|pair| pair[0].parts() > pair[1].parts())
    );
    assert_eq!(classes.iter().filter(|class| class.survives()).count(), 7);
    let connected: Vec<_> = classes
        .iter()
        .filter(|class| class.parts().len() == 1)
        .collect();
    assert_eq!(connected.len(), 1);
    assert!(connected[0].survives());
    assert_eq!(connected[0].stabiliser_order(), Some(20));
    assert_eq!(
        classes
            .iter()
            .map(|class| class.orbit_size().unwrap())
            .sum::<u128>(),
        (1..=20).product()
    );
    assert_eq!(
        Signature::new(vec![4, 2, 2, 1, 1])
            .unwrap()
            .stabiliser_factors()
            .collect::<Vec<_>>(),
        [(4, 1), (2, 2), (1, 2)]
    );

    let double_edges = Signature::new(vec![1; 17]).unwrap();
    let side_order: u128 = (1..=17).map(|k| 2 * k).product();
    assert_eq!(side_order.checked_mul(side_order), None);
    assert_eq!(double_edges.orbit_size(), Some(side_order));
    assert_eq!(
        double_edges.exact_orbit_size().to_string(),
        side_order.to_string()
    );
    assert_eq!(
        Signature::new(vec![1; 100]).unwrap().stabiliser_order(),
        None
    );
    assert_eq!(Signature::new(vec![100]).unwrap().orbit_size(), None);
}

#[test]
fn exact_counts_beyond_u128() {
    // Decimal reference values from Python's math.factorial and math.prod.
    let connected = Signature::new(vec![20]).unwrap();
    assert_eq!(connected.orbit_size(), None);
    assert_eq!(
        connected.exact_orbit_size().to_string(),
        "162700567959650299089106484254841493258240000000"
    );

    let mut total = Order::zero();
    for signature in signatures(20).unwrap() {
        total += &signature.exact_orbit_size();
    }
    assert_eq!(
        total.to_string(),
        "815915283247897734345611269596115894272000000000"
    );

    let mut parts = vec![4, 3, 3, 2];
    parts.extend([1; 32]);
    let mixed = Signature::new(parts).unwrap();
    assert_eq!(mixed.stabiliser_order(), None);
    assert_eq!(mixed.orbit_size(), None);
    assert_eq!(
        mixed.exact_stabiliser_order().to_string(),
        "2603838733515239345406698742211577055805440000000"
    );
    assert_eq!(
        mixed.exact_orbit_size().to_string(),
        "839893518943785995370927464413862712152003678735329279740591240793934109081600000000000"
    );

    let largest_part = Signature::new(vec![usize::MAX / 2]).unwrap();
    assert_eq!(
        largest_part.exact_stabiliser_order().to_string(),
        (usize::MAX - 1).to_string()
    );
}

#[test]
fn rejects_malformed_inputs_and_handles_empty_partition() {
    assert_eq!(
        canonicalise(&[0]),
        Err(PairedError::OddPortCount { port_count: 1 })
    );
    assert_eq!(
        canonicalise(&[0, 2]),
        Err(PairedError::PortOutOfBounds {
            left_port: 1,
            right_port: 2,
            port_count: 2,
        })
    );
    assert_eq!(
        canonicalise(&[1, 1]),
        Err(PairedError::DuplicateRightPort {
            left_port: 1,
            right_port: 1
        })
    );
    assert_eq!(
        Signature::new(vec![2, 0]),
        Err(PairedError::InvalidPart { index: 1, part: 0 })
    );
    assert_eq!(
        Signature::new(vec![1, 2]),
        Err(PairedError::InvalidPart { index: 1, part: 2 })
    );
    assert_eq!(
        Signature::new(vec![usize::MAX]),
        Err(PairedError::PortCountOverflow)
    );
    assert_eq!(
        Signature::new(vec![usize::MAX / 2, 1]),
        Err(PairedError::PortCountOverflow)
    );
    assert!(matches!(
        signatures(usize::MAX),
        Err(PairedError::PortCountOverflow)
    ));

    let mut empty = signatures(0).unwrap();
    let result = canonicalise(&[]).unwrap();
    assert_transports(&[], &result);
    assert_eq!(empty.next().as_ref(), Some(result.signature()));
    assert_eq!(empty.next(), None);
    assert_eq!(empty.next(), None);
    assert_eq!(result.sign(), Sign::Positive);
    assert_eq!(result.signature().stabiliser_order(), Some(1));
    assert_eq!(result.signature().orbit_size(), Some(1));
}
