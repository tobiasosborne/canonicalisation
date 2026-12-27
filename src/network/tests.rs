use super::*;
use crate::Sign;

const DISTINCT: Exchange = Exchange::Distinct;
const SYMMETRIC: Exchange = Exchange::Exchangeable { negative: false };
const ODD: Exchange = Exchange::Exchangeable { negative: true };

fn kind(name: &str, arity: usize, exchange: Exchange) -> FactorKind {
    FactorKind {
        name: name.into(),
        arity,
        slot_generators: Vec::new(),
        exchange,
    }
}

fn slots(pushforward: &[usize], negative: bool) -> SlotGenerator {
    SlotGenerator {
        pushforward: pushforward.to_vec(),
        negative,
    }
}

fn external(factor: usize, slot: usize, label: usize) -> Wire {
    Wire::External {
        port: Port::new(factor, slot),
        label,
    }
}

fn wire(left: (usize, usize), right: (usize, usize)) -> Wire {
    Wire::Internal(Port::new(left.0, left.1), Port::new(right.0, right.1))
}

fn replay(action: &CompiledNetwork, path: &[usize]) -> (Vec<usize>, bool) {
    let mut word = action.word.clone();
    let mut negative = false;
    for &index in path {
        let generator = &action.generators[index];
        word = generator
            .positions
            .iter()
            .map(|&position| generator.labels[word[position]])
            .collect();
        negative ^= generator.negative;
    }
    (word, negative)
}

#[test]
fn scalar_sunset_has_192_states() {
    let mut vertex = kind("phi4", 4, SYMMETRIC);
    vertex.slot_generators = vec![
        slots(&[1, 0, 2, 3], false),
        slots(&[0, 2, 1, 3], false),
        slots(&[0, 1, 3, 2], false),
    ];
    let network = Network::new(
        vec![vertex],
        &["phi4", "phi4"],
        2,
        &[
            external(0, 0, 1),
            external(1, 2, 0),
            wire((0, 1), (1, 3)),
            wire((0, 2), (1, 0)),
            wire((0, 3), (1, 1)),
        ],
    )
    .unwrap();
    let action = network.compile();
    assert_eq!(action.word, [9, 7, 4, 5, 2, 3, 8, 1]);
    assert_eq!(action.label_count, 10);
    assert_eq!(action.generators.len(), 7);
    let result = action.canonicalise(192).unwrap();
    assert_eq!(result.word(), [4, 5, 6, 8, 0, 1, 2, 9]);
    assert_eq!(result.sign(), Sign::Positive);
    assert_eq!(result.signed_orbit_len(), 192);
    assert_eq!(
        replay(&action, &result.transporter()),
        (result.word().to_vec(), false)
    );
    assert_eq!(result.opposite_transporter(), None);
    assert_eq!(
        action.canonicalise(191),
        Err(CanonicalisationError::StateBudgetExceeded { state_budget: 191 })
    );
}

#[test]
fn antisymmetric_contraction_with_identical_vectors_cancels() {
    let mut tensor = kind("A", 2, DISTINCT);
    tensor.slot_generators.push(slots(&[1, 0], true));
    let action = Network::new(
        vec![kind("v", 1, SYMMETRIC), tensor],
        &["v", "A", "v"],
        0,
        &[wire((1, 0), (0, 0)), wire((1, 1), (2, 0))],
    )
    .unwrap()
    .compile();
    let result = action.canonicalise(4).unwrap();
    assert_eq!(result.word(), [2, 3, 0, 1]);
    assert_eq!(result.sign(), Sign::Zero);
    assert_eq!(result.signed_orbit_len(), 4);
    assert_eq!(
        replay(&action, &result.transporter()),
        (result.word().to_vec(), false)
    );
    assert_eq!(
        replay(&action, &result.opposite_transporter().unwrap()),
        (result.word().to_vec(), true)
    );
}

#[test]
fn contracting_two_distinct_antisymmetric_factors_survives() {
    let mut left = kind("A", 2, DISTINCT);
    left.slot_generators.push(slots(&[1, 0], true));
    let mut right = left.clone();
    right.name = "B".into();
    let action = Network::new(
        vec![left, right],
        &["A", "B"],
        0,
        &[wire((0, 0), (1, 1)), wire((0, 1), (1, 0))],
    )
    .unwrap()
    .compile();
    let result = action.canonicalise(2).unwrap();
    assert_eq!(result.word(), [2, 3, 0, 1]);
    assert_eq!(result.sign(), Sign::Negative);
    assert_eq!(result.signed_orbit_len(), 2);
    assert_eq!(
        replay(&action, &result.transporter()),
        (result.word().to_vec(), true)
    );
}

#[test]
fn tadpole_loop_preserves_both_ends_and_detects_an_odd_flip() {
    for (negative, sign, orbit_len) in [(false, Sign::Positive, 1), (true, Sign::Zero, 2)] {
        let mut vertex = kind("T", 3, DISTINCT);
        vertex.slot_generators.push(slots(&[1, 0, 2], negative));
        let action = Network::new(
            vec![vertex],
            &["T"],
            1,
            &[wire((0, 0), (0, 1)), external(0, 2, 0)],
        )
        .unwrap()
        .compile();
        let result = action.canonicalise(orbit_len).unwrap();
        assert_eq!(result.word(), [1, 0, 3]);
        assert_eq!(result.sign(), sign);
        assert_eq!(result.signed_orbit_len(), orbit_len);
    }
}

#[test]
fn cyclic_local_pushforward_keeps_external_labels_pinned() {
    let mut cycle = kind("C", 3, DISTINCT);
    cycle.slot_generators.push(slots(&[1, 2, 0], false));
    let action = Network::new(
        vec![cycle, kind("v", 1, DISTINCT)],
        &["C", "v"],
        2,
        &[external(0, 0, 1), external(0, 1, 0), wire((0, 2), (1, 0))],
    )
    .unwrap()
    .compile();
    assert_eq!(action.generators[0].positions, [2, 0, 1, 3]);
    assert_eq!(action.generators[0].labels, [1, 2, 0, 3, 4, 5]);
    let result = action.canonicalise(3).unwrap();
    assert_eq!(result.word(), [3, 5, 4, 0]);
    assert_eq!(result.transporter(), [0]);
    assert_eq!(result.sign(), Sign::Positive);
    assert_eq!(result.signed_orbit_len(), 3);
}

#[test]
fn repeated_factors_respect_the_declared_exchange_rule() {
    for (exchange, expected, sign, orbit_len, generator_count) in [
        (DISTINCT, [5, 3, 4], Sign::Positive, 1, 0),
        (SYMMETRIC, [3, 4, 5], Sign::Positive, 6, 2),
        (ODD, [3, 4, 5], Sign::Positive, 6, 2),
    ] {
        let action = Network::new(
            vec![kind("v", 1, exchange)],
            &["v", "v", "v"],
            3,
            &[external(0, 0, 2), external(1, 0, 0), external(2, 0, 1)],
        )
        .unwrap()
        .compile();
        assert_eq!(action.generators.len(), generator_count);
        let result = action.canonicalise(orbit_len).unwrap();
        assert_eq!(result.word(), expected);
        assert_eq!(result.sign(), sign);
        assert_eq!(result.signed_orbit_len(), orbit_len);
    }

    let action = Network::new(
        vec![kind("v", 1, ODD)],
        &["v", "v"],
        2,
        &[external(0, 0, 1), external(1, 0, 0)],
    )
    .unwrap()
    .compile();
    let result = action.canonicalise(2).unwrap();
    assert_eq!(result.word(), [2, 3]);
    assert_eq!(result.sign(), Sign::Negative);
}

#[test]
fn kind_order_is_stable_and_nullary_factors_own_no_port() {
    let a = kind("A", 2, DISTINCT);
    let n = kind("N", 0, DISTINCT);
    let z = kind("Z", 1, DISTINCT);
    let left = Network::new(
        vec![z.clone(), n.clone(), a.clone()],
        &["Z", "N", "A"],
        1,
        &[wire((0, 0), (2, 0)), external(2, 1, 0)],
    )
    .unwrap();
    let right = Network::new(
        vec![a, z, n],
        &["A", "Z", "N"],
        1,
        &[external(0, 1, 0), wire((0, 0), (1, 0))],
    )
    .unwrap();
    assert_eq!(left.compile(), right.compile());
    assert_eq!(left.compile().word, [2, 3, 0]);
    for (index, port) in [Port::new(2, 0), Port::new(2, 1), Port::new(0, 0)]
        .into_iter()
        .enumerate()
    {
        assert_eq!(left.port_index(port), Some(index));
        assert_eq!(left.port_at(index), Some(port));
    }
    assert_eq!(left.port_at(3), None);
    assert_eq!(left.port_index(Port::new(1, 0)), None);
}

#[test]
fn empty_and_nullary_matchings_keep_odd_identities() {
    let empty = Network::new(vec![], &[], 0, &[]).unwrap().compile();
    let result = empty.canonicalise(1).unwrap();
    assert!(result.word().is_empty());
    assert_eq!(result.sign(), Sign::Positive);
    assert_eq!(result.signed_orbit_len(), 1);

    let mut nullary = kind("N", 0, DISTINCT);
    nullary.slot_generators.push(slots(&[], true));
    for (kind, factors) in [
        (nullary, &(["N"])[..]),
        (kind("N", 0, ODD), &(["N", "N"])[..]),
    ] {
        let action = Network::new(vec![kind], factors, 0, &[]).unwrap().compile();
        assert_eq!(action.label_count, 0);
        assert_eq!(action.generators.len(), 1);
        let result = action.canonicalise(2).unwrap();
        assert!(result.word().is_empty());
        assert_eq!(result.sign(), Sign::Zero);
        assert_eq!(result.signed_orbit_len(), 2);
        assert_eq!(result.opposite_transporter(), Some(vec![0]));
    }
}

#[test]
fn rejects_invalid_kind_declarations_and_slot_permutations() {
    let k = kind("v", 2, DISTINCT);
    assert_eq!(
        Network::new(vec![k.clone(), k.clone()], &[], 0, &[]).unwrap_err(),
        NetworkError::DuplicateKind { name: "v".into() }
    );
    assert_eq!(
        Network::new(vec![k.clone()], &["V"], 0, &[]).unwrap_err(),
        NetworkError::UnknownKind {
            factor: 0,
            name: "V".into()
        }
    );
    for (pushforward, expected) in [
        (
            vec![0],
            CanonicalisationError::InvalidPermutationLength {
                generator: 0,
                domain: PermutationDomain::Positions,
                expected: 2,
                actual: 1,
            },
        ),
        (
            vec![0, 0],
            CanonicalisationError::DuplicatePermutationValue {
                generator: 0,
                domain: PermutationDomain::Positions,
                index: 1,
                value: 0,
            },
        ),
        (
            vec![0, 2],
            CanonicalisationError::PermutationValueOutOfBounds {
                generator: 0,
                domain: PermutationDomain::Positions,
                index: 1,
                value: 2,
                bound: 2,
            },
        ),
    ] {
        let mut invalid = k.clone();
        invalid.slot_generators.push(SlotGenerator {
            pushforward,
            negative: false,
        });
        assert_eq!(
            Network::new(vec![invalid], &["v"], 0, &[]).unwrap_err(),
            NetworkError::InvalidSlotGenerator {
                kind: "v".into(),
                source: expected
            }
        );
    }
    assert_eq!(
        Network::new(
            vec![kind("large", usize::MAX, DISTINCT)],
            &["large"],
            1,
            &[]
        )
        .unwrap_err(),
        NetworkError::LabelCountOverflow
    );
}

#[test]
fn rejects_invalid_and_incomplete_wiring() {
    let left = Port::new(0, 0);
    let right = Port::new(0, 1);
    let valid_wire = Wire::Internal(left, right);
    let cases: &[(usize, &[Wire], NetworkError)] = &[
        (
            0,
            &[wire((0, 0), (0, 0))],
            NetworkError::SelfWire { port: left },
        ),
        (
            1,
            &[valid_wire, external(0, 0, 0)],
            NetworkError::ReusedPort { port: left },
        ),
        (
            0,
            &[wire((0, 0), (1, 0))],
            NetworkError::InvalidPort {
                port: Port::new(1, 0),
            },
        ),
        (
            0,
            &[wire((0, 0), (0, 2))],
            NetworkError::InvalidPort {
                port: Port::new(0, 2),
            },
        ),
        (
            1,
            &[external(0, 0, 1)],
            NetworkError::ExternalLabelOutOfBounds {
                label: 1,
                external_count: 1,
            },
        ),
        (
            1,
            &[external(0, 0, 0), external(0, 1, 0)],
            NetworkError::ReusedExternalLabel { label: 0 },
        ),
        (
            3,
            &[external(0, 0, 0), external(0, 1, 2)],
            NetworkError::MissingExternalLabel { label: 1 },
        ),
        (
            1,
            &[external(0, 0, 0)],
            NetworkError::MissingPort { port: right },
        ),
    ];
    for &(external_count, wires, ref error) in cases {
        assert_eq!(
            &Network::new(vec![kind("k", 2, DISTINCT)], &["k"], external_count, wires).unwrap_err(),
            error
        );
    }
}
