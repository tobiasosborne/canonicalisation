#![forbid(unsafe_code)]

use canonicalisation::protocol::{Action, parse_action, write_action, write_proof};
use canonicalisation::{Generator, canonicalise};
use std::io::ErrorKind;

#[test]
fn action_round_trip_preserves_generator_order_and_domains() {
    let action = parse_action("\taction-v1 02 3 2\r\n2 0\x0c- 1 0 2 0 1\n+ 0 1 0 2 1").unwrap();
    assert_eq!(
        action,
        Action {
            word: vec![2, 0],
            label_count: 3,
            generators: vec![
                Generator {
                    negative: true,
                    positions: vec![1, 0],
                    labels: vec![2, 0, 1],
                },
                Generator {
                    negative: false,
                    positions: vec![0, 1],
                    labels: vec![0, 2, 1],
                },
            ],
        }
    );

    let mut output = Vec::new();
    write_action(
        &mut output,
        &action.word,
        action.label_count,
        &action.generators,
    )
    .unwrap();
    assert_eq!(output, b"action-v1 2 3 2\n2 0\n- 1 0 2 0 1\n+ 0 1 0 2 1\n");
    assert_eq!(
        parse_action(std::str::from_utf8(&output).unwrap()).unwrap(),
        action
    );
}

#[test]
fn empty_action_round_trips_and_produces_a_certificate() {
    let negative_identity = [Generator {
        negative: true,
        positions: vec![],
        labels: vec![],
    }];
    for (generators, expected_action, expected_proof) in [
        (
            [].as_slice(),
            "action-v1 0 0 0\n\n",
            "orbit-v1 0\nresult +\nword 0\n",
        ),
        (
            negative_identity.as_slice(),
            "action-v1 0 0 1\n\n-\n",
            "orbit-v1 1\n0 0\nresult 0\nword 0\nopposite 1 0\n",
        ),
    ] {
        let mut output = Vec::new();
        write_action(&mut output, &[], 0, generators).unwrap();
        assert_eq!(output, expected_action.as_bytes());
        let action = parse_action(std::str::from_utf8(&output).unwrap()).unwrap();
        assert!(action.word.is_empty());
        assert_eq!(action.label_count, 0);
        assert_eq!(action.generators, generators);

        let result = canonicalise(&action.word, action.label_count, &action.generators, 2).unwrap();
        output.clear();
        write_proof(&mut output, &result).unwrap();
        assert_eq!(output, expected_proof.as_bytes());
    }
}

#[test]
fn parser_reports_malformed_documents() {
    for (source, message) in [
        ("action-v2 0 0 0", "expected action-v1 header"),
        (
            "action-v1 +0 0 0",
            "expected word length as decimal digits within usize range",
        ),
        ("action-v1 0 0 1 0", "expected + or - for generator 0"),
        ("action-v1 0 1 1 -", "missing label index"),
        (
            "action-v1 0 0 0 extra",
            "unexpected tokens after the last generator",
        ),
    ] {
        assert_eq!(parse_action(source).unwrap_err(), message);
    }
}

#[test]
fn action_writer_rejects_compensating_dimension_errors_before_writing() {
    let generators = [
        Generator {
            negative: false,
            positions: vec![0, 1],
            labels: vec![0, 1, 2],
        },
        Generator {
            negative: true,
            positions: vec![1],
            labels: vec![0, 2, 1, 0],
        },
    ];
    let mut output = b"existing bytes".to_vec();
    let error = write_action(&mut output, &[2, 0], 3, &generators).unwrap_err();
    assert_eq!(error.kind(), ErrorKind::InvalidInput);
    assert_eq!(
        error.to_string(),
        "generator 1 positions has length 1, expected 2"
    );
    assert_eq!(output, b"existing bytes");
}

#[test]
fn action_writer_rejects_out_of_range_labels_and_duplicate_permutation_entries() {
    for source in ["action-v1 1 1 0 1", "action-v1 1 2 1 0 + 0 0 0"] {
        let action = parse_action(source).unwrap();
        let mut output = Vec::new();
        let error = write_action(
            &mut output,
            &action.word,
            action.label_count,
            &action.generators,
        )
        .unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidInput);
        assert!(output.is_empty());
    }
}
