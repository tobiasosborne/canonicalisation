//! The command line program and its text format.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs, process};

use canonicalisation::tensor::{Document, Space, parse_document, write_answer, write_document};

use crate::random::{Limits, Random, problem};

const ZERO: &str = include_str!("../../examples/zero.tensor");

fn run(program: &str, args: &[&str]) -> (bool, String, String) {
    let done = Command::new(program).args(args).output().unwrap();
    (
        done.status.success(),
        String::from_utf8(done.stdout).unwrap(),
        String::from_utf8(done.stderr).unwrap(),
    )
}

fn canon_tensor(args: &[&str]) -> (bool, String, String) {
    run(env!("CARGO_BIN_EXE_canon-tensor"), args)
}

fn scratch(name: &str, contents: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{}-{name}", process::id()));
    fs::write(&path, contents).unwrap();
    path
}

#[test]
fn modes_agree_with_the_library() {
    let input = scratch("zero.tensor", ZERO);
    let input = input.to_str().unwrap();
    let (ok, answer, _) = canon_tensor(&["--answer", input, "100"]);
    assert!(ok);
    assert_eq!(answer, "0 32 2 3 0 1 1 4 0 2 1 3\n");

    let (ok, action, _) = canon_tensor(&["--action", input]);
    assert!(ok);
    let expected = "action-v1 4 7 5\n3 0 2 1\n\
        - 1 0 2 3 0 1 2 3 4 5 6\n\
        + 0 1 3 2 0 1 2 3 4 6 5\n\
        + 0 1 2 3 1 0 2 3 4 5 6\n\
        + 0 1 2 3 0 1 3 2 4 5 6\n\
        + 0 1 2 3 2 3 0 1 4 5 6\n";
    assert_eq!(action, expected);

    // The certificate is the one for the exported action.
    let action = scratch("zero.action", &action);
    let (ok, certificate, _) = canon_tensor(&[input, "100"]);
    assert!(ok);
    let general = run(
        env!("CARGO_BIN_EXE_canon-coset"),
        &[action.to_str().unwrap(), "100"],
    );
    assert_eq!(certificate, general.1);
    assert!(certificate.contains("result 0 0 2 1 3\n"));

    // The canonical monomial is its own canonical form.
    let (ok, canonical, _) = canon_tensor(&["--canonical", input, "100"]);
    assert!(ok);
    let again = scratch("again.tensor", &canonical);
    let again = again.to_str().unwrap();
    assert_eq!(canon_tensor(&["--answer", again, "100"]).1, answer);
    assert_eq!(canon_tensor(&["--canonical", again, "100"]).1, canonical);

    let (ok, shown, _) = canon_tensor(&["--show", input, "100"]);
    assert!(ok);
    assert!(shown.starts_with("input       T1(d1) T0(d1, d0) T1(d0)\ncanonical   0\n"));
}

#[test]
fn failures_leave_no_output() {
    let good = scratch("good.tensor", ZERO);
    let good = good.to_str().unwrap();
    let bad = scratch("bad.tensor", &ZERO.replace("0 3 0", "0 3 1"));
    let bad = bad.to_str().unwrap();
    for args in [
        &[good, "0"][..],
        &["--answer", good, "0"],
        &[good, "1"],
        &[good, "+1"],
        &[good],
        &["--answer", good],
        &["--action", good, "5"],
        &["--other", good, "5"],
        &["--show"],
        &[],
        &[bad, "100"],
        &["--action", bad],
        &["/nonexistent.tensor", "100"],
    ] {
        let (ok, output, error) = canon_tensor(args);
        assert!(!ok && output.is_empty() && !error.is_empty(), "{args:?}");
    }
}

#[test]
fn documents_survive_a_round_trip() {
    let mut random = Random(0x7e_0401);
    let limits = Limits {
        types: 3,
        kinds: 4,
        factors: 6,
        rank: 5,
        width: 14,
    };
    for _ in 0..500 {
        let (declarations, monomial) = problem(&mut random, &limits);
        let document = Document {
            declarations,
            monomial,
        };
        let mut text = Vec::new();
        write_document(&mut text, &document).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert_eq!(parse_document(&text).unwrap(), document, "{text}");

        // Layout, names of dummies and spacing are irrelevant to a reader.
        let spread = text
            .split_ascii_whitespace()
            .collect::<Vec<_>>()
            .join("\t\n");
        assert_eq!(parse_document(&spread).unwrap(), document);
        let space = Space::new(document.declarations.clone()).unwrap();
        let result = space.canonicalise(&document.monomial, 1_000_000).unwrap();
        let mut line = Vec::new();
        write_answer(&mut line, &result).unwrap();
        assert_eq!(line.iter().filter(|&&byte| byte == b'\n').count(), 1);
    }
}

#[test]
fn malformed_documents_are_rejected() {
    // Leave out, repeat or change every single token.
    let tokens: Vec<_> = ZERO.split_ascii_whitespace().collect();
    let accepted = |tokens: &[&str]| {
        let document = parse_document(&tokens.join(" ")).ok()?;
        let space = Space::new(document.declarations).ok()?;
        space.compile(&document.monomial).ok()
    };
    let original = accepted(&tokens).unwrap();
    for index in 0..tokens.len() {
        let mut shorter = tokens.clone();
        shorter.remove(index);
        assert_eq!(accepted(&shorter), None, "without token {index}");
        assert_eq!(accepted(&tokens[..index]), None, "only {index} tokens");
        for other in ["-1", "+1", "0x1", "99999999999999999999999", "names", "5"] {
            let mut changed = tokens.clone();
            changed[index] = other;
            let rejected = accepted(&changed).is_none();
            assert_eq!(rejected, other != tokens[index], "token {index} as {other}");
        }
        let mut repeated = tokens.clone();
        repeated.insert(index, tokens[index]);
        if let Some(action) = accepted(&repeated) {
            assert_eq!(action, original, "token {index} twice");
        }
    }
    let mut longer = tokens.clone();
    longer.push("0");
    assert_eq!(accepted(&longer), None);
}
