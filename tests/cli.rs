#![forbid(unsafe_code)]

use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const CANON: &str = env!("CARGO_BIN_EXE_canon");

struct TempAction(PathBuf);

impl TempAction {
    fn new(contents: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);

        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("canon-cli-{}-{id}.action", process::id()));
            match OpenOptions::new().write(true).create_new(true).open(&path) {
                Ok(mut file) => {
                    let input = Self(path);
                    file.write_all(contents.as_bytes()).unwrap();
                    return input;
                }
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("create test input: {error}"),
            }
        }
    }
}

impl Drop for TempAction {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join(name)
}

fn run(input: &Path, budget: &str) -> Output {
    Command::new(CANON).arg(input).arg(budget).output().unwrap()
}

fn assert_proof(output: Output, expected: &str) {
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
}

fn assert_rejected(output: Output) {
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.starts_with(b"canon: "), "{output:?}");
}

#[test]
fn example_proofs() {
    assert_proof(
        run(&fixture("sunset.action"), "6"),
        "orbit-v1 5\n0 0\n0 1\n1 1\n1 3\n3 0\nresult + 0 1 2\nword 0\n",
    );
    assert_proof(
        run(&fixture("antisymmetric.action"), "12"),
        concat!(
            "orbit-v1 11\n0 0\n0 1\n0 2\n0 3\n1 1\n1 2\n1 3\n2 0\n2 2\n5 0\n5 3\n",
            "result 0 0 1 2\nword 0\nopposite 2 0 2\n",
        ),
    );
    assert_proof(
        run(&fixture("negative.action"), "2"),
        "orbit-v1 1\n0 0\nresult - 0 1\nword 1 0\n",
    );
}

#[test]
fn one_generator_permutes_both_positions_and_labels() {
    let input = TempAction::new("action-v1 2 3 1\n2 0\n+ 1 0 1 0 2\n");
    assert_proof(
        run(&input.0, "2"),
        "orbit-v1 1\n0 0\nresult + 1 2\nword 1 0\n",
    );
}

#[test]
fn zero_uses_a_positive_primary_word_even_when_the_negative_state_is_discovered_first() {
    let input = TempAction::new("action-v1 2 2 2\n1 0\n- 1 0 0 1\n- 0 1 0 1\n");
    assert_proof(
        run(&input.0, "4"),
        "orbit-v1 3\n0 0\n0 1\n1 1\nresult 0 0 1\nword 2 0 1\nopposite 1 0\n",
    );
}

#[test]
fn empty_word_and_zero_generators() {
    let input = TempAction::new(" \taction-v1\t0 0\n0\r\n");
    assert_proof(run(&input.0, "1"), "orbit-v1 0\nresult +\nword 0\n");

    let input = TempAction::new("action-v1 0 0 1 -");
    assert_proof(
        run(&input.0, "2"),
        "orbit-v1 1\n0 0\nresult 0\nword 0\nopposite 1 0\n",
    );
}

#[test]
fn invalid_usage_and_budget_exhaustion_leave_stdout_empty() {
    let input = fixture("negative.action");
    assert_rejected(Command::new(CANON).output().unwrap());
    assert_rejected(Command::new(CANON).arg(&input).output().unwrap());
    assert_rejected(
        Command::new(CANON)
            .arg(&input)
            .args(["2", "extra"])
            .output()
            .unwrap(),
    );
    for budget in ["0", "1", "-1", "+2", "２", "", " 2"] {
        assert_rejected(run(&input, budget));
    }
    assert_rejected(run(&input, &format!("{}0", usize::MAX)));
    assert_rejected(run(&fixture("antisymmetric.action"), "11"));
}

#[test]
fn malformed_input_leaves_stdout_empty() {
    for contents in [
        "action-v2 0 0 0",
        "action-v1\u{00a0}0 0 0",
        "action-v1 -1 0 0",
        "action-v1 +0 0 0",
        "action-v1 ０ 0 0",
        "action-v1 0 0 0 # comment",
        "action-v1 1 1 0 +0",
        "action-v1 1 1 0 1",
        "action-v1 1 1 1 0 0 0 0",
        "action-v1 1 1 1 0 + 1 0",
        "action-v1 2 1 1 0 0 + 0 0 0",
        "action-v1 1 2 1 0 + 0 0 0",
        "action-v1 1 2 1 0 + 0 0 2",
        "action-v1 1 1 1 0 + 0",
        "action-v1 0 0 0 +",
    ] {
        let input = TempAction::new(contents);
        assert_rejected(run(&input.0, "12"));
    }

    for contents in [
        format!("action-v1 {}0 0 0", usize::MAX),
        format!("action-v1 {} 1 0 0", usize::MAX),
        format!("action-v1 0 {} 1 + 0", usize::MAX),
        format!("action-v1 0 0 {} +", usize::MAX),
    ] {
        let input = TempAction::new(&contents);
        assert_rejected(run(&input.0, "12"));
    }
}
