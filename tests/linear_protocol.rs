//! Text formats, the command line and corrupted evidence.

use canonicalisation::linear::{
    Certificate, Comparison, Prover, Rational, Rejection, System, Vector, check_system,
    read_answers, read_certificate, read_system, read_vectors, verify, write_answers,
    write_certificate, write_system, write_vectors,
};
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

/// Four equations in two stages on four columns, small enough to solve by
/// hand. The third equation is the sum of the first two.
const SYSTEM: &str = "linear-v1 4 4 2
row 2 1 2 3 -1
row 2 0 1/2 2 1
row 4 0 1/2 1 2 2 1 3 -1
stage
row 2 0 -1 1 3
stage
";

/// First x3 = 2 x1 and x2 = -1/2 x0, then x1 = 1/3 x0.
const PROOF: &str = "linear-proof-v1 2
stage 2
rule 2 1 0 -1/2
rule 3 1 1 2
stage 1
rule 1 1 0 1/3
modulus 2147483647
pivots 3
0 3
1 2
3 1
";

fn text(write: impl FnOnce(&mut Vec<u8>) -> std::io::Result<()>) -> String {
    let mut output = Vec::new();
    write(&mut output).unwrap();
    String::from_utf8(output).unwrap()
}

#[test]
fn worked_example() {
    let system = read_system(SYSTEM.as_bytes()).unwrap();
    assert_eq!(text(|out| write_system(out, &system)), SYSTEM);
    let certificate = read_certificate(PROOF.as_bytes()).unwrap();
    assert_eq!(text(|out| write_certificate(out, &certificate)), PROOF);
    assert_eq!(verify(&system, &certificate), Ok(vec![2, 3]));
    let checked = check_system(SYSTEM.as_bytes(), &certificate);
    assert_eq!(checked, Ok((4, vec![2, 3])));
    let quotient = system.solve();
    // The rules are unique. The order of the pivots is not.
    assert_eq!(quotient.certificate().stages, certificate.stages);

    let queries = "linear-vectors-v1 4 2\nvector 2 0 -1 1 3\nvector 1 3 1\n";
    let vectors = read_vectors(queries.as_bytes(), 4).unwrap();
    assert_eq!(text(|out| write_vectors(out, 4, &vectors)), queries);
    let prover = Prover::new(&system, &quotient).unwrap();
    let zero = Vector::zero();
    let answers = vectors.iter().map(|v| prover.compare(v, &zero).unwrap());
    let answers: Vec<_> = answers.collect();
    // The functional is (3, 1, -3/2, 2) up to scale.
    let expected = "linear-answer-v1 2
equal 1 3 1
different 4 0 3/2 1 1/2 2 -3/4 3 1
";
    assert_eq!(text(|out| write_answers(out, &answers)), expected);
    assert_eq!(read_answers(expected.as_bytes()), Ok(answers));
}

#[test]
fn malformed_text() {
    let systems = [
        "",
        "linear-v2 1 0 1 stage",
        "linear-v1 1 0 0",
        "linear-v1 1 1 0 row 0",
        "linear-v1 1 0 1",
        "linear-v1 1 0 1 stage stage",
        "linear-v1 1 1 1 stage row 0",
        "linear-v1 1 1 1 row 0 row 0 stage",
        "linear-v1 1 2 1 row 0 stage",
        "linear-v1 1 1 1 row 1 1 1 stage",
        "linear-v1 2 1 1 row 2 1 1 0 1 stage",
        "linear-v1 2 1 1 row 2 1 1 1 1 stage",
        "linear-v1 2 1 1 row 1 1 0 stage",
        "linear-v1 2 1 1 row 1 1 -0 stage",
        "linear-v1 2 1 1 row 1 1 1/0 stage",
        "linear-v1 2 1 1 row 1 1 1/-2 stage",
        "linear-v1 2 1 1 row 1 +1 1 stage",
        "linear-v1 2 1 1 row 1 1 0x1 stage",
        "linear-v1 2 1 1 row 1 1",
        "linear-v1 4294967296 0 1 stage",
        "linear-v1 99999999999999999999999 0 1 stage",
    ];
    let certificate = read_certificate(PROOF.as_bytes()).unwrap();
    for source in systems {
        assert!(read_system(source.as_bytes()).is_err(), "{source}");
        assert!(check_system(source.as_bytes(), &certificate).is_err());
    }
    assert!(read_system(&b"linear-v1 1 0 1 \xff"[..]).is_err());
    // Layout is free and fractions need not be reduced.
    let source = "\tlinear-v1 2\r\n1 1 row 1\x0c1 -4/6 stage";
    let system = read_system(source.as_bytes()).unwrap();
    assert_eq!(
        system.row(0),
        Some(Vector::new([(1, Rational::new(-2, 3))]))
    );

    for (old, new) in [
        ("proof-v1 2", "proof-v1 3"),
        ("proof-v1 2", "proof-v1 1"),
        ("stage 1", "stage 2"),
        ("rule 1 1 0 1/3", "rule 1 1 0 0"),
        ("modulus 2147483647", "modulus -5"),
        ("modulus 2147483647", "modulus 4294967296"),
        ("pivots 3", "pivots 2"),
        ("pivots 3", "pivots 4"),
        ("3 1\n", "3 1\n0\n"),
        ("3 1\n", ""),
    ] {
        let source = PROOF.replacen(old, new, 1);
        assert_ne!(source, PROOF);
        assert!(read_certificate(source.as_bytes()).is_err(), "{source}");
    }
    let vectors = |source: &str| read_vectors(source.as_bytes(), 2);
    assert!(vectors("linear-vectors-v1 2 1 vector 1 1 1").is_ok());
    assert!(vectors("linear-vectors-v1 2 1 vector 1 2 1").is_err());
    assert!(vectors("linear-vectors-v1 3 1 vector 1 1 1").is_err());
    assert!(vectors("linear-vectors-v1 2 2 vector 1 1 1").is_err());
    assert!(read_answers(&b"linear-answer-v1 1 maybe 0"[..]).is_err());
    assert!(read_answers(&b"linear-answer-v1 1 equal 0 equal 0"[..]).is_err());
}

/// Each condition of the checker is needed, so each has a wrong certificate
/// that violates only this one.
#[test]
fn every_condition_is_checked() {
    let system = read_system(SYSTEM.as_bytes()).unwrap();
    let check = |old: &str, new: &str| {
        let source = PROOF.replacen(old, new, 1);
        assert_ne!(source, PROOF);
        let certificate = read_certificate(source.as_bytes()).unwrap();
        let direct = verify(&system, &certificate).unwrap_err();
        let streamed = check_system(SYSTEM.as_bytes(), &certificate).unwrap_err();
        assert_eq!(direct.to_string(), streamed);
        direct
    };
    // A wrong coefficient, and a wrong sign.
    let equation = |row| Rejection::Equation { row };
    assert_eq!(check("rule 3 1 1 2", "rule 3 1 1 3"), equation(0));
    assert_eq!(check("rule 2 1 0 -1/2", "rule 2 1 0 1/2"), equation(1));
    assert_eq!(check("rule 1 1 0 1/3", "rule 1 1 0 -1/3"), equation(3));
    // Too many rules: x0 = 0 and all equations still reduce to zero.
    let expected = Rejection::Pivots {
        expected: 4,
        actual: 3,
    };
    let more = "stage 2\nrule 0 0\nrule 1 0";
    assert_eq!(check("stage 1\nrule 1 1 0 1/3", more), expected);
    // The additional rule with a repeated, a dependent or an unused row.
    for row in ["3", "2"] {
        let source = PROOF
            .replacen("stage 1\nrule 1 1 0 1/3", more, 1)
            .replacen("pivots 3", "pivots 4", 1);
        let certificate = read_certificate(format!("{source}{row} 0\n").as_bytes()).unwrap();
        let rejection = verify(&system, &certificate).unwrap_err();
        assert!(matches!(rejection, Rejection::Pivot { .. }), "{rejection}");
    }
    // A dependent row, a row of another stage and a missing row.
    let pivot = |position| Rejection::Pivot { position };
    assert_eq!(
        check("pivots 3\n0 3\n1 2\n3 1", "pivots 3\n0 3\n0 2\n3 1"),
        pivot(1)
    );
    assert_eq!(check("3 1\n", "2 1\n"), pivot(2));
    assert_eq!(check("3 1\n", "9 1\n"), pivot(2));
    // A column without an entry, a repeated column and a missing column.
    assert_eq!(check("\n1 2\n", "\n1 1\n"), pivot(2));
    assert_eq!(check("0 3\n1 2", "0 2\n1 3"), pivot(0));
    assert_eq!(check("3 1\n", "3 4\n"), pivot(2));
    // The shape of rules.
    let rule = |stage, column| Rejection::Rule { stage, column };
    assert_eq!(check("rule 3 1 1 2", "rule 3 1 3 1"), rule(0, 3));
    assert_eq!(check("rule 3 1 1 2", "rule 3 1 2 1"), rule(0, 3));
    assert_eq!(check("rule 3 1 1 2", "rule 4 1 1 2"), rule(0, 4));
    assert_eq!(check("rule 2 1 0 -1/2", "rule 3 1 0 -1/2"), rule(0, 3));
    assert_eq!(check("rule 1 1 0 1/3", "rule 2 1 0 -1/2"), rule(1, 2));
    // An unsuitable modulus.
    assert_eq!(check("2147483647", "1"), Rejection::Modulus(1));
    assert_eq!(check("2147483647", "2"), pivot(1));
    // A composite modulus is as good if the pivots are units.
    let source = PROOF.replacen("2147483647", "35", 1);
    let certificate = read_certificate(source.as_bytes()).unwrap();
    assert_eq!(verify(&system, &certificate), Ok(vec![2, 3]));
    // Another split into stages.
    let merged = SYSTEM
        .replacen(" 4 2\n", " 4 1\n", 1)
        .replacen("stage\n", "", 1);
    let merged = read_system(merged.as_bytes()).unwrap();
    let certificate = read_certificate(PROOF.as_bytes()).unwrap();
    let expected = Rejection::Stages {
        expected: 1,
        actual: 2,
    };
    assert_eq!(verify(&merged, &certificate), Err(expected));
}

struct Noise(u64);

impl Noise {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((u128::from(self.0) * bound as u128) >> 64) as usize
    }
}

/// Changes one number of a valid certificate. The checker may only accept if
/// the rules are still the right ones, which are unique.
#[test]
fn random_mutations() {
    let mut noise = Noise(0x0b57ac1e);
    let mut accepted = 0;
    for _ in 0..150 {
        let columns = 2 + noise.below(7);
        let mut system = System::new(columns);
        for _ in 0..1 + noise.below(8) {
            let row = [0; 3].map(|_| (noise.below(columns), noise.below(7) as i64 - 3));
            system.push(&Vector::new(row)).unwrap();
            if noise.below(4) == 0 {
                system.end_stage();
            }
        }
        let certificate = system.solve().into_certificate();
        let source = text(|out| write_certificate(out, &certificate));
        let tokens: Vec<_> = source.split_ascii_whitespace().collect();
        for _ in 0..40 {
            let i = 1 + noise.below(tokens.len() - 1);
            let choices = ["0", "1", "2", "3", "-1", "1/2", "5"];
            let mut mutated = tokens.clone();
            mutated[i] = choices[noise.below(choices.len())];
            let Ok(other) = read_certificate(mutated.join(" ").as_bytes()) else {
                continue;
            };
            if verify(&system, &other).is_ok() {
                assert_eq!(other.stages, certificate.stages);
                accepted += usize::from(other != certificate);
            }
        }
    }
    // For example, another small modulus can be good enough.
    assert!(accepted > 0);
}

fn run(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_canon-linear"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn command_line() {
    let directory = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("linear");
    fs::create_dir_all(&directory).unwrap();
    let file = |name: &str, contents: &str| {
        let path = directory.join(name);
        fs::write(&path, contents).unwrap();
        path.into_os_string().into_string().unwrap()
    };
    let output = |args: &[&str]| {
        let result = run(args);
        assert!(result.status.success(), "{result:?}");
        String::from_utf8(result.stdout).unwrap()
    };
    let system = file("system", SYSTEM);
    let proof = file("proof", &output(&["solve", &system]));
    assert_eq!(
        output(&["check", &system, &proof]),
        "verified rank 2 3 dimension 2 1\n"
    );
    assert_eq!(output(&["basis", &system]), "0\n");
    // Three equations suffice. The solver may choose others than these.
    let rows = file("rows", "linear-rows-v1 3\n0\n1\n3\n");
    let expanded = file("expanded", &output(&["expand", &system, &rows]));
    assert!(output(&["check", &system, &expanded]).starts_with("verified rank 2 3 "));
    let rows = file("own-rows", &output(&["rows", &system]));
    let expanded = file("own-expanded", &output(&["expand", &system, &rows]));
    assert!(output(&["check", &system, &expanded]).starts_with("verified rank 2 3 "));
    let few = file("few-rows", "linear-rows-v1 2\n0\n3\n");
    let unordered = file("bad-rows", "linear-rows-v1 2\n3\n0\n");
    let past = file("past-rows", "linear-rows-v1 1\n4\n");
    let queries = "linear-vectors-v1 4 3\nvector 1 3 1\nvector 0\nvector 2 0 -1 1 3\n";
    let queries = file("queries", queries);
    assert_eq!(
        output(&["reduce", &system, &queries]),
        "linear-vectors-v1 4 3\nvector 1 0 2/3\nvector 0\nvector 0\n"
    );
    let answers = output(&["compare", &system, &queries]);
    let valid = file("answers", &answers);
    assert_eq!(
        output(&["check-answer", &system, &queries, &valid]),
        "verified 2 equal 1 different\n"
    );

    let wrong = file("wrong-answers", &answers.replacen("3 1", "3 2", 1));
    let wrong_proof = PROOF.replacen("1/3", "1/4", 1);
    let wrong_proof = file("wrong-proof", &wrong_proof);
    let failures: [&[&str]; 10] = [
        &[],
        &["solve"],
        &["prove", &system],
        &["solve", "no such file"],
        &["check", &system, &wrong_proof],
        &["check", &proof, &proof],
        &["expand", &system, &few],
        &["expand", &system, &unordered],
        &["expand", &system, &past],
        &["check-answer", &system, &queries, &wrong],
    ];
    for args in failures {
        let result = run(args);
        assert!(!result.status.success(), "{args:?}");
        assert!(result.stdout.is_empty());
        assert!(result.stderr.starts_with(b"canon-linear: "), "{result:?}");
    }
}

#[test]
fn evidence_for_another_question() {
    let system = read_system(SYSTEM.as_bytes()).unwrap();
    let (a, b) = (Vector::unit(3), Vector::new([(1, 2)]));
    // Bad indices are not a panic.
    for answer in [
        Comparison::Equal(Vector::unit(9)),
        Comparison::Different(Vector::unit(9)),
        Comparison::Equal(Vector::zero()),
        Comparison::Different(Vector::zero()),
    ] {
        assert!(!answer.check(&system, &a, &b));
        assert!(!answer.check(&system, &Vector::unit(9), &b));
    }
    assert!(Comparison::Equal(Vector::zero()).check(&system, &a, &a));
    let certificate = Certificate {
        stages: vec![Vec::new()],
        modulus: 2,
        pivots: Vec::new(),
    };
    assert_eq!(verify(&System::new(0), &certificate), Ok(vec![0]));
}
