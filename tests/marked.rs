//! The native marked-source writer and the CLI agree before Lean checks them.

use canonicalisation::invar::{Hierarchy, Options};
use std::io::ErrorKind;
use std::process::Command;

#[test]
fn marked_is_the_full_statement_even_with_empty_stages() {
    for case in ["0", "0,2", "1,1"] {
        let options = Options {
            products: true,
            dimension: Some(4),
            ..Options::default()
        };
        let h = Hierarchy::new(&[case.parse().unwrap()], options).unwrap();
        let mut bytes = Vec::new();
        h.write_marked(&mut bytes).unwrap();
        let cli = Command::new(env!("CARGO_BIN_EXE_canon-invar"))
            .args(["marked", case, "--dimension", "4"])
            .output()
            .unwrap();
        assert!(cli.status.success());
        assert_eq!(cli.stdout, bytes);
        let text = std::str::from_utf8(&bytes).unwrap();
        assert_eq!(text.lines().filter(|s| s.starts_with("stage ")).count(), 4);
        assert_eq!(text.lines().count(), 5 + h.columns().len() + h.rows().len());
    }
}

#[test]
fn unsupported_conventions_give_no_statement() {
    for (case, remainder, dimension) in [
        ("0*", true, None),
        ("0,2", false, None),
        ("0", true, Some(3)),
        ("0", true, Some(5)),
    ] {
        let options = Options {
            products: true,
            remainder,
            dimension,
            ..Options::default()
        };
        let h = Hierarchy::new(&[case.parse().unwrap()], options).unwrap();
        let mut bytes = Vec::new();
        let error = h.write_marked(&mut bytes).unwrap_err();
        assert_eq!(error.kind(), ErrorKind::InvalidInput);
        assert!(bytes.is_empty());
    }
}
