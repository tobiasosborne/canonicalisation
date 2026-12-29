//! Solves a `blocks-v1` problem and prints its sign, orders and least word.

#![forbid(unsafe_code)]

use canonicalisation::Sign;
use canonicalisation::blocks::{canonicalise, parse_problem};
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

fn run() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let (Some(input), Some(budget), None) = (args.next(), args.next(), args.next()) else {
        return Err("usage: canon-blocks <input.blocks> <max-nodes-per-cell>".into());
    };
    let budget = budget
        .to_str()
        .filter(|token| token.bytes().all(|byte| byte.is_ascii_digit()))
        .and_then(|token| token.parse().ok())
        .ok_or("expected max-nodes-per-cell as decimal digits within usize range")?;
    let input = Path::new(&input);
    let source = fs::read_to_string(input)
        .map_err(|error| format!("cannot read {}: {error}", input.display()))?;
    let problem = parse_problem(&source)?;
    let result =
        canonicalise(&problem.word, &problem.shape, budget).map_err(|error| error.to_string())?;
    let sign = match result.sign() {
        Sign::Positive => '+',
        Sign::Negative => '-',
        Sign::Zero => '0',
    };
    let mut line = format!(
        "{sign} {} {}",
        result.group_order(),
        result.stabiliser_order()
    );
    for label in result.word() {
        line.push_str(&format!(" {label}"));
    }
    writeln!(io::stdout().lock(), "{line}").map_err(|error| format!("cannot write result: {error}"))
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("canon-blocks: {error}");
            ExitCode::FAILURE
        }
    }
}
