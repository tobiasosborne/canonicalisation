//! Writes a `coset-v1` certificate for the least word of a signed action.

#![forbid(unsafe_code)]

use canonicalisation::coset::{certify, write_certificate};
use canonicalisation::protocol::parse_action;
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

fn run() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let (Some(input), Some(budget), None) = (args.next(), args.next(), args.next()) else {
        return Err("usage: canon-coset <input.action> <max-nodes>".into());
    };
    let budget = budget
        .to_str()
        .filter(|token| token.bytes().all(|byte| byte.is_ascii_digit()))
        .and_then(|token| token.parse().ok())
        .ok_or("expected max-nodes as decimal digits within usize range")?;
    let input = Path::new(&input);
    let source = fs::read_to_string(input)
        .map_err(|error| format!("cannot read {}: {error}", input.display()))?;
    let action = parse_action(&source)?;
    let certificate = certify(&action.word, action.label_count, &action.generators, budget)
        .map_err(|error| error.to_string())?;

    let mut output = io::BufWriter::new(io::stdout().lock());
    write_certificate(&mut output, &certificate)
        .and_then(|()| output.flush())
        .map_err(|error| format!("cannot write certificate: {error}"))
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("canon-coset: {error}");
            ExitCode::FAILURE
        }
    }
}
