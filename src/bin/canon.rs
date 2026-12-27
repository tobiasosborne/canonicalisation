#![forbid(unsafe_code)]

use canonicalisation::canonicalise;
use canonicalisation::protocol::{parse_action, write_proof};
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

fn natural(token: &str) -> Option<usize> {
    if token.is_empty() || !token.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    token.parse().ok()
}

fn run() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let (Some(input), Some(budget), None) = (args.next(), args.next(), args.next()) else {
        return Err("usage: canon <input.action> <max-signed-states>".into());
    };
    let budget = budget
        .to_str()
        .and_then(natural)
        .ok_or("expected max-signed-states as decimal digits within usize range")?;
    let input = Path::new(&input);
    let source = fs::read_to_string(input)
        .map_err(|error| format!("cannot read {}: {error}", input.display()))?;
    let action = parse_action(&source)?;
    let result = canonicalise(&action.word, action.label_count, &action.generators, budget)
        .map_err(|error| error.to_string())?;

    let mut output = io::BufWriter::new(io::stdout().lock());
    write_proof(&mut output, &result)
        .and_then(|()| output.flush())
        .map_err(|error| format!("cannot write proof: {error}"))
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("canon: {error}");
            ExitCode::FAILURE
        }
    }
}
