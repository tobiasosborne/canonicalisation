//! Emit a bounded search certificate for a caller-supplied DIMACS graph.

use canonicalisation::sparse::parse_dimacs;
use std::io::{self, Write};
use std::process::ExitCode;
use std::{env, fs};

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [path, limit] = args.as_slice() else {
        return Err("usage: canon-sparse-cover <input.dimacs> <max-nodes>".into());
    };
    let limit = limit
        .to_str()
        .filter(|s| s.bytes().all(|b| b.is_ascii_digit()))
        .and_then(|s| s.parse().ok())
        .ok_or("expected max-nodes as decimal digits within usize range")?;
    let graph = parse_dimacs(&fs::read_to_string(path).map_err(|e| e.to_string())?)?;
    let answer = graph
        .canonicalise_covered(limit)
        .map_err(|e| e.to_string())?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    answer
        .write(&mut out)
        .and_then(|()| out.flush())
        .map_err(|e| e.to_string())?;
    eprintln!(
        "{} refinement nodes, {} proof nodes, {} copied branches",
        answer.nodes(),
        answer.proof_nodes(),
        answer.copies()
    );
    Ok(())
}

fn main() -> ExitCode {
    if let Err(e) = run() {
        eprintln!("canon-sparse-cover: {e}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
