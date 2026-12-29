//! Canonicalise a graph, retaining its input automorphisms.

use canonicalisation::sparse::{parse_dimacs, write_labelling};
use std::env;
use std::fs;
use std::io::{self, Write};
use std::process::ExitCode;

const USAGE: &str = "usage: canon-sparse --graph <input.dimacs>";

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [mode, path] = args.as_slice() else {
        return Err(USAGE.into());
    };
    let source = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    match mode.to_str() {
        Some("--graph") => write_labelling(&mut out, &parse_dimacs(&source)?.canonicalise()),
        _ => return Err(USAGE.into()),
    }
    .and_then(|()| out.flush())
    .map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    if let Err(e) = run() {
        eprintln!("canon-sparse: {e}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
