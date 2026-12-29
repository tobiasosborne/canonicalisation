//! Produce a compact claim for a flat product of contracted vectors.
#![forbid(unsafe_code)]

use canonicalisation::tensor::parse_document;
use canonicalisation::vector::Contraction;
use std::io::{self, Write};
use std::process::ExitCode;
use std::{env, fs};

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [path] = args.as_slice() else {
        return Err("usage: canon-vector input.tensor".into());
    };
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let result = Contraction::from_document(&parse_document(&text)?)?;
    let mut out = io::stdout().lock();
    result
        .write_certificate(&mut out)
        .and_then(|()| out.flush())
        .map_err(|e| e.to_string())
}

fn main() -> ExitCode {
    if let Err(e) = run() {
        eprintln!("canon-vector: {e}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
