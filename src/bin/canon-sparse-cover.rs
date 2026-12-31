//! Emit a bounded search certificate for a graph or full-slot tensor.

use canonicalisation::answer::Outcome;
use canonicalisation::sparse::parse_dimacs;
use canonicalisation::tensor::{Space, parse_document};
use std::io::{self, Write};
use std::process::ExitCode;
use std::{env, fs};

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let (tensor, path, limit) = match args.as_slice() {
        [path, limit] => (false, path, limit),
        [mode, path, limit] if mode == "--tensor" => (true, path, limit),
        _ => return Err("usage: canon-sparse-cover [--tensor] <input> <max-nodes>".into()),
    };
    let limit = limit
        .to_str()
        .filter(|s| s.bytes().all(|b| b.is_ascii_digit()))
        .and_then(|s| s.parse().ok())
        .ok_or("expected max-nodes as decimal digits within usize range")?;
    let source = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    let answer;
    let signed;
    let proof = if tensor {
        let doc = parse_document(&source)?;
        let space = Space::new(doc.declarations).map_err(|e| e.to_string())?;
        signed = match space
            .canonicalise_sparse_covered(&doc.monomial, limit)
            .map_err(|e| e.to_string())?
        {
            Outcome::Answer(result) => result,
            Outcome::Inconclusive(_) => {
                return Err(format!("inconclusive after {limit} refinement nodes"));
            }
        };
        signed.write(&mut out).map_err(|e| e.to_string())?;
        signed.coverage()
    } else {
        answer = parse_dimacs(&source)?
            .canonicalise_covered(limit)
            .map_err(|e| e.to_string())?;
        answer.write(&mut out).map_err(|e| e.to_string())?;
        &answer
    };
    out.flush().map_err(|e| e.to_string())?;
    eprintln!(
        "{} refinement nodes, {} proof nodes, {} copied branches",
        proof.nodes(),
        proof.proof_nodes(),
        proof.copies()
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
