//! Canonicalise a graph or a full-slot monomial in graph order.

use canonicalisation::Sign;
use canonicalisation::sparse::{parse_dimacs, write_labelling};
use canonicalisation::tensor::{Document, Space, SparseCanonical, parse_document, write_document};
use std::env;
use std::fs;
use std::io::{self, Write};
use std::process::ExitCode;

const USAGE: &str = "usage: canon-sparse --graph <input.dimacs>
       canon-sparse --answer|--canonical|--witness <input.tensor>";

fn symbol(s: Sign) -> char {
    match s {
        Sign::Positive => '+',
        Sign::Negative => '-',
        Sign::Zero => '0',
    }
}

fn answer(out: &mut impl Write, a: &SparseCanonical<'_>) -> io::Result<()> {
    let factors = &a.monomial().factors;
    write!(
        out,
        "{} {} {} {}",
        symbol(a.sign()),
        a.group_order(),
        a.stabiliser_order(),
        factors.len()
    )?;
    for f in factors {
        write!(out, " {}", f.kind)?;
    }
    write!(out, " {}", a.word().len())?;
    for x in a.word() {
        write!(out, " {x}")?;
    }
    writeln!(out)
}

fn signed_map(out: &mut impl Write, negative: bool, p: &[usize]) -> io::Result<()> {
    write!(out, " {}", if negative { '-' } else { '+' })?;
    for x in p {
        write!(out, " {x}")?;
    }
    writeln!(out)
}

fn witness(out: &mut impl Write, a: &SparseCanonical<'_>) -> io::Result<()> {
    let g = a.labelling();
    writeln!(out, "sparse-tensor-v1\nsign {}", symbol(a.sign()))?;
    write!(out, "word {}", a.word().len())?;
    for x in a.word() {
        write!(out, " {x}")?;
    }
    write!(out, "\nimage {}", g.image.len())?;
    signed_map(out, a.transport().negative, &g.image)?;
    writeln!(out, "generators {}", a.generator_signs().len())?;
    for (i, &negative) in a.generator_signs().iter().enumerate() {
        let p = g.generators.get(i).map_or(&[][..], Vec::as_slice);
        let moved = || p.iter().enumerate().filter(|&(x, &y)| x != y);
        let count = moved().count();
        if count <= g.image.len().saturating_sub(1) / 2 {
            write!(out, "move {} {count}", if negative { '-' } else { '+' })?;
            for (x, y) in moved() {
                write!(out, " {x} {y}")?;
            }
            writeln!(out)?;
        } else {
            write!(out, "gen")?;
            signed_map(out, negative, p)?;
        }
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [mode, path] = args.as_slice() else {
        return Err(USAGE.into());
    };
    let source = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    match mode.to_str() {
        Some("--graph") => write_labelling(&mut out, &parse_dimacs(&source)?.canonicalise()),
        Some(mode @ ("--answer" | "--canonical" | "--witness")) => {
            let Document {
                declarations,
                monomial,
            } = parse_document(&source)?;
            let space = Space::new(declarations).map_err(|e| e.to_string())?;
            let a = space
                .canonicalise_sparse(&monomial)
                .map_err(|e| e.to_string())?;
            match mode {
                "--answer" => answer(&mut out, &a),
                "--canonical" => write_document(
                    &mut out,
                    &Document {
                        declarations: space.declarations().clone(),
                        monomial: a.monomial().clone(),
                    },
                ),
                _ => witness(&mut out, &a),
            }
        }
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
