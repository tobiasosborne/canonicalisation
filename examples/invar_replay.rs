//! Export a nondual hierarchy for independent reconstruction in Lean.
//!
//! `cargo run --release --example invar_replay -- 0,1,3 target/invar --four`
//! writes the marked sources, exact equations and their proof separately.

use canonicalisation::invar::{Case, Hierarchy, Identity, Options};
use canonicalisation::linear::{write_certificate, write_system};
use std::error::Error;
use std::fs::{File, create_dir_all};
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;

const USAGE: &str = "usage: invar_replay ORDERS DIRECTORY [--products | --four]";

fn write_word(out: &mut impl Write, factors: &[Vec<u8>]) -> io::Result<()> {
    write!(out, " {}", factors.len())?;
    for factor in factors {
        write!(out, " {}", factor.len())?;
        for name in factor {
            write!(out, " {name}")?;
        }
    }
    writeln!(out)
}

fn sources(h: &Hierarchy, out: &mut impl Write) -> io::Result<()> {
    let stages = h.stages();
    writeln!(out, "covariant-v1 {} {}", h.columns().len(), stages.len())?;
    for column in h.columns() {
        // A different connected component starts its dummy names at zero.
        let mut factors = Vec::new();
        let mut offset = 0;
        for part in column.parts() {
            for factor in part.contraction().factors() {
                factors.push(factor.iter().map(|name| offset + name).collect());
            }
            offset += (part.case().slots() / 2) as u8;
        }
        write!(out, "column")?;
        write_word(out, &factors)?;
    }
    for rows in stages {
        writeln!(out, "stage {}", rows.len())?;
        for row in rows {
            let source = &row.source;
            match source.identity() {
                Identity::Cyclic { factor } => write!(out, "cyclic {factor}")?,
                Identity::Bianchi { factor, first_pair } => {
                    write!(out, "bianchi {factor} {}", u8::from(first_pair))?;
                }
                Identity::Commutator { factor, position } => {
                    write!(out, "commute {factor} {position}")?;
                }
                Identity::Dimension { dimension } => write!(out, "dimension {dimension}")?,
            }
            let word = source.word();
            let mut rest = word.as_slice();
            let mut factors = Vec::new();
            for &k in source.case().orders() {
                let (factor, tail) = rest.split_at(4 + usize::from(k));
                factors.push(factor.to_vec());
                rest = tail;
            }
            write_word(out, &factors)?;
        }
    }
    out.flush()
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [orders, directory, tail @ ..] = args.as_slice() else {
        return Err(USAGE.into());
    };
    let mut options = Options::default();
    match tail {
        [] => {}
        [flag] if flag == "--products" => options.products = true,
        [flag] if flag == "--four" => {
            options.products = true;
            options.dimension = Some(4);
        }
        _ => return Err(USAGE.into()),
    }
    let case: Case = orders.parse()?;
    if case.is_dual() {
        return Err("only ordinary (nondual) cases are supported".into());
    }
    let h = Hierarchy::new(&[case], options)?;
    let system = h.system();
    let quotient = system.solve();
    let base = PathBuf::from(directory);
    create_dir_all(&base)?;
    let file = |name| File::create(base.join(name)).map(BufWriter::new);
    sources(&h, &mut file("sources")?)?;
    let mut equations = file("equations")?;
    write_system(&mut equations, &system)?;
    equations.flush()?;
    let mut proof = file("proof")?;
    write_certificate(&mut proof, quotient.certificate())?;
    proof.flush()?;
    println!(
        "{} columns, {} rows, ranks {:?}",
        system.columns(),
        system.rows(),
        quotient.ranks()
    );
    Ok(())
}
