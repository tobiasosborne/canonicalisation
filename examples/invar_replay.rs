//! Export a nondual hierarchy for independent reconstruction in Lean.
//!
//! `cargo run --release --example invar_replay -- 0,1,3 target/invar --four`
//! writes the marked sources, exact equations and their proof separately.
//! Use `--metrics` in place of `--four` for the additional matrix of
//! evaluations of the free columns on polynomial metrics.

use canonicalisation::invar::{Case, Geometry, Hierarchy, METRIC_MODULUS, Options};
use canonicalisation::linear::{write_certificate, write_system};
use std::error::Error;
use std::fs::{File, create_dir_all};
use std::io::{BufWriter, Write};
use std::path::PathBuf;

const USAGE: &str = "usage: invar_replay ORDERS DIRECTORY [--products | --four | --metrics]";

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [orders, directory, tail @ ..] = args.as_slice() else {
        return Err(USAGE.into());
    };
    let mut options = Options::default();
    let metrics = tail == ["--metrics"];
    match tail {
        [] => {}
        [flag] if flag == "--products" => options.products = true,
        [flag] if flag == "--four" || metrics => {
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
    let mut sources = file("sources")?;
    h.write_marked(&mut sources)?;
    sources.flush()?;
    let mut equations = file("equations")?;
    write_system(&mut equations, &system)?;
    equations.flush()?;
    let mut proof = file("proof")?;
    write_certificate(&mut proof, quotient.certificate())?;
    proof.flush()?;
    if metrics {
        let mut out = file("samples")?;
        let ids: Vec<_> = quotient.basis().collect();
        writeln!(out, "evaluations-v1 {METRIC_MODULUS} {}", ids.len())?;
        write!(out, "columns")?;
        for i in &ids {
            write!(out, " {i}")?;
        }
        writeln!(out)?;
        let order = h
            .cases()
            .iter()
            .flat_map(Case::orders)
            .max()
            .copied()
            .unwrap_or(0);
        for i in 0..ids.len() {
            let seed = 100 + i as u64;
            let metric = Geometry::random(4, usize::from(order), seed)?;
            write!(out, "sample {seed}")?;
            for &j in &ids {
                let value = metric
                    .evaluate_monomial(&h.columns()[j])
                    .ok_or("metric evaluator exceeded its component limit")?;
                write!(out, " {value}")?;
            }
            writeln!(out)?;
        }
        out.flush()?;
    }
    println!(
        "{} columns, {} rows, ranks {:?}",
        system.columns(),
        system.rows(),
        quotient.ranks()
    );
    Ok(())
}
