//! Solves all relations between Riemann scalars and compares with characters.
//!
//! `cargo run --release --example invar -- 0,1,3 --four` prints one line of
//! comma separated values for each system, with processor independent sizes
//! and elapsed seconds. Without cases it runs a selection up to order ten.
//!
//! `--graded` drops the terms with more curvatures, so a case stands alone.
//! `--four` includes products and the identities of dimension four, and
//! `--all` also tries every one of those identities.

use canonicalisation::invar::{Case, Hierarchy, Options, Reduction, Stage, scalars};
use canonicalisation::linear::verify;
use std::error::Error;
use std::time::Instant;

const SELECTION: [(&str, &str); 9] = [
    ("0,1,3", ""),
    ("0,1,3", "--four"),
    ("0,0,0,2", "--four"),
    ("1,3*", "--four"),
    ("6", ""),
    ("8", "--graded"),
    ("4,4", "--graded"),
    ("2,2,2", "--graded"),
    ("1,1,1,1", "--graded"),
];

fn options(flag: &str) -> Option<Options> {
    let mut options = Options::default();
    match flag {
        "" => {}
        "--graded" => options.remainder = false,
        "--four" | "--all" => {
            options.products = true;
            options.dimension = Some(4);
            options.exhaustive = flag == "--all";
        }
        _ => return None,
    }
    Some(options)
}

fn measure(case: &Case, flag: &str) -> Result<(), Box<dyn Error>> {
    let options = options(flag).ok_or("expected --graded, --four or --all")?;
    let start = Instant::now();
    let hierarchy = Hierarchy::new(std::slice::from_ref(case), options)?;
    let collected = start.elapsed();
    let start = Instant::now();
    let reduction = Reduction::from_hierarchy(hierarchy);
    let solved = start.elapsed();
    let hierarchy = reduction.hierarchy();
    let last = Stage::ALL[hierarchy.stages().len()];
    let certificate = reduction
        .quotient(last)
        .ok_or("no equations")?
        .certificate();
    let start = Instant::now();
    verify(reduction.system(), certificate)?;
    let verified = start.elapsed();
    // Compare the whole space with characters. Without products, multiply out.
    let basis = reduction.basis(last)?;
    let expected: u64 = (hierarchy.cases().iter())
        .map(|case| match options.products {
            true => scalars(case, Stage::Commute, options.dimension),
            false => canonicalisation::invar::connected_scalars(case, Stage::Commute),
        })
        .sum();
    if basis.len() as u64 != expected {
        return Err(format!("{case}: {} scalars, expected {expected}", basis.len()).into());
    }
    let own = |m: &&&_| canonicalisation::invar::Monomial::case(m).as_ref() == Some(case);
    println!(
        "\"{case}\",{},{},{},{},{},{},{:.3},{:.3},{:.3}",
        flag.trim_start_matches('-'),
        hierarchy.cases().len(),
        hierarchy.columns().len(),
        hierarchy.rows().len(),
        basis.len(),
        basis.iter().filter(own).count(),
        collected.as_secs_f64(),
        solved.as_secs_f64(),
        verified.as_secs_f64()
    );
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let flag = arguments
        .iter()
        .find(|a| a.starts_with("--"))
        .map_or("", |a| a);
    let cases: Vec<&String> = arguments.iter().filter(|a| !a.starts_with("--")).collect();
    println!("case,mode,cases,scalars,relations,basis,own,collect,solve,verify");
    if cases.is_empty() {
        for (case, flag) in SELECTION {
            measure(&case.parse()?, flag)?;
        }
    }
    for case in cases {
        measure(&case.parse()?, flag)?;
    }
    Ok(())
}
