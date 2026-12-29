//! Solves sparse linear equations over the rationals and checks the evidence.

#![forbid(unsafe_code)]

use canonicalisation::linear::{
    Comparison, Prover, System, Vector, check_system, read_answers, read_certificate, read_rows,
    read_system, read_vectors, write_answers, write_certificate, write_rows, write_vectors,
};
use std::env;
use std::ffi::OsStr;
use std::fs::File;
use std::io::{self, BufReader, Write};
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "usage: canon-linear solve <system>
       canon-linear check <system> <proof>
       canon-linear rows <system>
       canon-linear expand <system> <rows>
       canon-linear basis <system>
       canon-linear reduce <system> <vectors>
       canon-linear compare <system> <vectors>
       canon-linear check-answer <system> <vectors> <answer>";

/// Opens a file and adds its name to a diagnostic of the reader.
fn read<T>(
    path: &OsStr,
    f: impl FnOnce(BufReader<File>) -> Result<T, String>,
) -> Result<T, String> {
    let name = Path::new(path).display();
    let file = File::open(path).map_err(|e| format!("cannot read {name}: {e}"))?;
    f(BufReader::new(file)).map_err(|e| format!("{name}: {e}"))
}

fn queries(path: &OsStr, system: &System) -> Result<Vec<Vector>, String> {
    read(path, |input| read_vectors(input, system.columns()))
}

fn join(numbers: impl Iterator<Item = usize>) -> String {
    let numbers: Vec<_> = numbers.map(|n| n.to_string()).collect();
    numbers.join(" ")
}

/// Returns the complete output, so that a failure leaves none.
fn run() -> Result<Vec<u8>, String> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let Some((mode, paths)) = args.split_first() else {
        return Err(USAGE.into());
    };
    let mut output = Vec::new();
    match (mode.to_str(), paths) {
        (Some("solve"), [system]) => {
            let quotient = read(system, read_system)?.solve();
            write_certificate(&mut output, quotient.certificate())
        }
        (Some("check"), [system, proof]) => {
            let certificate = read(proof, read_certificate)?;
            let (columns, ranks) = read(system, |input| check_system(input, &certificate))?;
            let dimensions = join(ranks.iter().map(|rank| columns - rank));
            let ranks = join(ranks.iter().copied());
            writeln!(output, "verified rank {ranks} dimension {dimensions}")
        }
        (Some("rows"), [system]) => {
            let quotient = read(system, read_system)?.solve();
            let pivots = &quotient.certificate().pivots;
            let mut rows: Vec<_> = pivots.iter().map(|pivot| pivot.0).collect();
            rows.sort_unstable();
            write_rows(&mut output, &rows)
        }
        (Some("expand"), [system, rows]) => {
            let system = read(system, read_system)?;
            let rows = read(rows, read_rows)?;
            let quotient = system.solve_from_rows(&rows).map_err(|e| e.to_string())?;
            write_certificate(&mut output, quotient.certificate())
        }
        (Some("basis"), [system]) => {
            let quotient = read(system, read_system)?.solve();
            let mut lines = quotient.basis();
            lines.try_for_each(|column| writeln!(output, "{column}"))
        }
        (Some("reduce"), [system, vectors]) => {
            let system = read(system, read_system)?;
            let vectors = queries(vectors, &system)?;
            let quotient = system.solve();
            let forms: Result<Vec<_>, _> =
                vectors.iter().map(|v| quotient.normal_form(v)).collect();
            let forms = forms.map_err(|e| e.to_string())?;
            write_vectors(&mut output, system.columns(), &forms)
        }
        (Some("compare"), [system, vectors]) => {
            let system = read(system, read_system)?;
            let vectors = queries(vectors, &system)?;
            let quotient = system.solve();
            let prover = Prover::new(&system, &quotient).map_err(|e| e.to_string())?;
            let answers = vectors.iter().map(|v| prover.compare(v, &Vector::zero()));
            let answers = answers.collect::<Result<Vec<_>, _>>();
            write_answers(&mut output, &answers.map_err(|e| e.to_string())?)
        }
        (Some("check-answer"), [system, vectors, answers]) => {
            let system = read(system, read_system)?;
            let vectors = queries(vectors, &system)?;
            let answers = read(answers, read_answers)?;
            if vectors.len() != answers.len() {
                return Err(format!(
                    "expected {} answers, found {}",
                    vectors.len(),
                    answers.len()
                ));
            }
            let zero = Vector::zero();
            let mut pairs = vectors.iter().zip(&answers);
            if let Some(i) = pairs.position(|(v, answer)| !answer.check(&system, v, &zero)) {
                return Err(format!("answer {i} is not valid"));
            }
            let equal = answers.iter().filter(|a| matches!(a, Comparison::Equal(_)));
            let equal = equal.count();
            let different = answers.len() - equal;
            writeln!(output, "verified {equal} equal {different} different")
        }
        _ => return Err(USAGE.into()),
    }
    .map_err(|e| e.to_string())?;
    Ok(output)
}

fn main() -> ExitCode {
    let result = run().and_then(|output| {
        let mut stdout = io::stdout().lock();
        let written = stdout.write_all(&output).and_then(|()| stdout.flush());
        written.map_err(|e| e.to_string())
    });
    if let Err(error) = result {
        eprintln!("canon-linear: {error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
