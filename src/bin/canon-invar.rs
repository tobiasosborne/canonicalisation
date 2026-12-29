//! Counts, reduces and compares scalars of the curvature and its derivatives.

#![forbid(unsafe_code)]

use canonicalisation::invar::{
    Case, Evidence, Expression, Hierarchy, Monomial, Options, Reduction, Stage, connected_scalars,
    scalars,
};
use canonicalisation::linear::{write_certificate, write_system};
use std::env;
use std::fmt::Write as _;
use std::fs::{File, create_dir_all};
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::process::ExitCode;

const USAGE: &str = "usage: canon-invar table <order>
       canon-invar count <case>...
       canon-invar solve <case>
       canon-invar basis <case>
       canon-invar reduce <expression>
       canon-invar compare <expression> <expression>
       canon-invar export <case> <directory>
       canon-invar marked <case>
options: --dimension <d>  impose the identities of dimension d
         --exhaustive     and try every one of them
         --stage <stage>  slots, cyclic, bianchi, commute or dimension
         --products       include products of scalars
         --graded         drop terms with more curvatures from commutators";

/// The arguments, with the options taken out.
#[derive(Default)]
struct Request {
    arguments: Vec<String>,
    options: Options,
    stage: Option<Stage>,
}

impl Request {
    fn read(input: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut request = Self::default();
        let mut input = input;
        while let Some(argument) = input.next() {
            let mut value = || input.next().ok_or(format!("{argument} needs a value"));
            match argument.as_str() {
                "--dimension" => {
                    let text = value()?;
                    let dimension = text.parse();
                    let dimension = dimension.map_err(|_| format!("bad dimension `{text}`"))?;
                    request.options.dimension = Some(dimension);
                    request.options.products = true;
                }
                "--stage" => request.stage = Some(value()?.parse().map_err(text)?),
                "--exhaustive" => request.options.exhaustive = true,
                "--products" => request.options.products = true,
                "--graded" => request.options.remainder = false,
                option if option.starts_with("--") => {
                    return Err(format!("unknown option {option}\n{USAGE}"));
                }
                _ => request.arguments.push(argument),
            }
        }
        if request.options.exhaustive && request.options.dimension.is_none() {
            return Err("--exhaustive needs --dimension".into());
        }
        Ok(request)
    }

    /// The requested stage, or the last one.
    fn stage(&self) -> Stage {
        self.stage.unwrap_or(match self.options.dimension {
            Some(_) => Stage::Dimension,
            None => Stage::Commute,
        })
    }

    /// Solves the cases of some expressions, with products if there are any.
    fn reduction(&self, expressions: &[&Expression]) -> Result<Reduction, String> {
        let mut options = self.options;
        let mut scalars = expressions.iter().flat_map(|e| e.terms());
        options.products |= scalars.any(|(scalar, _)| scalar.parts().len() > 1);
        let cases = Reduction::cases_of(expressions.iter().copied());
        Reduction::new(&cases, options).map_err(text)
    }
}

fn text(error: impl ToString) -> String {
    error.to_string()
}

fn parse<T: std::str::FromStr<Err: ToString>>(argument: &str) -> Result<T, String> {
    argument.parse().map_err(text)
}

/// Counts from characters, for connected scalars and with products.
fn count(cases: &[Case], dimension: Option<usize>) -> String {
    const GENERAL: [Stage; 4] = [Stage::Slots, Stage::Cyclic, Stage::Bianchi, Stage::Commute];
    let mut out = format!("{:16}{:>10}", "case", "all");
    for stage in GENERAL {
        let _ = write!(out, "{:>10}", stage.to_string());
    }
    let _ = write!(out, "{:>10}", "products");
    if let Some(d) = dimension {
        let _ = write!(out, "{:>10}", format!("d={d}"));
    }
    out.push('\n');
    for case in cases {
        let total = scalars(case, Stage::Commute, None);
        let _ = write!(out, "{:16}", case.to_string());
        let _ = write!(out, "{:>10}", scalars(case, Stage::Slots, None));
        for stage in GENERAL {
            let _ = write!(out, "{:>10}", connected_scalars(case, stage));
        }
        let products = total - connected_scalars(case, Stage::Commute);
        let _ = write!(out, "{products:>10}");
        if dimension.is_some() {
            let _ = write!(out, "{:>10}", scalars(case, Stage::Commute, dimension));
        }
        out.push('\n');
    }
    out
}

/// Counts from explicit relations.
fn solve(reduction: &Reduction) -> Result<String, String> {
    let hierarchy = reduction.hierarchy();
    let rows: Vec<usize> = hierarchy.stages().iter().map(|rows| rows.len()).collect();
    let stages = &Stage::ALL[..=rows.len()];
    let mut out = format!("{} scalars", hierarchy.columns().len());
    for (stage, rows) in stages[1..].iter().zip(&rows) {
        let _ = write!(out, ", {rows} {stage}");
    }
    let _ = write!(out, " relations\n{:16}{:10}", "case", "");
    for stage in stages {
        let _ = write!(out, "{:>10}", stage.to_string());
    }
    out.push('\n');
    let bases = stages
        .iter()
        .map(|&s| reduction.basis(s))
        .collect::<Result<Vec<_>, _>>();
    let bases = bases.map_err(text)?;
    for case in hierarchy.cases() {
        for (name, connected) in [("connected", true), ("products", false)] {
            let kind = |m: &&&Monomial| {
                (m.parts().len() == 1) == connected && m.case().as_ref() == Some(case)
            };
            let numbers: Vec<usize> = bases
                .iter()
                .map(|basis| basis.iter().filter(kind).count())
                .collect();
            if numbers[0] == 0 {
                continue;
            }
            let _ = write!(out, "{:16}{name:10}", case.to_string());
            for number in numbers {
                let _ = write!(out, "{number:>10}");
            }
            out.push('\n');
        }
    }
    Ok(out)
}

fn compare(evidence: &Evidence) -> String {
    let mut out = String::new();
    match evidence {
        Evidence::Equal(rows) => {
            let _ = writeln!(
                out,
                "equal, the difference is a sum of {} relations",
                rows.len()
            );
            for (coefficient, source) in rows {
                let _ = writeln!(out, "{coefficient} {source}");
            }
        }
        Evidence::Different(values) => {
            let _ = writeln!(
                out,
                "different, all relations vanish at these values and the difference is 1"
            );
            for (scalar, value) in values {
                let _ = writeln!(out, "{value} {scalar}");
            }
        }
    }
    out
}

/// Writes the equations, their solution, and the meaning of each number.
fn export(reduction: &Reduction, directory: &Path) -> io::Result<()> {
    create_dir_all(directory)?;
    let file = |name| File::create(directory.join(name)).map(BufWriter::new);
    let hierarchy = reduction.hierarchy();
    let mut out = file("columns")?;
    for column in hierarchy.columns() {
        writeln!(out, "{column}")?;
    }
    out.flush()?;
    let mut out = file("sources")?;
    for row in hierarchy.rows() {
        writeln!(out, "{}", row.source)?;
    }
    out.flush()?;
    let mut out = file("system")?;
    write_system(&mut out, reduction.system())?;
    out.flush()?;
    let last = Stage::ALL[reduction.system().stages().len()];
    let quotient = reduction.quotient(last).expect("the last stage");
    let mut out = file("proof")?;
    write_certificate(&mut out, quotient.certificate())?;
    out.flush()
}

/// Returns the complete output, so that a failure leaves none.
fn run() -> Result<String, String> {
    let request = Request::read(env::args().skip(1))?;
    let arguments: Vec<&str> = request.arguments.iter().map(String::as_str).collect();
    let solved = |case: &str| {
        let case: Case = parse(case)?;
        Reduction::new(&[case], request.options).map_err(text)
    };
    match arguments[..] {
        ["table", order] => {
            let order = order.parse().map_err(|_| format!("bad order `{order}`"))?;
            let cases = Case::of_order(order).map_err(text)?;
            Ok(count(&cases, request.options.dimension))
        }
        ["count", ref cases @ ..] if !cases.is_empty() => {
            let cases: Vec<Case> = cases.iter().map(|c| parse(c)).collect::<Result<_, _>>()?;
            Ok(count(&cases, request.options.dimension))
        }
        ["solve", case] => solve(&solved(case)?),
        ["basis", case] => {
            let reduction = solved(case)?;
            let basis = reduction.basis(request.stage()).map_err(text)?;
            Ok(basis.iter().map(|scalar| format!("{scalar}\n")).collect())
        }
        ["reduce", expression] => {
            let expression = parse(expression)?;
            let reduction = request.reduction(&[&expression])?;
            let form = reduction
                .reduce(&expression, request.stage())
                .map_err(text)?;
            Ok(format!("{form}\n"))
        }
        ["compare", left, right] => {
            let (left, right) = (parse(left)?, parse(right)?);
            let reduction = request.reduction(&[&left, &right])?;
            let evidence = reduction.compare(&left, &right, request.stage());
            Ok(compare(&evidence.map_err(text)?))
        }
        ["marked", case] => {
            let hierarchy = Hierarchy::new(&[parse(case)?], request.options).map_err(text)?;
            let mut out = Vec::new();
            hierarchy.write_marked(&mut out).map_err(text)?;
            String::from_utf8(out).map_err(text)
        }
        ["export", case, directory] => {
            let reduction = solved(case)?;
            let path = Path::new(directory);
            export(&reduction, path).map_err(|e| format!("cannot write to {directory}: {e}"))?;
            Ok(String::new())
        }
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    let result = run().and_then(|output| {
        let mut stdout = io::stdout().lock();
        let written = stdout.write_all(output.as_bytes());
        written.and_then(|()| stdout.flush()).map_err(text)
    });
    if let Err(error) = result {
        eprintln!("canon-invar: {error}");
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
