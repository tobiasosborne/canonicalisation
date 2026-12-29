//! Canonicalises a `tensor-v1` monomial, or writes a `coset-v1` certificate.

#![forbid(unsafe_code)]

use canonicalisation::coset::write_certificate;
use canonicalisation::protocol::write_action;
use canonicalisation::tensor::{
    Algebra, Canonical, Document, Monomial, Space, TensorError, parse_document, write_answer,
    write_document,
};
use std::ffi::OsString;
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

const USAGE: &str =
    "usage: canon-tensor [--answer | --canonical | --show] <input.tensor> <max-nodes>
       canon-tensor --action <input.tensor>";

/// Returns the complete output, so that a failure leaves none.
fn run() -> Result<Vec<u8>, String> {
    let mut args: Vec<OsString> = env::args_os().skip(1).collect();
    let mode = match args.first().and_then(|arg| arg.to_str()) {
        Some(mode) if mode.starts_with("--") => {
            let mode = mode.to_owned();
            args.remove(0);
            mode
        }
        _ => "--certify".into(),
    };
    let budget = if mode == "--action" {
        0
    } else {
        args.pop()
            .filter(|_| args.len() == 1)
            .ok_or(USAGE)?
            .to_str()
            .filter(|token| token.bytes().all(|byte| byte.is_ascii_digit()))
            .and_then(|token| token.parse().ok())
            .ok_or("expected max-nodes as decimal digits within usize range")?
    };
    let [input] = &args[..] else {
        return Err(USAGE.into());
    };
    let input = Path::new(input);
    let source = fs::read_to_string(input)
        .map_err(|error| format!("cannot read {}: {error}", input.display()))?;
    let Document {
        declarations,
        monomial,
    } = parse_document(&source)?;

    let failed = |error: TensorError| error.to_string();
    let space = Space::new(declarations).map_err(failed)?;
    let mut output = Vec::new();
    match &mode[..] {
        "--certify" => {
            let result = space.certify(&monomial, budget).map_err(failed)?;
            write_certificate(&mut output, result.certificate())
        }
        "--action" => {
            let action = space.compile(&monomial).map_err(failed)?;
            write_action(
                &mut output,
                &action.word,
                action.label_count,
                &action.generators,
            )
        }
        "--answer" => {
            let result = space.canonicalise(&monomial, budget).map_err(failed)?;
            write_answer(&mut output, &result)
        }
        "--canonical" => {
            let result = space.canonicalise(&monomial, budget).map_err(failed)?;
            let document = Document {
                monomial: result.monomial().clone(),
                declarations: space.declarations().clone(),
            };
            write_document(&mut output, &document)
        }
        "--show" => {
            let result = space.canonicalise(&monomial, budget).map_err(failed)?;
            let algebra = Algebra::numbered(space.declarations().clone()).map_err(failed)?;
            show(&mut output, &algebra, &monomial, &result)
        }
        _ => return Err(USAGE.into()),
    }
    .map_err(|error| format!("cannot write result: {error}"))?;
    Ok(output)
}

/// Describes a result for a person.
fn show(
    output: &mut impl Write,
    algebra: &Algebra,
    monomial: &Monomial,
    result: &Canonical,
) -> io::Result<()> {
    writeln!(output, "input       {}", algebra.write(monomial))?;
    let text = algebra.write_signed(result.sign(), result.monomial());
    writeln!(output, "canonical   {text}")?;
    writeln!(output, "moves       {}", result.group_order())?;
    writeln!(output, "symmetries  {}", result.stabiliser_order())?;
    writeln!(output, "method      {:?}", result.method())?;
    writeln!(
        output,
        "slots of the normal order that each generator moves"
    )?;
    for symmetry in result.symmetries() {
        write!(output, "  {}", if symmetry.negative { '-' } else { '+' })?;
        for (from, to) in &symmetry.slots {
            write!(output, " {from}>{to}")?;
        }
        if symmetry.slots.is_empty() {
            for (from, to) in &symmetry.factors {
                write!(output, " factor {from}>{to}")?;
            }
        }
        writeln!(output)?;
    }
    Ok(())
}

fn main() -> ExitCode {
    let written = run().and_then(|output| {
        let mut stdout = io::stdout().lock();
        stdout
            .write_all(&output)
            .and_then(|()| stdout.flush())
            .map_err(|error| format!("cannot write result: {error}"))
    });
    match written {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("canon-tensor: {error}");
            ExitCode::FAILURE
        }
    }
}
