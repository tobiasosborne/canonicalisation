#![forbid(unsafe_code)]

use canonicalisation::{Canonicalisation, Generator, Sign, canonicalise};
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;
use std::{env, fs};

struct Action {
    word: Vec<usize>,
    label_count: usize,
    generators: Vec<Generator>,
}

fn natural(token: &str) -> Option<usize> {
    if token.is_empty() || !token.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    token.parse().ok()
}

fn next_natural<'a>(
    tokens: &mut impl Iterator<Item = &'a str>,
    field: &str,
) -> Result<usize, String> {
    let token = tokens.next().ok_or_else(|| format!("missing {field}"))?;
    natural(token).ok_or_else(|| format!("expected {field} as decimal digits within usize range"))
}

fn read_indices<'a>(
    tokens: &mut impl Iterator<Item = &'a str>,
    count: usize,
    field: &str,
) -> Result<Vec<usize>, String> {
    let mut indices = Vec::new();
    for _ in 0..count {
        indices.push(next_natural(tokens, field)?);
    }
    Ok(indices)
}

fn parse_action(source: &str) -> Result<Action, String> {
    let mut tokens = source.split_ascii_whitespace();
    if tokens.next() != Some("action-v1") {
        return Err("expected action-v1 header".into());
    }

    let word_len = next_natural(&mut tokens, "word length")?;
    let label_count = next_natural(&mut tokens, "alphabet size")?;
    let generator_count = next_natural(&mut tokens, "generator count")?;
    let word = read_indices(&mut tokens, word_len, "input label")?;

    let mut generators = Vec::new();
    for index in 0..generator_count {
        let negative = match tokens.next() {
            Some("+") => false,
            Some("-") => true,
            _ => return Err(format!("expected + or - for generator {index}")),
        };
        let positions = read_indices(&mut tokens, word_len, "position index")?;
        let labels = read_indices(&mut tokens, label_count, "label index")?;
        generators.push(Generator {
            negative,
            positions,
            labels,
        });
    }

    if tokens.next().is_some() {
        return Err("unexpected tokens after the last generator".into());
    }
    Ok(Action {
        word,
        label_count,
        generators,
    })
}

fn write_path(output: &mut impl Write, name: &str, path: &[usize]) -> io::Result<()> {
    write!(output, "{name} {}", path.len())?;
    for generator in path {
        write!(output, " {generator}")?;
    }
    writeln!(output)
}

fn write_proof(output: &mut impl Write, result: &Canonicalisation) -> io::Result<()> {
    let transporter = result.transporter();
    let opposite = result.opposite_transporter();
    let edges = result.discovery_edges();
    writeln!(output, "orbit-v1 {}", edges.len())?;
    for edge in edges {
        writeln!(output, "{} {}", edge.parent, edge.generator)?;
    }

    let sign = match result.sign() {
        Sign::Positive => '+',
        Sign::Negative => '-',
        Sign::Zero => '0',
    };
    write!(output, "result {sign}")?;
    for label in result.word() {
        write!(output, " {label}")?;
    }
    writeln!(output)?;

    write_path(output, "word", &transporter)?;
    if let Some(path) = opposite {
        write_path(output, "opposite", &path)?;
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let (Some(input), Some(budget), None) = (args.next(), args.next(), args.next()) else {
        return Err("usage: canon <input.action> <max-signed-states>".into());
    };
    let budget = budget
        .to_str()
        .and_then(natural)
        .ok_or("expected max-signed-states as decimal digits within usize range")?;
    let input = Path::new(&input);
    let source = fs::read_to_string(input)
        .map_err(|error| format!("cannot read {}: {error}", input.display()))?;
    let action = parse_action(&source)?;
    let result = canonicalise(&action.word, action.label_count, &action.generators, budget)
        .map_err(|error| error.to_string())?;

    let mut output = io::BufWriter::new(io::stdout().lock());
    write_proof(&mut output, &result)
        .and_then(|()| output.flush())
        .map_err(|error| format!("cannot write proof: {error}"))
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("canon: {error}");
            ExitCode::FAILURE
        }
    }
}
