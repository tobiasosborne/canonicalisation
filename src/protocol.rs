//! Text formats for signed actions, orbit proofs and paired wiring certificates.

use crate::{Canonicalisation, Generator, Sign, validate_action};
use std::io::{self, Write};

/// A word and the signed action supplied in an `action-v1` document.
#[derive(Debug, Eq, PartialEq)]
pub struct Action {
    /// The initial unsigned word, in position order.
    pub word: Vec<usize>,
    /// The size of the zero-based label alphabet.
    pub label_count: usize,
    /// The generators in the order used to index paths and discovery edges.
    pub generators: Vec<Generator>,
}

pub(crate) fn next_natural<'a>(
    tokens: &mut impl Iterator<Item = &'a str>,
    field: &str,
) -> Result<usize, String> {
    let token = tokens.next().ok_or_else(|| format!("missing {field}"))?;
    let invalid = || format!("expected {field} as decimal digits within usize range");
    if !token.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(invalid());
    }
    token.parse().map_err(|_| invalid())
}

pub(crate) fn read_indices<'a>(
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

/// Parses an `action-v1` document.
///
/// Tokens are separated by spaces, line feeds, carriage returns, tabs or form
/// feeds.
///
/// The returned action has the declared dimensions. Input label ranges and
/// permutation validity are checked when passed to [`crate::canonicalise`].
///
/// # Errors
///
/// Returns a diagnostic for an incorrect header, malformed or missing tokens,
/// numbers outside the `usize` range, or trailing tokens.
pub fn parse_action(source: &str) -> Result<Action, String> {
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

fn write_indices(output: &mut impl Write, indices: &[usize]) -> io::Result<()> {
    for index in indices {
        write!(output, " {index}")?;
    }
    Ok(())
}

/// Writes an action in `action-v1` format.
///
/// # Errors
///
/// Returns [`io::ErrorKind::InvalidInput`] before writing any bytes if the word
/// contains an out-of-range label or a generator is invalid. Propagates errors
/// from the writer, which may have received part of the document.
pub fn write_action(
    output: &mut impl Write,
    word: &[usize],
    label_count: usize,
    generators: &[Generator],
) -> io::Result<()> {
    validate_action(word, label_count, generators)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidInput, error))?;

    writeln!(
        output,
        "action-v1 {} {label_count} {}",
        word.len(),
        generators.len()
    )?;
    if let Some((first, rest)) = word.split_first() {
        write!(output, "{first}")?;
        write_indices(output, rest)?;
    }
    writeln!(output)?;

    for generator in generators {
        let sign = if generator.negative { '-' } else { '+' };
        write!(output, "{sign}")?;
        write_indices(output, &generator.positions)?;
        write_indices(output, &generator.labels)?;
        writeln!(output)?;
    }
    Ok(())
}

fn sign_token(sign: Sign) -> char {
    match sign {
        Sign::Positive => '+',
        Sign::Negative => '-',
        Sign::Zero => '0',
    }
}

fn write_path(output: &mut impl Write, name: &str, path: &[usize]) -> io::Result<()> {
    write!(output, "{name} {}", path.len())?;
    write_indices(output, path)?;
    writeln!(output)
}

/// Writes the result's discovery edges and transport paths in `orbit-v1` format.
///
/// To verify the certificate, supply the action used to produce the result.
///
/// # Errors
///
/// Propagates errors from the writer, which may have received part of the
/// certificate.
pub fn write_proof(output: &mut impl Write, result: &Canonicalisation) -> io::Result<()> {
    let transporter = result.transporter();
    let opposite = result.opposite_transporter();
    let edges = result.discovery_edges();
    writeln!(output, "orbit-v1 {}", edges.len())?;
    for edge in edges {
        writeln!(output, "{} {}", edge.parent, edge.generator)?;
    }

    write!(output, "result {}", sign_token(result.sign()))?;
    write_indices(output, result.word())?;
    writeln!(output)?;

    write_path(output, "word", &transporter)?;
    if let Some(path) = opposite {
        write_path(output, "opposite", &path)?;
    }
    Ok(())
}

/// Parses a `wiring-v1` document. The pair count determines the port count.
///
/// Call [`crate::paired::canonicalise`] to validate the bijection.
///
/// # Errors
///
/// Rejects a malformed header, overflowing counts, missing or invalid port
/// numbers and trailing tokens.
pub fn parse_wiring(source: &str) -> Result<Vec<usize>, String> {
    let mut tokens = source.split_ascii_whitespace();
    if tokens.next() != Some("wiring-v1") {
        return Err("expected wiring-v1 header".into());
    }
    let count = next_natural(&mut tokens, "pair count")?
        .checked_mul(2)
        .ok_or("port count overflow")?;
    let wiring = read_indices(&mut tokens, count, "right port")?;
    if tokens.next().is_some() {
        return Err("unexpected tokens after the last port".into());
    }
    Ok(wiring)
}

/// Writes a `paired-v1` certificate for an alternating-cycle normal form.
///
/// The witness is a position pullback and label pushforward. The sign of
/// the pullback is determined by the table. Both counts are unbounded.
///
/// # Errors
///
/// Propagates output errors. A failed write can leave a partial certificate.
pub fn write_paired_proof(
    output: &mut impl Write,
    result: &crate::paired::CanonicalWiring,
) -> io::Result<()> {
    let sig = result.signature();
    let witness = result.transporter();
    writeln!(output, "paired-v1")?;
    write_path(output, "parts", sig.parts())?;
    write!(output, "result {}", sign_token(result.sign()))?;
    write_indices(output, result.wiring())?;
    write!(output, "\npositions")?;
    write_indices(output, &witness.positions)?;
    write!(output, "\nlabels")?;
    write_indices(output, &witness.labels)?;
    writeln!(output, "\nstabiliser {}", sig.exact_stabiliser_order())?;
    writeln!(output, "orbit {}", sig.exact_orbit_size())
}
