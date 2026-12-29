//! The `tensor-v1` text format.

use std::io::{self, Write};

use super::{Canonical, Declarations, Factor, Grade, Metric, Monomial, Name, TensorKind};
use crate::Sign;
use crate::blocks::SlotMove;
use crate::protocol::{next_natural, read_indices};

/// The contents of a `tensor-v1` file.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Document {
    /// The index types, tensors and names.
    pub declarations: Declarations,
    /// The product.
    pub monomial: Monomial,
}

/// Parses a `tensor-v1` document.
///
/// Tokens are separated as in [`parse_action`](crate::protocol::parse_action).
/// This checks the grammar only. [`Space::new`](super::Space::new) and the
/// solvers check the contents.
///
/// # Errors
///
/// Returns a diagnostic for an incorrect header, malformed or missing tokens,
/// numbers outside the `usize` range, unknown tensors, or trailing tokens.
pub fn parse_document(source: &str) -> Result<Document, String> {
    let mut tokens = source.split_ascii_whitespace();
    let tokens = &mut tokens;
    if tokens.next() != Some("tensor-v1") {
        return Err("expected tensor-v1 header".into());
    }

    let mut types = Vec::new();
    let mut pairs = Vec::new();
    for _ in 0..section(tokens, "types")? {
        types.push(match tokens.next() {
            Some("+") => Metric::Symmetric,
            Some("-") => Metric::Antisymmetric,
            Some("0") => Metric::None,
            _ => return Err("expected +, - or 0 for a metric".into()),
        });
        pairs.push(next_natural(tokens, "pair count")?);
    }

    let mut kinds = Vec::new();
    for _ in 0..section(tokens, "kinds")? {
        let ordered = choice(tokens, ["commuting", "ordered"])?;
        let grade = if sign(tokens)? {
            Grade::Odd
        } else {
            Grade::Even
        };
        let rank = next_natural(tokens, "rank")?;
        let slots = read_indices(tokens, rank, "slot type")?;
        let mut moves = Vec::new();
        for _ in 0..next_natural(tokens, "slot move count")? {
            moves.push(SlotMove {
                negative: sign(tokens)?,
                positions: read_indices(tokens, rank, "position index")?,
            });
        }
        kinds.push(TensorKind {
            slots,
            moves,
            grade,
            ordered,
        });
    }

    let mut names = Vec::new();
    for _ in 0..section(tokens, "names")? {
        names.push(Name {
            component: choice(tokens, ["free", "fixed"])?,
            index_type: next_natural(tokens, "name type")?,
        });
    }

    let mut factors = Vec::new();
    for _ in 0..section(tokens, "factors")? {
        let kind = next_natural(tokens, "factor kind")?;
        let rank = kinds
            .get(kind)
            .ok_or_else(|| format!("factor is the undeclared tensor {kind}"))?
            .slots
            .len();
        factors.push(Factor {
            kind,
            labels: read_indices(tokens, rank, "label")?,
        });
    }
    if tokens.next().is_some() {
        return Err("unexpected tokens after the last factor".into());
    }
    Ok(Document {
        declarations: Declarations {
            types,
            kinds,
            names,
        },
        monomial: Monomial { pairs, factors },
    })
}

fn section<'a>(tokens: &mut impl Iterator<Item = &'a str>, name: &str) -> Result<usize, String> {
    if tokens.next() != Some(name) {
        return Err(format!("expected {name}"));
    }
    next_natural(tokens, &format!("number of {name}"))
}

/// Returns whether the second word was given.
fn choice<'a>(
    tokens: &mut impl Iterator<Item = &'a str>,
    words: [&str; 2],
) -> Result<bool, String> {
    let token = tokens.next();
    if token == Some(words[0]) {
        Ok(false)
    } else if token == Some(words[1]) {
        Ok(true)
    } else {
        Err(format!("expected {} or {}", words[0], words[1]))
    }
}

fn sign<'a>(tokens: &mut impl Iterator<Item = &'a str>) -> Result<bool, String> {
    choice(tokens, ["+", "-"])
}

fn write_row(
    output: &mut impl Write,
    head: impl std::fmt::Display,
    rest: &[usize],
) -> io::Result<()> {
    write!(output, "{head}")?;
    for number in rest {
        write!(output, " {number}")?;
    }
    writeln!(output)
}

/// Writes declarations and a monomial in `tensor-v1` format.
///
/// # Errors
///
/// Returns [`io::ErrorKind::InvalidInput`] before writing any bytes if the
/// number of pair counts, a factor's tensor, its rank or the length of a slot
/// move does not fit the declarations. Propagates errors from the writer.
pub fn write_document(output: &mut impl Write, document: &Document) -> io::Result<()> {
    let Document {
        declarations,
        monomial,
    } = document;
    let readable = monomial.pairs.len() == declarations.types.len()
        && declarations.kinds.iter().all(|kind| {
            kind.moves
                .iter()
                .all(|slot_move| slot_move.positions.len() == kind.slots.len())
        })
        && monomial.factors.iter().all(|factor| {
            declarations
                .kinds
                .get(factor.kind)
                .is_some_and(|kind| kind.slots.len() == factor.labels.len())
        });
    if !readable {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "the monomial does not fit its declarations",
        ));
    }

    let sign = |negative| if negative { '-' } else { '+' };
    writeln!(output, "tensor-v1\ntypes {}", declarations.types.len())?;
    for (metric, pairs) in declarations.types.iter().zip(&monomial.pairs) {
        let metric = metric.exchange().map_or('0', sign);
        writeln!(output, "{metric} {pairs}")?;
    }
    writeln!(output, "kinds {}", declarations.kinds.len())?;
    for kind in &declarations.kinds {
        let order = if kind.ordered { "ordered" } else { "commuting" };
        write!(
            output,
            "{order} {} {}",
            sign(kind.is_odd()),
            kind.slots.len()
        )?;
        write_row(output, "", &[&kind.slots[..], &[kind.moves.len()]].concat())?;
        for slot_move in &kind.moves {
            write_row(output, sign(slot_move.negative), &slot_move.positions)?;
        }
    }
    writeln!(output, "names {}", declarations.names.len())?;
    for name in &declarations.names {
        let role = if name.component { "fixed" } else { "free" };
        writeln!(output, "{role} {}", name.index_type)?;
    }
    writeln!(output, "factors {}", monomial.factors.len())?;
    for factor in &monomial.factors {
        write_row(output, factor.kind, &factor.labels)?;
    }
    Ok(())
}

/// Writes a result on one line, for comparison with other programs.
///
/// The line has the sign as `+`, `-` or `0`, the orders of the group and of
/// the stabiliser, the number of factors with the tensor of each, and the
/// number of slots with the label of each.
///
/// # Errors
///
/// Propagates errors from the writer.
pub fn write_answer(output: &mut impl Write, result: &Canonical) -> io::Result<()> {
    let sign = match result.sign() {
        Sign::Positive => '+',
        Sign::Negative => '-',
        Sign::Zero => '0',
    };
    let kinds: Vec<_> = result
        .monomial()
        .factors
        .iter()
        .map(|factor| factor.kind)
        .collect();
    let word = result.word();
    write!(
        output,
        "{sign} {} {} {}",
        result.group_order(),
        result.stabiliser_order(),
        kinds.len()
    )?;
    for number in kinds.iter().chain([&word.len()]).chain(word) {
        write!(output, " {number}")?;
    }
    writeln!(output)
}
