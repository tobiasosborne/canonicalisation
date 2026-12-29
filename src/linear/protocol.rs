//! Text formats for systems, certificates, vectors and answers.
//!
//! The [guide](../../docs/linear.md) describes them. Tokens are separated by
//! ASCII whitespace and line breaks carry no meaning. Readers reject anything
//! that a writer would not produce, except for fractions that are not reduced.

use super::{Certificate, Checker, Comparison, Rational, Rule, System, Vector};
use std::fmt::Display;
use std::io::{self, BufRead, Write};
use std::str::FromStr;

/// Reads tokens without holding the whole input.
struct Tokens<R> {
    input: R,
    token: Vec<u8>,
}

impl<R: BufRead> Tokens<R> {
    fn new(input: R, header: &str) -> Result<Self, String> {
        let mut tokens = Self {
            input,
            token: Vec::new(),
        };
        tokens.keyword(header)?;
        Ok(tokens)
    }

    /// Returns an empty token at the end of the input.
    fn next(&mut self) -> Result<&str, String> {
        self.token.clear();
        loop {
            let chunk = self.input.fill_buf().map_err(|e| e.to_string())?;
            if chunk.is_empty() {
                break;
            }
            let start = if self.token.is_empty() {
                let space = chunk.iter().take_while(|b| b.is_ascii_whitespace());
                space.count()
            } else {
                0
            };
            let rest = &chunk[start..];
            let size = rest.iter().take_while(|b| !b.is_ascii_whitespace()).count();
            self.token.extend_from_slice(&rest[..size]);
            let (complete, used) = (size < rest.len(), start + size);
            self.input.consume(used);
            if complete {
                break;
            }
        }
        std::str::from_utf8(&self.token).map_err(|_| "input is not text".into())
    }

    fn keyword(&mut self, expected: &str) -> Result<(), String> {
        let token = self.next()?;
        if token == expected {
            Ok(())
        } else {
            Err(format!("expected {expected}, found {token:?}"))
        }
    }

    fn number<T: FromStr>(&mut self, name: &str) -> Result<T, String> {
        let token = self.next()?;
        let digits = token.bytes().all(|b| b.is_ascii_digit());
        let value = digits.then(|| token.parse().ok()).flatten();
        value.ok_or_else(|| format!("invalid {name} {token:?}"))
    }

    /// Reads a count and that many pairs of an index and a nonzero value.
    fn vector(&mut self) -> Result<Vector, String> {
        let count: usize = self.number("number of terms")?;
        let mut terms: Vec<(usize, Rational)> = Vec::new();
        for _ in 0..count {
            let index = self.number("index")?;
            if terms.last().is_some_and(|last| last.0 >= index) {
                return Err(format!("index {index} is out of order"));
            }
            let value: Rational = self.next()?.parse().map_err(|e| format!("{e}"))?;
            if value.is_zero() {
                return Err(format!("zero entry at index {index}"));
            }
            terms.push((index, value));
        }
        Ok(Vector::new(terms))
    }

    fn end(&mut self) -> Result<(), String> {
        match self.next()? {
            "" => Ok(()),
            token => Err(format!("unexpected {token:?} after the last record")),
        }
    }
}

/// A record of a `linear-v1` document.
enum Record {
    Row(Vector),
    Stage,
}

/// Passes the records to `f` after giving it the number of columns.
fn visit_system<T>(
    input: impl BufRead,
    start: impl FnOnce(usize) -> Result<T, String>,
    mut f: impl FnMut(&mut T, Record) -> Result<(), String>,
) -> Result<T, String> {
    let mut tokens = Tokens::new(input, "linear-v1")?;
    let columns = tokens.number("number of columns")?;
    if columns > System::MAX_COLUMNS {
        return Err(format!("{columns} columns are too many"));
    }
    let mut rows: usize = tokens.number("number of rows")?;
    let mut stages: usize = tokens.number("number of stages")?;
    let mut state = start(columns)?;
    while stages != 0 {
        match tokens.next()? {
            "row" if rows != 0 => {
                rows -= 1;
                f(&mut state, Record::Row(tokens.vector()?))?;
            }
            // The last record ends the last stage.
            "stage" if stages > 1 || rows == 0 => {
                stages -= 1;
                f(&mut state, Record::Stage)?;
            }
            token => {
                return Err(format!(
                    "found {token:?} with {rows} rows and {stages} stages to come"
                ));
            }
        }
    }
    if rows != 0 {
        return Err("a system has at least one stage".into());
    }
    tokens.end()?;
    Ok(state)
}

/// Reads a `linear-v1` system.
///
/// ```
/// use canonicalisation::linear::read_system;
///
/// let text = "linear-v1 3 2 1\nrow 2 0 1 2 -3/2\nrow 0\nstage\n";
/// let system = read_system(text.as_bytes())?;
/// assert_eq!(system.row(0).unwrap().to_string(), "e0 - 3/2*e2");
/// # Ok::<(), String>(())
/// ```
///
/// # Errors
///
/// Returns a diagnostic for malformed text and for a column out of range.
pub fn read_system(input: impl BufRead) -> Result<System, String> {
    let mut stages = 0;
    let system = visit_system(
        input,
        |columns| Ok(System::new(columns)),
        |system, record| {
            match record {
                Record::Row(row) => drop(system.push(&row).map_err(|e| e.to_string())?),
                Record::Stage => stages = system.end_stage(),
            }
            Ok(())
        },
    )?;
    if stages == 0 {
        return Err("a system has at least one stage".into());
    }
    Ok(system)
}

/// Checks a certificate against a `linear-v1` system while reading it.
///
/// Returns the number of columns and the rank after each stage. The equations
/// are not kept in memory, see [`Checker`].
///
/// # Errors
///
/// Returns a diagnostic for malformed text and for a violated condition of
/// [`verify`](super::verify).
pub fn check_system(
    input: impl BufRead,
    certificate: &Certificate,
) -> Result<(usize, Vec<usize>), String> {
    let (columns, checker) = visit_system(
        input,
        |columns| {
            let checker = Checker::new(columns, certificate).map_err(|e| e.to_string())?;
            Ok((columns, checker))
        },
        |(_, checker), record| {
            match record {
                Record::Row(row) => checker.row(&row),
                Record::Stage => checker.end_stage(),
            }
            .map_err(|e| e.to_string())
        },
    )?;
    let ranks = checker.finish().map_err(|e| e.to_string())?;
    if ranks.is_empty() {
        return Err("a system has at least one stage".into());
    }
    Ok((columns, ranks))
}

/// Reads a `linear-proof-v1` certificate.
///
/// # Errors
///
/// Returns a diagnostic for malformed text. The certificate is not checked.
pub fn read_certificate(input: impl BufRead) -> Result<Certificate, String> {
    let mut tokens = Tokens::new(input, "linear-proof-v1")?;
    let count: usize = tokens.number("number of stages")?;
    let mut stages = Vec::new();
    for _ in 0..count {
        tokens.keyword("stage")?;
        let count: usize = tokens.number("number of rules")?;
        let mut rules = Vec::new();
        for _ in 0..count {
            tokens.keyword("rule")?;
            rules.push(Rule {
                column: tokens.number("column")?,
                value: tokens.vector()?,
            });
        }
        stages.push(rules);
    }
    tokens.keyword("modulus")?;
    let modulus = tokens.number("modulus")?;
    tokens.keyword("pivots")?;
    let count: usize = tokens.number("number of pivots")?;
    let mut pivots = Vec::new();
    for _ in 0..count {
        pivots.push((tokens.number("row")?, tokens.number("column")?));
    }
    tokens.end()?;
    Ok(Certificate {
        stages,
        modulus,
        pivots,
    })
}

/// Reads `linear-vectors-v1` vectors with the given number of columns.
///
/// # Errors
///
/// Returns a diagnostic for malformed text, for another number of columns and
/// for an entry out of range.
pub fn read_vectors(input: impl BufRead, columns: usize) -> Result<Vec<Vector>, String> {
    let mut tokens = Tokens::new(input, "linear-vectors-v1")?;
    let actual: usize = tokens.number("number of columns")?;
    if actual != columns {
        return Err(format!("expected {columns} columns, found {actual}"));
    }
    let count: usize = tokens.number("number of vectors")?;
    let mut vectors = Vec::new();
    for _ in 0..count {
        tokens.keyword("vector")?;
        let vector = tokens.vector()?;
        super::system::check_columns(&vector, columns).map_err(|e| e.to_string())?;
        vectors.push(vector);
    }
    tokens.end()?;
    Ok(vectors)
}

/// Reads `linear-answer-v1` comparisons.
///
/// # Errors
///
/// Returns a diagnostic for malformed text. The evidence is not checked.
pub fn read_answers(input: impl BufRead) -> Result<Vec<Comparison>, String> {
    let mut tokens = Tokens::new(input, "linear-answer-v1")?;
    let count: usize = tokens.number("number of answers")?;
    let mut answers = Vec::new();
    for _ in 0..count {
        let variant = match tokens.next()? {
            "equal" => Comparison::Equal,
            "different" => Comparison::Different,
            token => return Err(format!("expected equal or different, found {token:?}")),
        };
        answers.push(variant(tokens.vector()?));
    }
    tokens.end()?;
    Ok(answers)
}

/// Reads the row indices of a `linear-rows-v1` compact proof for
/// [`System::solve_from_rows`].
///
/// # Errors
///
/// Returns a diagnostic for malformed text and for rows that do not ascend.
pub fn read_rows(input: impl BufRead) -> Result<Vec<usize>, String> {
    let mut tokens = Tokens::new(input, "linear-rows-v1")?;
    let count: usize = tokens.number("number of rows")?;
    let mut rows = Vec::new();
    for _ in 0..count {
        let row = tokens.number("row")?;
        if rows.last().is_some_and(|&last| last >= row) {
            return Err(format!("row {row} is out of order"));
        }
        rows.push(row);
    }
    tokens.end()?;
    Ok(rows)
}

fn write_terms<T: Display>(
    output: &mut impl Write,
    terms: impl ExactSizeIterator<Item = (usize, T)>,
) -> io::Result<()> {
    write!(output, " {}", terms.len())?;
    for (index, value) in terms {
        write!(output, " {index} {value}")?;
    }
    writeln!(output)
}

fn write_vector(output: &mut impl Write, vector: &Vector) -> io::Result<()> {
    write_terms(output, vector.terms().iter().map(|(i, v)| (*i, v)))
}

/// Writes a `linear-v1` system.
///
/// # Errors
///
/// Propagates errors from the writer.
pub fn write_system(output: &mut impl Write, system: &System) -> io::Result<()> {
    let stages = system.stages();
    writeln!(
        output,
        "linear-v1 {} {} {}",
        system.columns(),
        system.rows(),
        stages.len()
    )?;
    for rows in stages {
        for row in rows {
            write!(output, "row")?;
            write_vector(output, &system.row(row).unwrap_or_default())?;
        }
        writeln!(output, "stage")?;
    }
    Ok(())
}

/// Writes a `linear-proof-v1` certificate.
///
/// # Errors
///
/// Propagates errors from the writer.
pub fn write_certificate(output: &mut impl Write, certificate: &Certificate) -> io::Result<()> {
    writeln!(output, "linear-proof-v1 {}", certificate.stages.len())?;
    for rules in &certificate.stages {
        writeln!(output, "stage {}", rules.len())?;
        for rule in rules {
            write!(output, "rule {}", rule.column)?;
            write_vector(output, &rule.value)?;
        }
    }
    writeln!(output, "modulus {}", certificate.modulus)?;
    writeln!(output, "pivots {}", certificate.pivots.len())?;
    for (row, column) in &certificate.pivots {
        writeln!(output, "{row} {column}")?;
    }
    Ok(())
}

/// Writes ascending row indices as a `linear-rows-v1` compact proof.
///
/// # Errors
///
/// Propagates errors from the writer.
pub fn write_rows(output: &mut impl Write, rows: &[usize]) -> io::Result<()> {
    writeln!(output, "linear-rows-v1 {}", rows.len())?;
    rows.iter().try_for_each(|row| writeln!(output, "{row}"))
}

/// Writes `linear-vectors-v1` vectors.
///
/// # Errors
///
/// Propagates errors from the writer.
pub fn write_vectors(
    output: &mut impl Write,
    columns: usize,
    vectors: &[Vector],
) -> io::Result<()> {
    writeln!(output, "linear-vectors-v1 {columns} {}", vectors.len())?;
    for vector in vectors {
        write!(output, "vector")?;
        write_vector(output, vector)?;
    }
    Ok(())
}

/// Writes `linear-answer-v1` comparisons.
///
/// # Errors
///
/// Propagates errors from the writer.
pub fn write_answers(output: &mut impl Write, answers: &[Comparison]) -> io::Result<()> {
    writeln!(output, "linear-answer-v1 {}", answers.len())?;
    for answer in answers {
        let (name, vector) = match answer {
            Comparison::Equal(vector) => ("equal", vector),
            Comparison::Different(vector) => ("different", vector),
        };
        write!(output, "{name}")?;
        write_vector(output, vector)?;
    }
    Ok(())
}
