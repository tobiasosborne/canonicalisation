//! Text I/O for sparse graphs.

use super::{Graph, Labelling};
use std::io::{self, Write};

impl Graph {
    /// Write a DIMACS file accepted by [`parse_dimacs`].
    /// Vertex numbers are one-based. Colour zero is implicit.
    ///
    /// # Errors
    ///
    /// Propagates errors from the writer.
    pub fn write_dimacs(&self, out: &mut impl Write) -> io::Result<()> {
        let edges = self.adjacency().iter().map(Vec::len).sum::<usize>() / 2;
        writeln!(out, "p edge {} {edges}", self.len())?;
        for (i, &colour) in self.colours().iter().enumerate() {
            if colour != 0 {
                writeln!(out, "n {} {colour}", i + 1)?;
            }
        }
        for (u, v) in self.edges() {
            writeln!(out, "e {} {}", u + 1, v + 1)?;
        }
        Ok(())
    }
}

fn number(token: &str) -> Result<usize, String> {
    token
        .bytes()
        .all(|b| b.is_ascii_digit())
        .then(|| token.parse().ok())
        .flatten()
        .ok_or_else(|| format!("invalid natural number {token:?}"))
}

/// Read a DIMACS `p edge n m` graph. Edges and colour records use
/// one-based vertex numbers. A vertex without a colour record has colour
/// zero. Lines starting with the token `c` are comments.
///
/// # Errors
///
/// Rejects malformed or repeated records, mismatched counts and nonsimple
/// graphs. As for [Graph::new], the declared graph must fit in memory.
pub fn parse_dimacs(text: &str) -> Result<Graph, String> {
    let mut records = text
        .lines()
        .map(|line| line.split_ascii_whitespace().collect::<Vec<_>>())
        .filter(|row| !row.is_empty() && row[0] != "c");
    let header = records.next().ok_or("missing DIMACS header")?;
    let ["p", "edge", n, m] = header.as_slice() else {
        return Err("expected p edge n m".into());
    };
    let n = number(n)?;
    let m = number(m)?;
    let vertex = |token: &str| {
        number(token)?
            .checked_sub(1)
            .filter(|&x| x < n)
            .ok_or_else(|| format!("vertex {token} outside 1..={n}"))
    };
    let mut colours = Vec::new();
    colours
        .try_reserve_exact(n)
        .map_err(|_| "too many vertices")?;
    colours.resize(n, 0);
    let mut assigned = vec![false; n];
    let mut edges = Vec::new();
    for row in records {
        match row.as_slice() {
            ["n", v, c] => {
                let x = vertex(v)?;
                if std::mem::replace(&mut assigned[x], true) {
                    return Err(format!("repeated colour record for vertex {v}"));
                }
                colours[x] = number(c)?;
            }
            ["e", u, v] => edges.push((vertex(u)?, vertex(v)?)),
            _ => return Err("expected n v colour or e u v".into()),
        }
    }
    if edges.len() != m {
        return Err(format!("expected {m} edges, found {}", edges.len()));
    }
    Graph::new(colours, &edges).map_err(|e| e.to_string())
}

/// Write a `sparse-graph-v1` labelling. Vertex numbers in the answer are
/// zero-based, including when reading a DIMACS input.
///
/// # Errors
///
/// Propagates errors from the writer.
pub fn write_labelling(out: &mut impl Write, lab: &Labelling) -> io::Result<()> {
    writeln!(out, "sparse-graph-v1\norder {}", lab.order)?;
    write!(out, "image {}", lab.image.len())?;
    for v in &lab.image {
        write!(out, " {v}")?;
    }
    writeln!(out, "\ngenerators {}", lab.generators.len())?;
    for p in &lab.generators {
        write!(out, "gen")?;
        for v in p {
            write!(out, " {v}")?;
        }
        writeln!(out)?;
    }
    Ok(())
}
