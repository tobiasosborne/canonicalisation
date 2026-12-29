//! A statement of the quotient problem in terms of raw slot names.

use super::{Case, Hierarchy, Identity};
use std::io::{self, Write};

fn write_word(out: &mut impl Write, factors: &[Vec<u8>]) -> io::Result<()> {
    write!(out, " {}", factors.len())?;
    for factor in factors {
        write!(out, " {}", factor.len())?;
        for name in factor {
            write!(out, " {name}")?;
        }
    }
    writeln!(out)
}

impl Hierarchy {
    /// Writes the input for independent reconstruction by `canon-invar-check`.
    ///
    /// The `covariant-v1` file pairs the actual column words with the marked
    /// sources of the surviving equations. The checker generates the terms
    /// itself and tests the [linear system](Self::system) and certificate
    /// supplied separately. All stages are written, including empty ones.
    ///
    /// # Errors
    ///
    /// Returns [io::ErrorKind::InvalidInput] before writing for dual cases,
    /// truncated commutators or dimension identities outside dimension four.
    /// Propagates output errors.
    pub fn write_marked(&self, out: &mut impl Write) -> io::Result<()> {
        let options = self.options();
        if !options.remainder
            || !matches!(options.dimension, None | Some(4))
            || self.cases().iter().any(Case::is_dual)
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected ordinary contractions with complete commutators, optionally in dimension four",
            ));
        }
        let stages = self.stages();
        writeln!(
            out,
            "covariant-v1 {} {}",
            self.columns().len(),
            stages.len()
        )?;
        for column in self.columns() {
            // A different connected component starts its dummy names at zero.
            let mut factors = Vec::new();
            let mut offset = 0;
            for part in column.parts() {
                for factor in part.contraction().factors() {
                    factors.push(factor.iter().map(|name| offset + name).collect());
                }
                offset += (part.case().slots() / 2) as u8;
            }
            write!(out, "column")?;
            write_word(out, &factors)?;
        }
        for rows in stages {
            writeln!(out, "stage {}", rows.len())?;
            for row in rows {
                let source = &row.source;
                match source.identity() {
                    Identity::Cyclic { factor } => write!(out, "cyclic {factor}")?,
                    Identity::Bianchi { factor, first_pair } => {
                        write!(out, "bianchi {factor} {}", u8::from(first_pair))?;
                    }
                    Identity::Commutator { factor, position } => {
                        write!(out, "commute {factor} {position}")?;
                    }
                    Identity::Dimension { dimension } => write!(out, "dimension {dimension}")?,
                }
                let word = source.word();
                let mut rest = word.as_slice();
                let mut factors = Vec::new();
                for &k in source.case().orders() {
                    let (factor, tail) = rest.split_at(4 + usize::from(k));
                    factors.push(factor.to_vec());
                    rest = tail;
                }
                write_word(out, &factors)?;
            }
        }
        Ok(())
    }
}
