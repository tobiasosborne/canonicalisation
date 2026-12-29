//! Exact quotients of rational vector spaces by sparse linear equations.
//!
//! Number the columns, push equations between them and solve. The result
//! tells which columns are a basis of the quotient, writes every vector in
//! that basis, and proves equality or inequality of two vectors by evidence
//! that refers only to the equations.
//!
//! ```
//! use canonicalisation::linear::{Comparison, Prover, System, Vector};
//!
//! // Three ways to pair four spinors, with <13><24> = <12><34> + <14><23>.
//! let (direct, nested, crossed) = (0, 1, 2);
//! let mut system = System::new(3);
//! system.push(&Vector::new([(crossed, 1), (direct, -1), (nested, -1)]))?;
//!
//! let quotient = system.solve();
//! assert_eq!(quotient.dimension(), 2);
//! let form = quotient.normal_form(&Vector::unit(crossed))?;
//! assert_eq!(form.to_string(), "e0 + e1");
//!
//! let prover = Prover::new(&system, &quotient)?;
//! let (a, b) = (Vector::unit(crossed), Vector::unit(nested));
//! let answer = prover.compare(&a, &b)?;
//! assert!(matches!(answer, Comparison::Different(_)));
//! assert!(answer.check(&system, &a, &b));
//! # Ok::<(), canonicalisation::linear::Error>(())
//! ```
//!
//! # The order of the columns
//!
//! An equation eliminates its **greatest** column. Normal forms therefore
//! use the smallest possible columns, and a vector on the first `k` columns
//! has a normal form on the first `k` columns. Number the columns so that the
//! preferred ones come first. The normal form does not depend on the order,
//! the scale or the redundancy of the equations.
//!
//! # Trust
//!
//! [`verify`] checks a [`Certificate`] of the whole quotient without
//! elimination over the rationals, and [`Comparison::check`] checks one answer.
//! See [the guide](../docs/linear.md) and [the
//! proof](../docs/proofs/linear-native.md).

mod check;
mod echelon;
mod family;
mod field;
mod integer;
#[cfg(test)]
mod integer_tests;
mod limbs;
#[cfg(test)]
mod noise;
mod protocol;
mod prover;
mod quotient;
mod rational;
mod solve;
mod system;
mod vector;

pub use check::{Certificate, Checker, Comparison, Rejection, Rule, verify};
pub use family::Family;
pub use integer::{Integer, ParseError};
pub use protocol::{
    check_system, read_answers, read_certificate, read_rows, read_system, read_vectors,
    write_answers, write_certificate, write_rows, write_system, write_vectors,
};
pub use prover::Prover;
pub use quotient::Quotient;
pub use rational::Rational;
pub use system::System;
pub use vector::Vector;

use std::fmt;

/// A request that does not fit the system.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    /// A vector has an entry outside the columns.
    Column {
        /// Offending column.
        column: usize,
        /// Number of columns.
        columns: usize,
    },
    /// A combination refers to a row that does not exist.
    Row {
        /// Offending row.
        row: usize,
        /// Number of rows.
        rows: usize,
    },
    /// The quotient was computed from other equations.
    Foreign,
}

impl fmt::Display for Error {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Column { column, columns } => {
                write!(out, "column {column} is outside 0..{columns}")
            }
            Self::Row { row, rows } => write!(out, "row {row} is outside 0..{rows}"),
            Self::Foreign => out.write_str("the quotient belongs to other equations"),
        }
    }
}

impl std::error::Error for Error {}
