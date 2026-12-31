//! A signed tensor result with a bounded graph coverage proof.
//!
//! Use [Space::canonicalise_sparse_covered](crate::tensor::Space::canonicalise_sparse_covered)
//! to produce a proposal and `canon-sparse-cover-check --tensor` to check it
//! against the original written product. The witness-only sparse API uses
//! a different graph order and does not require dense signed replay.
//!
//! ```
//! use canonicalisation::{Sign, answer::Outcome, sparse::Graph, tensor::Space};
//!
//! let fork = Graph::new(vec![0; 3], &[(0, 1), (0, 2)])?;
//! let (_palette, doc) = fork.tensor(true);
//! let space = Space::new(doc.declarations)?;
//! let Outcome::Answer(proof) = space.canonicalise_sparse_covered(&doc.monomial, 100)? else {
//!     panic!("expected the fork to fit")
//! };
//! assert_eq!(proof.sign(), Sign::Zero);
//! assert_eq!(proof.stabiliser_order().to_string(), "2");
//! assert!(proof.stabiliser().iter().any(|g| g.negative));
//! let mut bytes = Vec::new();
//! proof.write(&mut bytes)?;
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use crate::order::Order;
use crate::sparse::Coverage;
use crate::tensor::{Layout, Monomial};
use crate::{Generator, Sign};
use std::io::{self, Write};

/// Proposed signed answer in the order of the covered incidence graph.
/// The word and group data remain available on cancellation.
#[derive(Debug)]
pub struct TensorCoverage {
    pub(crate) cover: Coverage,
    pub(crate) layout: Layout,
    pub(crate) output: Monomial,
    pub(crate) word: Vec<usize>,
    pub(crate) sign: Sign,
    pub(crate) transport: Generator,
    pub(crate) fixers: Vec<Generator>,
    pub(crate) order: Order,
}

impl TensorCoverage {
    /// Coverage of slots, visible labels and hidden factor occurrences.
    pub fn coverage(&self) -> &Coverage {
        &self.cover
    }

    /// The normal input layout used by all signed maps.
    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// Unsigned representative, retaining even the nullary factors.
    pub fn monomial(&self) -> &Monomial {
        &self.output
    }

    /// Labels in the representative's slot order.
    pub fn word(&self) -> &[usize] {
        &self.word
    }

    /// Sign relative to the written product, including the initial shuffle.
    pub fn sign(&self) -> Sign {
        self.sign
    }

    /// Apply after a stabiliser element. The map excludes the initial shuffle.
    pub fn transport(&self) -> &Generator {
        &self.transport
    }

    /// Signed generators on the normal input, including a pure sign if needed.
    pub fn stabiliser(&self) -> &[Generator] {
        &self.fixers
    }

    /// Claimed full signed order. May be twice the graph order.
    pub fn stabiliser_order(&self) -> &Order {
        &self.order
    }

    /// Write a `sparse-tensor-cover-v1` proof, including the complete graph proof.
    ///
    /// # Errors
    ///
    /// Propagates writer errors.
    pub fn write(&self, out: &mut impl Write) -> io::Result<()> {
        fn map(out: &mut impl Write, g: &Generator) -> io::Result<()> {
            write!(out, "{}", if g.negative { '-' } else { '+' })?;
            for i in g.positions.iter().chain(&g.labels) {
                write!(out, " {i}")?;
            }
            writeln!(out)
        }
        let sign = match self.sign {
            Sign::Positive => '+',
            Sign::Negative => '-',
            Sign::Zero => '0',
        };
        write!(
            out,
            "sparse-tensor-cover-v1\nsign {sign}\norder {}\nword",
            self.order
        )?;
        for v in &self.word {
            write!(out, " {v}")?;
        }
        write!(out, "\ntransport ")?;
        map(out, &self.transport)?;
        writeln!(out, "fixers {}", self.fixers.len())?;
        for g in &self.fixers {
            map(out, g)?;
        }
        self.cover.write(out)
    }
}
