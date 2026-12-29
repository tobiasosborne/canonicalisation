//! Produce a complete list of marked gluing classes for the Lean checker.
//!
//! The caller supplies the two groups independently of the list. The checker
//! rebuilds the signed word action for each matching and computes the required
//! total from the leg colours and pair count.

use std::collections::BTreeMap;
use std::io::{self, Write};

use super::{GluingClasses, Legs, OpenError, Piece, classify_gluings, compile_gluing, leg_points};
use crate::coset;

/// Writes a `gluing-v1` input for exactly `pairs` joins. To request a complete
/// gluing, check that both boundaries have that many legs.
///
/// Colours on the right are dualised so that equality means compatibility.
/// The hidden points are the occurrences followed by the ports of each piece.
///
/// # Errors
/// Returns any error writing to the stream.
pub fn write_interface(
    output: &mut impl Write,
    left: &Piece,
    right: &Piece,
    pairs: usize,
) -> io::Result<()> {
    let [a, b] = [left, right].map(|x| x.network().shape());
    writeln!(
        output,
        "gluing-v1 {} {} {} {} {pairs}",
        a.legs,
        b.legs,
        a.occurrences + a.ports,
        b.occurrences + b.ports,
    )?;
    let mut colours = BTreeMap::new();
    write!(output, "colours")?;
    for kind in left
        .network()
        .leg_types()
        .iter()
        .cloned()
        .chain(right.network().leg_types().iter().map(|t| t.dual()))
    {
        let next = colours.len();
        write!(output, " {}", colours.entry(kind).or_insert(next))?;
    }
    write!(output, "\nnumbering")?;
    for index in leg_points(a.legs, b.legs).into_iter().flatten() {
        write!(output, " {index}")?;
    }
    writeln!(output)?;
    for (name, piece) in [("first", left), ("second", right)] {
        let group = piece.symmetry();
        writeln!(output, "{name} {}", group.generators().count())?;
        for g in group.generators() {
            write!(output, "{}", if g.negative() { '-' } else { '+' })?;
            for i in g.legs().inverse().images() {
                write!(output, " {i}")?;
            }
            for i in g.occurrences().images() {
                write!(output, " {i}")?;
            }
            for i in g.ports().images() {
                write!(output, " {}", g.shape().occurrences + i)?;
            }
            writeln!(output)?;
        }
    }
    Ok(())
}

/// One independently replayable coset certificate per marked class.
#[derive(Debug)]
pub struct Certificate {
    classes: GluingClasses,
    proofs: Vec<coset::Certificate>,
    left: usize,
    right: usize,
}

impl Certificate {
    /// Returns the classified gluings, including the lifted marked groups.
    pub fn classes(&self) -> &GluingClasses {
        &self.classes
    }

    /// Writes `classes-v1` for the caller's separate [interface](write_interface).
    ///
    /// # Errors
    /// Returns any error writing to the stream.
    pub fn write(&self, output: &mut impl Write) -> io::Result<()> {
        writeln!(output, "classes-v1 {}", self.proofs.len())?;
        for (class, proof) in self.classes.classes().iter().zip(&self.proofs) {
            let mut right = vec![self.right; self.left];
            let mut left = vec![self.left; self.right];
            for &(i, j) in class.pairs() {
                right[i] = j;
                left[j] = i;
            }
            write!(output, "matching")?;
            for j in right.iter().chain(&left) {
                write!(output, " {j}")?;
            }
            writeln!(output)?;
            coset::write_certificate(output, proof)?;
        }
        Ok(())
    }
}

/// Classifies the gluings and proves each representative via the action
/// on the full mate word, including all hidden points. The budget applies
/// separately to every search. Failure produces no partial certificate.
///
/// # Errors
/// Returns errors from [classification](classify_gluings) or the additional
/// coset searches for the representatives.
pub fn certify(
    left: &Piece,
    right: &Piece,
    legs: Legs,
    node_budget: usize,
) -> Result<Certificate, OpenError> {
    let classes = classify_gluings(left, right, legs, node_budget)?;
    let mut proofs = Vec::with_capacity(classes.classes().len());
    for class in classes.classes() {
        let action = compile_gluing(left, right, class.pairs())?;
        proofs.push(coset::certify(
            &action.word,
            action.label_count,
            &action.generators,
            node_budget,
        )?);
    }
    Ok(Certificate {
        classes,
        proofs,
        left: left.network().shape().legs,
        right: right.network().shape().legs,
    })
}
