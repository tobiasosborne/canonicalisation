//! Chord diagrams modulo four-term relations, with a filtration.
//!
//! `cargo run --release --example linear -- [chords]`
//!
//! Vassiliev invariants of knots start with linear functions on chord
//! diagrams that respect the four-term relations. A second stage makes every
//! diagram with an isolated chord zero, as for unframed knots. The published
//! dimensions for up to seven chords are 1, 1, 2, 3, 6, 10, 19, 33 after the
//! first stage and 1, 0, 1, 1, 3, 4, 9, 14 after the second
//! (Bar-Natan, Topology 34, 1995, 423-472).

use canonicalisation::linear::{Comparison, Prover, System, Vector, verify};
use std::collections::BTreeMap;
use std::env;

/// Labels around the circle. Every label occurs twice.
pub type Diagram = Vec<usize>;

/// Renames chords by first appearance, from the best starting point.
fn canonical(diagram: &[usize]) -> Diagram {
    let rotations = (0..diagram.len().max(1)).map(|start| {
        let mut names = vec![usize::MAX; diagram.len()];
        let mut next = 0;
        let rotated = diagram[start..].iter().chain(&diagram[..start]);
        rotated
            .map(|&label| {
                if names[label] == usize::MAX {
                    names[label] = next;
                    next += 1;
                }
                names[label]
            })
            .collect()
    });
    rotations.min().unwrap_or_default()
}

/// All diagrams with `chords` chords up to rotation.
fn diagrams(chords: usize) -> Vec<Diagram> {
    let mut all = vec![Diagram::new()];
    for label in 0..chords {
        let mut larger: Vec<_> = all
            .iter()
            .flat_map(|diagram| {
                let places = diagram.len() + 1;
                (0..places * places).map(move |place| {
                    let mut diagram = diagram.clone();
                    diagram.insert(place / places, label);
                    diagram.insert(place % places, label);
                    canonical(&diagram)
                })
            })
            .collect();
        larger.sort_unstable();
        larger.dedup();
        all = larger;
    }
    all
}

/// Moves one end of a new chord past both ends of another chord. For each
/// chord and each place for the fixed end, this gives the relation
/// `before - after + before - after = 0`.
fn four_term(smaller: &[Diagram], mut relation: impl FnMut([Diagram; 4])) {
    for diagram in smaller {
        let label = diagram.len() / 2;
        for fixed in 0..diagram.len() {
            let mut with_end = diagram.clone();
            with_end.insert(fixed, label);
            for chord in 0..label {
                let mut ends = (0..with_end.len()).filter(|&i| with_end[i] == chord);
                let [first, second] = [ends.next(), ends.next()].map(Option::unwrap_or_default);
                relation([first, first + 1, second, second + 1].map(|place| {
                    let mut full = with_end.clone();
                    full.insert(place, label);
                    canonical(&full)
                }));
            }
        }
    }
}

/// Whether some chord crosses no other chord.
fn has_isolated_chord(diagram: &[usize]) -> bool {
    diagram.iter().enumerate().any(|(start, label)| {
        let rest = &diagram[start + 1..];
        let Some(end) = rest.iter().position(|other| other == label) else {
            return false;
        };
        let inside = &rest[..end];
        inside
            .iter()
            .all(|a| inside.iter().filter(|&b| a == b).count() == 2)
    })
}

/// The diagrams with some number of chords as columns, and the two stages of
/// equations between them.
pub fn chord_system(chords: usize) -> (Vec<Diagram>, System) {
    let columns = diagrams(chords);
    let index: BTreeMap<_, _> = columns.iter().cloned().zip(0..).collect();
    let mut system = System::new(columns.len());
    if chords > 1 {
        four_term(&diagrams(chords - 1), |terms| {
            let terms = terms.iter().zip([1, -1, 1, -1]);
            let row = terms.map(|(diagram, sign)| (index[diagram], sign));
            system.push(&row.collect()).expect("a valid column");
        });
    }
    system.end_stage();
    for (column, diagram) in columns.iter().enumerate() {
        if has_isolated_chord(diagram) {
            system.push(&Vector::unit(column)).expect("a valid column");
        }
    }
    system.end_stage();
    (columns, system)
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let chords = env::args().nth(1).map_or(Ok(5), |arg| arg.parse())?;
    let (columns, system) = chord_system(chords);

    let quotient = system.solve();
    println!(
        "{chords} chords: {} diagrams, {} equations",
        system.columns(),
        system.rows()
    );
    let names = ["four-term relations", "and no isolated chords"];
    for (name, rank) in names.iter().zip(verify(&system, quotient.certificate())?) {
        println!("{name}: dimension {}", system.columns() - rank);
    }
    println!("basis:");
    for column in quotient.basis() {
        println!("  {:?}", columns[column]);
    }

    // The last diagram, as a combination of the basis with a proof.
    let Some(last) = columns.len().checked_sub(1).map(Vector::unit) else {
        return Ok(());
    };
    let form = quotient.normal_form(&last)?;
    println!("{:?} = {form}", columns[columns.len() - 1]);
    let answer = Prover::new(&system, &quotient)?.compare(&last, &form)?;
    assert!(answer.check(&system, &last, &form));
    if let Comparison::Equal(combination) = answer {
        println!("proved by {} equations", combination.terms().len());
    }
    Ok(())
}
