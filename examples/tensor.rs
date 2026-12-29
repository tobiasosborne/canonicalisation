//! List all scalars made of curvature tensors, up to exchange symmetries.
//!
//! `cargo run --release --example tensor -- 2` prints four of them. Three
//! tensors give 13 after 10,395 contractions, four take two million.

use canonicalisation::Sign;
use canonicalisation::tensor::{Algebra, Factor, Grade, Metric, Monomial, symmetry};
use std::collections::BTreeSet;
use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    let count = match std::env::args().nth(1) {
        Some(text) => text.parse()?,
        None => 2,
    };
    let mut algebra = Algebra::new();
    algebra.index_type("V", Metric::Symmetric)?;
    algebra.tensor("R", &["V"; 4], symmetry::riemann(), Grade::Even)?;
    let space = algebra.space()?;

    // The partner of the first open slot decides the next pair.
    let slots: usize = 4 * count;
    let mut open = vec![vec![usize::MAX; slots]];
    let mut scalars = BTreeSet::new();
    let mut vanishing = BTreeSet::new();
    while let Some(labels) = open.pop() {
        let pair = labels.iter().filter(|&&label| label != usize::MAX).count();
        let mut free = (0..slots).filter(|&slot| labels[slot] == usize::MAX);
        if let Some(first) = free.next() {
            for second in free {
                let mut next = labels.clone();
                next[first] = pair;
                next[second] = pair + 1;
                open.push(next);
            }
            continue;
        }
        let factors = labels.chunks(4).map(|labels| Factor {
            kind: 0,
            labels: labels.to_vec(),
        });
        let monomial = Monomial {
            pairs: vec![slots / 2],
            factors: factors.collect(),
        };
        let result = space.canonicalise(&monomial, 100_000)?;
        let text = algebra.write(result.monomial());
        if result.sign() == Sign::Zero {
            vanishing.insert(text);
        } else {
            scalars.insert(text);
        }
    }
    for scalar in &scalars {
        println!("{scalar}");
    }
    eprintln!(
        "{} scalars, {} contractions vanish",
        scalars.len(),
        vanishing.len()
    );
    Ok(())
}
