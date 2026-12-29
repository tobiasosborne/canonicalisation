//! Quotients whose dimensions are known from other mathematics.

use canonicalisation::linear::{Comparison, Prover, System, Vector, verify};

#[allow(dead_code)]
#[path = "../examples/linear_bench.rs"]
mod bench;
#[allow(dead_code)]
#[path = "../examples/linear.rs"]
mod chords;

fn dimensions(system: &System) -> Vec<usize> {
    let quotient = system.solve();
    let ranks = verify(system, quotient.certificate()).unwrap();
    ranks.iter().map(|rank| system.columns() - rank).collect()
}

/// Products of spinor brackets have the products without crossings as a
/// basis, and there are Catalan many.
#[test]
fn schouten_identities() {
    for (n, catalan) in [1, 1, 2, 5, 14, 42].into_iter().enumerate() {
        let system = bench::schouten(n);
        let quotient = system.solve();
        assert_eq!(quotient.dimension(), catalan);
        // The columns are sorted by the number of crossings.
        assert!(quotient.basis().eq(0..catalan));
    }
    // Every coefficient counts ways to resolve all crossings.
    let quotient = bench::schouten(4).solve();
    for column in 0..quotient.columns() {
        let form = quotient.normal_form(&Vector::unit(column)).unwrap();
        for (_, value) in form.terms() {
            assert!(value.denominator().is_one() && !value.numerator().is_negative());
        }
    }
}

/// Bar-Natan, On the Vassiliev knot invariants, Topology 34 (1995), and OEIS
/// A007293. The framed dimensions are the partial sums.
#[test]
fn chord_diagrams() {
    let known = [
        (1, 1, 1),
        (1, 1, 0),
        (2, 2, 1),
        (5, 3, 1),
        (18, 6, 3),
        (105, 10, 4),
        (902, 19, 9),
    ];
    for (n, (diagrams, framed, unframed)) in known.into_iter().enumerate() {
        let (columns, system) = chords::chord_system(n);
        assert_eq!(columns.len(), diagrams);
        assert_eq!(dimensions(&system), [framed, unframed]);
    }
}

/// Comparisons on a system where evidence combines hundreds of equations.
#[test]
fn evidence_between_chord_diagrams() {
    let (_, system) = chords::chord_system(5);
    let quotient = system.solve();
    let prover = Prover::new(&system, &quotient).unwrap();
    let mut counts = [0; 2];
    for column in 0..system.columns() {
        let (a, b) = (Vector::unit(column), Vector::unit(column / 2));
        let answer = prover.compare(&a, &b).unwrap();
        assert!(answer.check(&system, &a, &b));
        counts[usize::from(matches!(answer, Comparison::Equal(_)))] += 1;
        let form = quotient.normal_form(&a).unwrap();
        let answer = prover.compare(&a, &form).unwrap();
        assert!(matches!(answer, Comparison::Equal(_)));
        assert!(answer.check(&system, &a, &form));
    }
    assert!(counts[0] > 10 && counts[1] > 10, "{counts:?}");
}
