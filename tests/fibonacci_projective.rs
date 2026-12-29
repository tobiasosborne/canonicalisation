//! Test projective separation locally, without inspecting other charge sectors.

use canonicalisation::fibonacci::{BraidWord, Pentagonal, TAU, braided};
use canonicalisation::fusion::Scalar;

type Matrix = Vec<Vec<Pentagonal>>;

/// Two nonzero 2×2 matrices are projectively equal iff all minors of
/// their flattened rows vanish. Use this independently of trace or order.
fn same_gate(a: &Matrix, b: &Matrix) -> bool {
    let entries: Vec<_> = a.iter().flatten().zip(b.iter().flatten()).collect();
    assert_eq!(entries.len(), 4);
    assert!(entries.iter().any(|(x, _)| !x.is_zero()));
    assert!(entries.iter().any(|(_, y)| !y.is_zero()));
    entries.iter().enumerate().all(|(i, &(x, y))| {
        entries[..i]
            .iter()
            .all(|&(u, v)| x.try_mul(v).unwrap() == y.try_mul(u).unwrap())
    })
}

#[test]
fn three_strand_projective_powers_and_a_scalar_control() {
    for k in 1..=4 {
        let f = braided(k).unwrap();
        let matrix = |crossings: Vec<i32>| {
            f.braid_matrix(TAU, TAU, &BraidWord::new(3, crossings).unwrap(), 2)
                .unwrap()
        };
        let powers: Vec<_> = (0..=10).map(|n| matrix([1, -2].repeat(n))).collect();
        let full = [1, 2].repeat(3);
        // Same projective action, genuinely different linear operator.
        assert_ne!(matrix(full.clone()), powers[0]);
        for (i, a) in powers.iter().enumerate() {
            for (j, b) in powers.iter().enumerate() {
                assert_eq!(same_gate(a, b), i == j, "k={k}, i={i}, j={j}");
            }
            let mut twisted = [1, -2].repeat(i);
            twisted.extend(&full);
            assert!(same_gate(a, &matrix(twisted)));
        }
    }
}
