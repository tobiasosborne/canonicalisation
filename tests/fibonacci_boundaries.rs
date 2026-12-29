//! Boundary cases in the path, coefficient and modular-data interfaces.
use canonicalisation::fibonacci::{
    BraidWord, BraidedSystem, FibonacciError, Golden, Metric, ModularData, ONE, Pentagonal, TAU,
    braided,
};
use canonicalisation::fusion::{
    FusionError, FusionRing, FusionSystem, Rational, Scalar, ScalarError,
};

#[test]
fn the_inverse_of_every_crossing_is_representable() {
    assert_eq!(
        BraidWord::new(usize::MAX, [i32::MIN]),
        Err(FibonacciError::InvalidCrossing {
            position: 0,
            crossing: i32::MIN
        })
    );
    let w = BraidWord::new(usize::MAX, [i32::MAX, -1]).unwrap();
    assert_eq!(w.mirror().mirror(), w);
    assert_eq!(
        braided(1).unwrap().braid_matrix(TAU, TAU, &w, 100),
        Err(FibonacciError::CapacityExceeded)
    );
}

#[test]
fn exact_path_budget_does_not_wrap_or_saturate_at_the_limit() {
    let a = braided(1).unwrap();
    // Fibonacci numbers exceed every supported machine's usize at n=100.
    let large = BraidWord::new(100, []).unwrap();
    assert_eq!(
        a.braid_matrix(TAU, TAU, &large, usize::MAX),
        Err(FibonacciError::PathBudgetExceeded { budget: usize::MAX })
    );
    // The logical path count fits in 64 bits but its square cannot be stored.
    #[cfg(target_pointer_width = "64")]
    assert_eq!(
        a.braid_matrix(TAU, TAU, &BraidWord::new(60, []).unwrap(), usize::MAX),
        Err(FibonacciError::CapacityExceeded)
    );
    // Zero and exactly full budgets are both valid, including for no strands.
    let empty = BraidWord::new(0, []).unwrap();
    assert!(a.braid_matrix(TAU, TAU, &empty, 0).unwrap().is_empty());
    assert_eq!(
        a.braid_matrix(TAU, ONE, &empty, 1).unwrap(),
        [[Pentagonal::one()]]
    );
    for n in 1..=8 {
        for t in [ONE, TAU] {
            let w = BraidWord::new(n, []).unwrap();
            let d = a
                .fusion()
                .ring()
                .count_copies(TAU, n as u64)
                .unwrap()
                .get(t)
                .unwrap()
                .value()
                .unwrap() as usize;
            assert_eq!(a.braid_matrix(TAU, t, &w, d).unwrap().len(), d);
            if let Some(budget) = d.checked_sub(1) {
                assert_eq!(
                    a.braid_matrix(TAU, t, &w, budget),
                    Err(FibonacciError::PathBudgetExceeded { budget })
                );
            }
        }
    }
}

#[test]
fn framing_data_must_come_from_the_same_braiding() {
    let a = braided(1).unwrap();
    let mirror = a.reversed().unwrap();
    let data = ModularData::fibonacci(&a).unwrap();
    let word = BraidWord::new(2, [1]).unwrap();
    assert_eq!(data.verify(&mirror), Err(FibonacciError::ModularMismatch));
    assert_eq!(
        mirror.closure(&data, TAU, &word, 1),
        Err(FibonacciError::ModularMismatch)
    );
    assert_eq!(
        a.closure(&data, TAU, &word, 1).unwrap(),
        data.dimensions()[TAU]
    );

    // Same rank and a valid dimension character, but a different fusion ring.
    let group = FusionRing::new(["1", "g"], |a, b| vec![a ^ b]).unwrap();
    let f = FusionSystem::new(group.into(), |_| Pentagonal::one());
    let pointed = BraidedSystem::new(f, |_| Pentagonal::one()).unwrap();
    assert!(matches!(
        ModularData::fibonacci(&pointed),
        Err(FibonacciError::Fusion(FusionError::RingMismatch))
    ));
    assert_eq!(
        pointed.closure(&data, TAU, &word, 1),
        Err(FusionError::RingMismatch.into())
    );
}

#[test]
fn large_complex_coordinates_return_checked_errors() {
    // Conjugating c + d ζ adds d(φ−1) to c. Here c already has the
    // largest possible φ coordinate, so this must not be evaluated unchecked.
    let huge = Golden::new(Rational::ZERO, Rational::new(i128::MAX, 1).unwrap());
    let x = Pentagonal::new(huge, Golden::one());
    assert_eq!(x.try_conjugate(), Err(ScalarError::Overflow));
    let a = braided(1).unwrap();
    let bad = a.with_symbol([TAU, TAU, ONE], x).unwrap();
    let err = FibonacciError::Fusion(FusionError::Scalar(ScalarError::Overflow));
    assert_eq!(bad.verify(), Err(err.clone()));
    let metric = Metric::new(a.fusion().ring().clone(), |_| x).unwrap();
    assert_eq!(metric.preserved_by(a.fusion()), Err(err));
}
