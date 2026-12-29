use canonicalisation::quartic::{Atlas, Error, Fraction, Position, Sparse, reduce};

fn q(numerator: i128, denominator: i128) -> Fraction {
    Fraction {
        numerator,
        denominator,
    }
}

#[test]
fn raw_bianchi_identity_and_separating_terms() {
    let square = [4, 5, 6, 7, 0, 1, 2, 3];
    let crossed = [4, 7, 5, 6, 0, 2, 3, 1];
    let mut lhs = Sparse::default();
    let mut rhs = Sparse::default();
    lhs.add(q(1, 2), &square).unwrap();
    rhs.add(q(-7, 7), &crossed).unwrap();
    assert_eq!(lhs, rhs);
    assert!(lhs.separate(&rhs).is_none());
    lhs.add(q(1, 3), &crossed).unwrap();
    let mut diff = lhs.separate(&rhs).unwrap();
    assert!(diff.verify(&lhs, &rhs));
    assert!(!diff.verify(&rhs, &lhs));
    diff.left = diff.right;
    assert!(!diff.verify(&lhs, &rhs));
    lhs.add(q(-2, 6), &crossed).unwrap();
    lhs.add_scaled(q(-1, 1), &rhs).unwrap();
    assert!(lhs.is_zero());
    assert_eq!(lhs.terms().len(), 0);
}

#[test]
fn every_small_rational_basis_element_expands_to_itself() {
    for n in 0..=if cfg!(debug_assertions) { 4 } else { 6 } {
        let atlas = Atlas::build(n).unwrap();
        for (key, range) in atlas.entries() {
            let g = key.topology();
            for (local, e) in g.curvature_basis().elements().iter().enumerate() {
                let position = Position { key, local };
                let expansion = e.expand();
                let mut value = Sparse::default();
                for (mask, num) in expansion.terms {
                    let mates = g.monomial(mask).unwrap();
                    value
                        .add(
                            q(i128::from(num), i128::from(expansion.denominator)),
                            &mates,
                        )
                        .unwrap();
                }
                let mut reference = Sparse::default();
                reference.add_basis(q(1, 1), position).unwrap();
                assert_eq!(value, reference);
                let witness = value.separate(&Sparse::default()).unwrap();
                assert_eq!(
                    atlas.basis_rank(witness.position),
                    Some(range.start + local)
                );
            }
        }
    }
}

#[test]
fn invalid_inputs_and_late_overflow_are_transactional() {
    let mut value = Sparse::default();
    let mut multiplier = Sparse::default();
    let p = Position {
        key: reduce(&[]).unwrap().topology.key(),
        local: 0,
    };
    let other = Position {
        key: reduce(&[1, 0, 3, 2]).unwrap().topology.key(),
        local: 0,
    };
    value.add_basis(q(i128::MAX, 1), other).unwrap();
    multiplier.add_basis(q(3, 4), p).unwrap();
    multiplier.add_basis(q(1, 1), other).unwrap();
    let before = value.clone();
    assert_eq!(value.add_scaled(q(1, 1), &multiplier), Err(Error::Overflow));
    assert_eq!(value, before);
    assert_eq!(value.add(q(1, 0), &[]), Err(Error::Denominator));
    assert_eq!(value.add(q(0, -1), &[]), Err(Error::Denominator));
    assert_eq!(
        value.add_basis(q(1, 1), Position { local: 1, ..p }),
        Err(Error::BasisPosition)
    );
    assert!(value.add(q(0, 1), &[0, 1, 2, 3]).is_err());
    assert_eq!(value, before);
    value.add(q(i128::MIN, 2), &[]).unwrap();
    assert_eq!(value.coefficient(p), q(i128::MIN / 2, 1));
    value.add(q(i128::MIN, 2), &[]).unwrap();
    assert_eq!(value.coefficient(p), q(i128::MIN, 1));
    assert_eq!(value.add(q(-1, 1), &[]), Err(Error::Overflow));
    assert_eq!(value.coefficient(p), q(i128::MIN, 1));
    // Cancelling factors before multiplication makes a large reciprocal safe.
    let mut reciprocal = Sparse::default();
    reciprocal.add_scaled(q(1, i128::MAX), &before).unwrap();
    assert_eq!(reciprocal.coefficient(other), q(1, 1));
    reciprocal.add_basis(q(1, 1), p).unwrap();
    assert_eq!(reciprocal.separate(&before).unwrap().position, p);
}
