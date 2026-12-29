//! Quotients by linear equations against textbook elimination.

use canonicalisation::linear::{
    Certificate, Comparison, Error, Prover, Quotient, Rational, Rejection, System, Vector, verify,
};

/// Xorshift numbers from a fixed seed.
struct Noise(u64);

impl Noise {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((u128::from(self.0) * bound as u128) >> 64) as usize
    }

    fn fraction(&mut self, size: usize, denominators: usize) -> Rational {
        let numerator = self.below(2 * size + 1) as i64 - size as i64;
        Rational::new(numerator, 1 + self.below(denominators) as i64)
    }
}

/// Dense Gauss-Jordan elimination with the greatest column first. Returns the
/// value of each column in terms of the others, `None` if it is free.
fn textbook(columns: usize, rows: &[Vector]) -> Vec<Option<Vector>> {
    let mut dense: Vec<Vec<Rational>> = rows
        .iter()
        .map(|row| (0..columns).map(|c| row.coefficient(c).clone()).collect())
        .collect();
    let mut pivots = Vec::new();
    for column in (0..columns).rev() {
        let start = pivots.len();
        let Some(i) = (start..dense.len()).find(|&i| !dense[i][column].is_zero()) else {
            continue;
        };
        dense.swap(start, i);
        let inverse = dense[start][column].recip().unwrap();
        for value in &mut dense[start] {
            *value = &*value * &inverse;
        }
        let pivot = dense[start].clone();
        for (i, row) in dense.iter_mut().enumerate() {
            let factor = row[column].clone();
            if i != start && !factor.is_zero() {
                for (value, p) in row.iter_mut().zip(&pivot) {
                    *value -= &(p * &factor);
                }
            }
        }
        pivots.push(column);
    }
    let mut values = vec![None; columns];
    for (row, &column) in dense.iter().zip(&pivots) {
        let terms = row.iter().enumerate().filter(|term| term.0 != column);
        values[column] = Some(terms.map(|(c, v)| (c, -v)).collect());
    }
    values
}

fn normal_forms(quotient: &Quotient, columns: usize) -> Vec<Vector> {
    (0..columns)
        .map(|c| quotient.normal_form(&Vector::unit(c)).unwrap())
        .collect()
}

fn random_system(noise: &mut Noise, columns: usize, rows: usize, kind: usize) -> System {
    let mut system = System::new(columns);
    let size = [1, 3, 1_000_000][kind % 3];
    for _ in 0..rows {
        system
            .push(&random_vector(noise, columns, size, 1 + kind % 4))
            .unwrap();
        if noise.below(4) == 0 {
            system.end_stage();
        }
    }
    system
}

fn random_vector(noise: &mut Noise, columns: usize, size: usize, denominators: usize) -> Vector {
    let support = noise.below(columns.min(5) + 1);
    let terms = (0..support).map(|_| (noise.below(columns), noise.fraction(size, denominators)));
    terms.collect()
}

fn compare_with_textbook(system: &System) -> Certificate {
    let columns = system.columns();
    let rows: Vec<_> = (0..system.rows()).map(|i| system.row(i).unwrap()).collect();
    let quotient = system.solve();
    let expected: Vec<_> = textbook(columns, &rows)
        .into_iter()
        .enumerate()
        .map(|(c, value)| value.unwrap_or_else(|| Vector::unit(c)))
        .collect();
    assert_eq!(normal_forms(&quotient, columns), expected);
    let ranks = verify(system, quotient.certificate()).unwrap();
    for (range, rank) in system.stages().iter().zip(ranks) {
        let known = textbook(columns, &rows[..range.end]);
        assert_eq!(known.iter().flatten().count(), rank);
    }
    quotient.certificate().clone()
}

#[test]
fn random_systems() {
    let mut noise = Noise(0x5eed);
    for round in 0..600 {
        let (columns, rows) = (1 + noise.below(9), noise.below(13));
        compare_with_textbook(&random_system(&mut noise, columns, rows, round));
    }
}

#[test]
fn growing_coefficients() {
    // x_{i+1} = 3/2 x_i - 5 x_0 leaves machine integers after some steps.
    let columns = 80;
    let mut system = System::new(columns);
    for i in (1..columns).rev() {
        let row = [
            (i, Rational::from(1)),
            (i - 1, Rational::new(-3, 2)),
            (0, 5.into()),
        ];
        system.push(&Vector::new(row)).unwrap();
    }
    compare_with_textbook(&system);
    // Hilbert matrices are close to singular.
    let n = 12;
    let mut system = System::new(n + 3);
    for i in 0..n {
        let row = (0..n + 3).map(|j| (j, Rational::new(1, (i + j + 1) as i64)));
        system.push(&row.collect()).unwrap();
    }
    compare_with_textbook(&system);
}

#[test]
fn invalid_shapes() {
    let mut system = System::new(3);
    system.push(&Vector::new([(2, 1), (0, 1)])).unwrap();
    system.push(&Vector::new([(1, 1), (0, 1)])).unwrap();
    let good = system.solve().certificate().clone();
    assert_eq!(verify(&system, &good), Ok(vec![2]));
    for modulus in [0, 1, 1 << 31, u32::MAX] {
        let bad = Certificate {
            modulus,
            ..good.clone()
        };
        assert_eq!(verify(&system, &bad), Err(Rejection::Modulus(modulus)));
    }
}

/// Every answer must carry valid evidence, and the evidence must be for that
/// question.
#[test]
fn evidence_for_comparisons() {
    let mut noise = Noise(0xe41de4ce);
    let mut counts = [0; 2];
    for round in 0..300 {
        let (columns, rows) = (1 + noise.below(9), noise.below(9));
        let system = random_system(&mut noise, columns, rows, round);
        let quotient = system.solve();
        let prover = Prover::new(&system, &quotient).unwrap();
        for _ in 0..6 {
            let a = random_vector(&mut noise, columns, 5, 3);
            let mut b = random_vector(&mut noise, columns, 5, 3);
            if noise.below(2) == 0 {
                // Equal by construction.
                let mix = random_vector(&mut noise, system.rows().max(1), 9, 4);
                b = &a + &system.combine(&mix).unwrap_or_default();
            }
            let answer = prover.compare(&a, &b).unwrap();
            assert!(answer.check(&system, &a, &b));
            let equal = quotient.normal_form(&a) == quotient.normal_form(&b);
            assert_eq!(matches!(answer, Comparison::Equal(_)), equal);
            counts[usize::from(equal)] += 1;

            let shifted = &a + &Vector::unit(noise.below(columns));
            assert!(!equal || !answer.check(&system, &shifted, &b));
            let (Comparison::Equal(v) | Comparison::Different(v)) = answer.clone();
            let changed = &v + &Vector::unit(noise.below(columns.max(system.rows())));
            let mutated = match answer {
                Comparison::Equal(_) => Comparison::Equal(changed),
                Comparison::Different(_) => Comparison::Different(changed),
            };
            // A different functional can also be valid. Then it must vanish
            // on the equations by an independent computation.
            if mutated.check(&system, &a, &b) {
                match mutated {
                    Comparison::Equal(c) => assert_eq!(system.combine(&c), Ok(&a - &b)),
                    Comparison::Different(f) => {
                        assert!(
                            (0..system.rows()).all(|i| system.row(i).unwrap().dot(&f).is_zero())
                        );
                        assert_eq!(f.dot(&(&a - &b)), Rational::from(1));
                    }
                }
            }
        }
    }
    assert!(counts[0] > 200 && counts[1] > 200, "{counts:?}");
}

#[test]
fn large_combinations() {
    // The combination has coefficients 2^i, so many digits are needed.
    let columns = 300;
    let mut system = System::new(columns);
    for i in 1..columns {
        system.push(&Vector::new([(i, 1), (i - 1, -2)])).unwrap();
    }
    let quotient = system.solve();
    let prover = Prover::new(&system, &quotient).unwrap();
    let top = Vector::unit(columns - 1);
    let form = quotient.normal_form(&top).unwrap();
    assert_eq!(form.leading().unwrap().1.numerator().bits(), columns);
    let answer = prover.compare(&top, &form).unwrap();
    assert!(answer.check(&system, &top, &form));
    let Comparison::Equal(combination) = answer else {
        panic!("the normal form is equal");
    };
    assert_eq!(combination.terms().len(), columns - 1);
    // Entries near the machine limits overflow the fast sums.
    let mut system = System::new(4);
    let max = i64::MAX;
    for row in [
        [(0, max), (1, max - 1), (3, 5)],
        [(1, max - 24), (2, max - 58), (3, max)],
        [(0, 3), (2, max - 2), (3, -max)],
    ] {
        system.push(&Vector::new(row)).unwrap();
    }
    let quotient = system.solve();
    let prover = Prover::new(&system, &quotient).unwrap();
    for c in 0..4 {
        let unit = Vector::unit(c);
        let form = quotient.normal_form(&unit).unwrap();
        assert!(
            prover
                .compare(&unit, &form)
                .unwrap()
                .check(&system, &unit, &form)
        );
    }
}

#[test]
fn stages_extend_and_restrict() {
    let mut noise = Noise(0x57a6e5);
    for round in 0..200 {
        let (columns, rows) = (1 + noise.below(9), noise.below(13));
        let mut system = random_system(&mut noise, columns, rows, round);
        system.end_stage();
        let whole = system.solve();
        let mut grown = system.prefix(1).unwrap().solve();
        for stages in 1..=system.stages().len() {
            let part = system.prefix(stages).unwrap();
            grown = grown.extend(&part).unwrap();
            let restricted = whole.prefix(stages).unwrap();
            assert_eq!(
                verify(&part, restricted.certificate()).unwrap(),
                restricted.ranks()
            );
            assert_eq!(
                verify(&part, grown.certificate()).unwrap(),
                restricted.ranks()
            );
            // Normal forms are unique. Certificates need not be.
            assert_eq!(
                normal_forms(&grown, columns),
                normal_forms(&restricted, columns)
            );
            assert!(grown.basis().eq(restricted.basis()));
        }
        assert_eq!(system.prefix(system.stages().len() + 1), None);
        assert_eq!(whole.prefix(0), None);
        // The pivot rows alone rebuild the quotient.
        let rows: Vec<_> = whole.certificate().pivots.iter().map(|p| p.0).collect();
        let rebuilt = system.solve_from_rows(&rows).unwrap();
        assert_eq!(
            normal_forms(&rebuilt, columns),
            normal_forms(&whole, columns)
        );
        let past = system.rows();
        let bad = Rejection::Row {
            row: past,
            rows: past,
        };
        assert_eq!(system.solve_from_rows(&[past]), Err(bad));
        if let Some((_, fewer)) = rows.split_first() {
            assert!(matches!(
                system.solve_from_rows(fewer),
                Err(Rejection::Equation { .. })
            ));
        }
    }
}

#[test]
fn functionals_are_dual_to_the_basis() {
    let mut noise = Noise(0xd0a1);
    for round in 0..200 {
        let (columns, rows) = (1 + noise.below(9), noise.below(9));
        let system = random_system(&mut noise, columns, rows, round);
        let quotient = system.solve();
        let forms = normal_forms(&quotient, columns);
        let mut found = 0;
        for column in 0..=columns {
            let Some(functional) = quotient.functional(column) else {
                assert!(!quotient.is_basis(column));
                continue;
            };
            found += 1;
            for (c, form) in forms.iter().enumerate() {
                assert_eq!(functional.coefficient(c), form.coefficient(column));
            }
            for row in 0..system.rows() {
                assert!(system.row(row).unwrap().dot(&functional).is_zero());
            }
        }
        assert_eq!(found, quotient.dimension());
    }
}

#[test]
fn families() {
    let mut noise = Noise(0xfa41);
    for round in 0..300 {
        let (columns, rows) = (1 + noise.below(7), noise.below(5));
        let system = random_system(&mut noise, columns, rows, round);
        let quotient = system.solve();
        let members: Vec<_> = (0..noise.below(7))
            .map(|_| random_vector(&mut noise, columns, 2, 2))
            .collect();
        let family = quotient.family(&members).unwrap();
        // Adding the members as equations lowers the dimension by the rank.
        let mut larger = system.clone();
        for member in &members {
            larger.push(member).unwrap();
        }
        let rest = larger.solve().dimension();
        assert_eq!(quotient.dimension() - rest, family.rank());
        assert_eq!(family.spans(), rest == 0);
        assert_eq!(family.relations().len(), members.len() - family.rank());
        assert_eq!(family.is_independent(), family.relations().is_empty());
        let combine = |coefficients: &Vector| {
            let mut sum = Vector::zero();
            for (i, c) in coefficients.terms() {
                sum = &sum + &members[*i].scaled(c);
            }
            sum
        };
        for relation in family.relations() {
            assert!(!relation.is_zero());
            assert!(quotient.is_zero(&combine(&relation)).unwrap());
        }
        let vector = random_vector(&mut noise, columns, 3, 2);
        match family.coordinates(&quotient, &vector).unwrap() {
            Some(x) => {
                assert!(quotient.is_zero(&(&vector - &combine(&x))).unwrap());
                assert!(
                    x.terms()
                        .iter()
                        .all(|t| family.independent().any(|i| i == t.0))
                );
            }
            None => assert!(!larger.solve().is_zero(&vector).unwrap()),
        }
    }
}

#[test]
fn misuse() {
    let mut system = System::new(2);
    let bad = Vector::new([(2, 1)]);
    let error = Error::Column {
        column: 2,
        columns: 2,
    };
    assert_eq!(system.push(&bad), Err(error.clone()));
    assert_eq!((system.rows(), system.entries()), (0, 0));
    system.push(&Vector::new([(1, 1), (0, 1)])).unwrap();
    let quotient = system.solve();
    assert_eq!(quotient.normal_form(&bad), Err(error));
    assert_eq!(
        system.combine(&Vector::unit(1)),
        Err(Error::Row { row: 1, rows: 1 })
    );
    let mut other = System::new(2);
    other.push(&Vector::unit(1)).unwrap();
    assert!(matches!(
        Prover::new(&other, &quotient),
        Err(Error::Foreign)
    ));
    assert_eq!(quotient.extend(&other), Err(Error::Foreign));
    let wider = System::new(3);
    assert!(matches!(
        Prover::new(&wider, &quotient),
        Err(Error::Foreign)
    ));
}

#[test]
fn trivial_systems() {
    for columns in [0, 1, 64, 65, 4097] {
        let mut system = System::new(columns);
        let quotient = system.solve();
        assert_eq!(quotient.dimension(), columns);
        assert_eq!(quotient.ranks(), [0]);
        system.push(&Vector::zero()).unwrap();
        for c in 0..columns {
            system.push(&Vector::unit(c)).unwrap();
        }
        system.end_stage();
        system.end_stage();
        let quotient = system.solve();
        assert_eq!(quotient.ranks(), [columns, columns]);
        assert_eq!(quotient.basis().count(), 0);
    }
}
