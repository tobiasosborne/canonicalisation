use canonicalisation::pointed::{Certificate, Error, Group, Module, Phase};

// The direct bar solver operates on the full action and has no path choices.
fn compare(a: &Module, b: &Module, equivalent: bool) -> Certificate {
    let small = a.compare_by_stabilisers(b).unwrap();
    let direct = a.compare(b).unwrap();
    for proof in [&small, &direct] {
        assert_eq!(matches!(proof, Certificate::Gauge(_)), equivalent);
        assert!(a.verify(b, proof).unwrap());
    }
    small
}

fn scramble(a: &Module) -> Module {
    let n = a.action().group().order();
    let phases = (0..n * a.action().objects())
        .map(|i| {
            if i % n == 0 {
                Phase::ZERO
            } else {
                Phase::new((i * i + i + 7) as u64, 13).unwrap()
            }
        })
        .collect::<Vec<_>>();
    a.regauge(&phases).unwrap()
}

#[test]
fn obstruction_lives_on_the_second_component() {
    // C₂³ on a free orbit, one pair of objects with Klein isotropy, and
    // a fixed point. Only the pair carries the nontrivial projective class.
    let g = Group::new((0..8).map(|a| (0..8).map(|b| a ^ b).collect()).collect()).unwrap();
    let action = g
        .action(
            (0..11)
                .map(|x| {
                    (0..8)
                        .map(|a| match x {
                            0..8 => x ^ a,
                            8 | 9 => x ^ (a >> 2),
                            _ => x,
                        })
                        .collect()
                })
                .collect(),
        )
        .unwrap();
    let twist = g.untwisted().unwrap();
    let trivial = action.module(&twist, vec![Phase::ZERO; 11 * 64]).unwrap();
    let phases = (0..11 * 64)
        .map(|i| {
            if matches!(i / 64, 8 | 9) && (i / 8) & 1 == 1 && i & 2 == 2 {
                Phase::HALF
            } else {
                Phase::ZERO
            }
        })
        .collect();
    let nontrivial = action.module(&twist, phases).unwrap();
    let b = scramble(&nontrivial);
    compare(&nontrivial, &b, true);
    let Certificate::Obstruction(z) = compare(&trivial, &b, false) else {
        unreachable!()
    };
    assert!(z.iter().any(|&v| v != 0));
    for (i, &v) in z.iter().enumerate() {
        if v != 0 {
            assert_eq!(i / 64, 8);
            assert!(i / 8 % 8 < 4 && i % 8 < 4);
        }
    }
    assert!(
        !trivial
            .verify(&b, &Certificate::Obstruction(vec![0; z.len()]))
            .unwrap()
    );
}

#[test]
fn a_common_nontrivial_associator_cancels() {
    let n = 3;
    let group = Group::new(
        (0..n)
            .map(|a| (0..n).map(|b| (a + b) % n).collect())
            .collect(),
    )
    .unwrap();
    let omega = group
        .associator(
            (0..n * n * n)
                .map(|i| {
                    let (a, b, c) = (i / (n * n), i / n % n, i % n);
                    Phase::new((a * ((b + c) / n)) as u64, n as u64).unwrap()
                })
                .collect(),
        )
        .unwrap();
    let action = group.regular();
    let Certificate::Gauge(table) = action.realise(&omega).unwrap() else {
        unreachable!()
    };
    let module = action.module(&omega, table).unwrap();
    compare(&module, &scramble(&module), true);
    let untwisted = action
        .module(&group.untwisted().unwrap(), vec![Phase::ZERO; n * n * n])
        .unwrap();
    assert_eq!(
        module.compare_by_stabilisers(&untwisted),
        Err(Error::Incompatible)
    );
    let point = group.projective(vec![Phase::ZERO; n * n]).unwrap();
    assert_eq!(
        point.compare_by_stabilisers(&untwisted),
        Err(Error::Incompatible)
    );
}

#[test]
fn noncommuting_paths_with_non_normal_isotropy() {
    let permutations = [
        [0, 1, 2],
        [1, 2, 0],
        [2, 0, 1],
        [1, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
    ];
    let group = Group::new(
        permutations
            .iter()
            .map(|p| {
                permutations
                    .iter()
                    .map(|q| {
                        let pq = p.map(|i| q[i]);
                        permutations.iter().position(|v| *v == pq).unwrap()
                    })
                    .collect()
            })
            .collect(),
    )
    .unwrap();
    let action = group
        .action(
            (0..3)
                .map(|i| permutations.iter().map(|p| p[i]).collect())
                .collect(),
        )
        .unwrap();
    let trivial = action
        .module(&group.untwisted().unwrap(), vec![Phase::ZERO; 3 * 36])
        .unwrap();
    let b = scramble(&trivial);
    assert_ne!(b, trivial);
    let Certificate::Gauge(mut witness) = compare(&trivial, &b, true) else {
        unreachable!()
    };
    assert_eq!(trivial.regauge(&witness).unwrap(), b);
    witness[0] = Phase::HALF;
    assert!(!trivial.verify(&b, &Certificate::Gauge(witness)).unwrap());
}
