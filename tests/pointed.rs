use canonicalisation::pointed::{Basis, Certificate, Error, Group, Phase};
use std::collections::HashSet;
const Z: Phase = Phase::ZERO;
const M: Phase = Phase::HALF;

fn table(n: usize, op: impl Fn(usize, usize) -> usize) -> Group {
    Group::new((0..n).map(|a| (0..n).map(|b| op(a, b)).collect()).collect()).unwrap()
}

fn turns(n: u64, d: u64) -> Phase {
    Phase::new(n, d).unwrap()
}

#[test]
fn arithmetic_boundaries() {
    assert_eq!(Phase::new(1, 0), Err(Error::ZeroDenominator));
    assert_eq!(turns(6, 4), M);
    let d = u64::MAX;
    let x = turns(d - 1, d);
    assert_eq!(x.checked_add(x), Ok(turns(d - 2, d)));
    assert_eq!(x.checked_add(x.inverse()), Ok(Z));
    assert_eq!(x.checked_add(M), Err(Error::Overflow));
    assert_eq!(x.scale(i64::MIN), turns(1 << 63, d));
    assert_eq!(turns(0, d).fraction(), (0, 1));
}

#[test]
fn all_klein_sign_tables_against_central_extensions() {
    let v = table(4, |a, b| a ^ b);
    let trivial = v.projective(vec![Z; 16]).unwrap();
    let mut keys = HashSet::new();
    let mut counts = [0; 2];
    // Independent oracle: each possible central extension on 8 elements.
    // The top bit records the central sign. Compare full associativity and
    // the commutator of the two generators, without any matrix reduction.
    for mask in 0u32..512 {
        let sign = |a: usize, b: usize| -> usize {
            usize::from(a * b != 0 && (mask >> ((a - 1) * 3 + b - 1)) & 1 != 0)
        };
        let product = |a: usize, b: usize| a ^ b ^ (sign(a % 4, b % 4) << 2);
        let valid = (0..8).all(|a| {
            (0..8).all(|b| (0..8).all(|c| product(product(a, b), c) == product(a, product(b, c))))
        });
        let result = v.projective((0..16).map(|i| [Z, M][sign(i / 4, i % 4)]).collect());
        assert_eq!(result.is_ok(), valid, "{mask}");
        if !valid {
            continue;
        }
        let m = result.unwrap();
        let anti = product(1, 2) != product(2, 1);
        counts[usize::from(anti)] += 1;
        assert_eq!(m.commutator(0, 1, 2), Ok(if anti { M } else { Z }));
        let proof = trivial.compare(&m).unwrap();
        assert_eq!(matches!(proof, Certificate::Obstruction(_)), anti);
        assert!(trivial.verify(&m, &proof).unwrap());
        let form = m.normal_form().unwrap();
        let canonical = m.regauge(&form.gauge).unwrap();
        assert_eq!(canonical.phases(), form.phases);
        assert_eq!(canonical.normal_form().unwrap().phases, form.phases);
        keys.insert(form.phases);
        assert_eq!(m.stack(&m).unwrap(), trivial);
    }
    assert_eq!(counts, [8, 8]);
    assert_eq!(keys.len(), 2);
}

#[test]
fn gauge_can_leave_input_roots_and_mutations_are_rejected() {
    let c2 = table(2, |a, b| a ^ b);
    let plain = c2.projective(vec![Z; 4]).unwrap();
    let sign = c2.projective(vec![Z, Z, Z, M]).unwrap();
    let proof = plain.compare(&sign).unwrap();
    assert_eq!(proof, Certificate::Gauge(vec![Z, turns(1, 4)]));
    assert!(plain.verify(&sign, &proof).unwrap());
    assert_eq!(
        plain.normal_form().unwrap().phases,
        sign.normal_form().unwrap().phases
    );
    for bad in [
        Certificate::Gauge(vec![Z, M]),
        Certificate::Gauge(vec![M, Z]),
        Certificate::Gauge(vec![Z]),
        Certificate::Obstruction(vec![0, 0, 0, 1]),
    ] {
        assert!(!plain.verify(&sign, &bad).unwrap());
    }

    let v = table(4, |a, b| a ^ b);
    let anti = v
        .projective(
            (0..16)
                .map(|i| [Z, M][((i / 4) & 1) & (i >> 1 & 1)])
                .collect(),
        )
        .unwrap();
    let plain = v.projective(vec![Z; 16]).unwrap();
    let mut z = vec![0; 16];
    z[6] = 1;
    z[9] = -1;
    assert!(
        plain
            .verify(&anti, &Certificate::Obstruction(z.clone()))
            .unwrap()
    );
    assert!(
        !plain
            .verify(&plain, &Certificate::Obstruction(z.clone()))
            .unwrap()
    );
    z[9] = 1;
    assert!(!plain.verify(&anti, &Certificate::Obstruction(z)).unwrap());
    assert!(
        !plain
            .verify(&anti, &Certificate::Obstruction(vec![]))
            .unwrap()
    );
}

#[test]
fn associator_anomaly_depends_on_the_action() {
    let c = table(2, |a, b| a ^ b);
    let mut w = vec![Z; 8];
    w[7] = turns(1, 4);
    assert_eq!(c.associator(w.clone()).unwrap_err(), Error::Coherence(15));
    w[7] = M;
    let omega = c.associator(w.clone()).unwrap();
    let trivial = c.untwisted().unwrap();
    assert_eq!(omega.stack(&omega).unwrap(), trivial);
    let proof = trivial.compare(&omega).unwrap();
    assert!(matches!(proof, Certificate::Obstruction(_)));
    assert!(trivial.verify(&omega, &proof).unwrap());
    let point = c.point();
    let obstruction = point.realise(&omega).unwrap();
    assert!(matches!(obstruction, Certificate::Obstruction(_)));
    assert!(point.verify_realisation(&omega, &obstruction).unwrap());
    assert!(!point.verify_realisation(&trivial, &obstruction).unwrap());

    // The regular module has α(x,g,h) = -ω(x,g,h).
    let reg = c.regular();
    let proof = reg.realise(&omega).unwrap();
    assert!(reg.verify_realisation(&omega, &proof).unwrap());
    let Certificate::Gauge(phases) = proof else {
        panic!()
    };
    let m = reg.module(&omega, phases).unwrap();
    let hand = reg.module(&omega, w).unwrap();
    assert!(m.verify(&hand, &m.compare(&hand).unwrap()).unwrap());
    assert_eq!(hand.action().internal_hom(1, 0), Ok(vec![1]));
    let arrow = |source| Basis { source, degree: 1 };
    assert_eq!(
        hand.compose(arrow(1), arrow(0)),
        Ok((
            Basis {
                source: 1,
                degree: 0
            },
            M
        ))
    );
    assert_eq!(hand.compose(arrow(1), arrow(1)), Err(Error::NotComposable));
    assert_eq!(
        hand.compare(&reg.module(&trivial, vec![Z; 8]).unwrap()),
        Err(Error::Incompatible)
    );
}

#[test]
fn cyclic_carry_cocycles_and_random_rephasings() {
    let mut seed = 0x1568_2a77u32;
    for n in 2..=6 {
        let c = table(n, |a, b| (a + b) % n);
        let mut keys = HashSet::new();
        for k in 0..n {
            let w = c
                .associator(
                    (0..n * n * n)
                        .map(|i| {
                            let (a, b, d) = (i / n / n, i / n % n, i % n);
                            turns((k * a * ((b + d) / n)) as u64, n as u64)
                        })
                        .collect(),
                )
                .unwrap();
            let gauge: Vec<_> = (0..n * n)
                .map(|i| {
                    seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                    if i % n == 0 || i / n == 0 {
                        Z
                    } else {
                        turns(seed as u64, 37)
                    }
                })
                .collect();
            let other = w.regauge(&gauge).unwrap();
            let proof = w.compare(&other).unwrap();
            assert!(matches!(proof, Certificate::Gauge(_)));
            assert!(w.verify(&other, &proof).unwrap());
            let form = other.normal_form().unwrap();
            assert_eq!(form.phases, w.normal_form().unwrap().phases);
            assert_eq!(other.regauge(&form.gauge).unwrap().phases(), form.phases);
            keys.insert(form.phases);
            let reg = c.regular();
            let manual = reg
                .module(&other, other.phases().iter().map(|p| p.inverse()).collect())
                .unwrap();
            let found = reg.realise(&other).unwrap();
            assert!(reg.verify_realisation(&other, &found).unwrap());
            let Certificate::Gauge(s) = found else {
                panic!()
            };
            assert_eq!(
                manual.normal_form().unwrap().phases,
                reg.module(&other, s).unwrap().normal_form().unwrap().phases
            );
        }
        assert_eq!(keys.len(), n);
    }
}

#[test]
fn nonabelian_transporters_and_kernel() {
    // Dihedral order six: (a,s)(b,t)=(a+(-1)^s b,s+t).
    let s3 = table(6, |a, b| {
        (a % 3 + if a >= 3 { 3 - b % 3 } else { b % 3 }) % 3 + 3 * ((a / 3) ^ (b / 3))
    });
    let orbit = s3
        .action(vec![vec![0, 0, 0, 1, 1, 1], vec![1, 1, 1, 0, 0, 0]])
        .unwrap();
    assert_eq!(orbit.internal_hom(0, 0).unwrap(), [0, 1, 2]);
    assert_eq!(orbit.internal_hom(0, 1).unwrap(), [3, 4, 5]);
    let m = orbit.module(&s3.untwisted().unwrap(), vec![Z; 72]).unwrap();
    let gauge: Vec<_> = (0..12)
        .map(|i| if i % 6 == 0 { Z } else { turns(i * i, 17) })
        .collect();
    let other = m.regauge(&gauge).unwrap();
    assert!(m.verify(&other, &m.compare(&other).unwrap()).unwrap());
    assert_eq!(other.normal_form().unwrap().phases, vec![Z; 72]);
    assert_eq!(
        s3.projective(vec![Z; 36]).unwrap().commutator(0, 1, 3),
        Err(Error::Incompatible)
    );
    let a = Basis {
        source: 0,
        degree: 3,
    };
    let b = Basis {
        source: 1,
        degree: 1,
    };
    assert_eq!(m.compose(a, b).unwrap().0.degree, 5);
    assert_eq!(m.compose(b, a), Err(Error::NotComposable));
}

#[test]
fn malformed_tables() {
    assert_eq!(Group::new(vec![]), Err(Error::Shape));
    assert_eq!(
        Group::new(vec![vec![0, 1], vec![1, 1]]),
        Err(Error::GroupLaw)
    );
    assert_eq!(
        Group::new(vec![vec![0, 1], vec![1, 2]]),
        Err(Error::GroupLaw)
    );
    let v = table(4, |a, b| a ^ b);
    assert_eq!(v.action(vec![vec![0, 0, 0, 1]]), Err(Error::ActionLaw));
    assert_eq!(
        v.action(vec![vec![0, 0, 0, 1], vec![1, 1, 1, 0]]),
        Err(Error::ActionLaw)
    );
    assert_eq!(v.projective(vec![]), Err(Error::Shape));
    assert_eq!(v.projective(vec![M; 16]), Err(Error::Unnormalised(0)));
    let degenerate = table(1, |_, _| 0);
    assert_eq!(
        degenerate
            .projective(vec![Z])
            .unwrap()
            .normal_form()
            .unwrap()
            .phases,
        [Z]
    );
}
