//! Coherence, mutation and gauging tests for crossed braided categories.

use canonicalisation::crossed::models::*;
use canonicalisation::crossed::{
    CrossedData, CrossedError, CrossedFusion, CrossedModular, Group, Law, ModularData, Number,
    Phase, Shape, gauge,
};

#[test]
fn zero_needs_no_denominator_alignment() {
    let tiny = Number::new([1, 0, 0, 0, 0, 0, 0, 0], u32::MAX);
    assert_eq!(Number::ZERO + tiny, tiny);
    assert_eq!([tiny].into_iter().sum::<Number>(), tiny);
}

#[test]
#[should_panic(expected = "exact number exceeds its fixed capacity")]
fn conjugation_checks_negation_even_without_profile_overflow_checks() {
    let value = Number::new([0, i128::MIN, 0, 0, 0, 0, 0, 0], 0);
    let _ = value.conjugate();
}

/// Deterministic generator from splitmix64.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn phase(&mut self) -> Phase {
        Phase::new((self.next() >> 32) as i32 & 15)
    }
}

/// Applies arbitrary unital vertex and symmetry gauges.
fn random_gauge(data: &CrossedData, seed: u64) -> CrossedData {
    let mut random = Random(seed);
    let n = data.fusion().charge_count();
    let order = data.fusion().group().order();
    let vertices: Vec<_> = (0..n * n * n).map(|_| random.phase()).collect();
    let action: Vec<_> = (0..n * order).map(|_| random.phase()).collect();
    let data = data
        .vertex_gauge(|a, b, c| {
            let unit = a == 0 || b == 0;
            if unit {
                Phase::ONE
            } else {
                vertices[(a * n + b) * n + c]
            }
        })
        .unwrap();
    let unit = |a: usize, g: usize| a == 0 || g == 0;
    data.symmetry_gauge(|a, g| {
        if unit(a, g) {
            Phase::ONE
        } else {
            action[a * order + g]
        }
    })
    .unwrap()
}

#[test]
fn published_solutions_are_coherent() {
    let expected = [
        (Law::Unit, 184),
        (Law::FUnitarity, 288),
        (Law::Pentagon, 2176),
        (Law::HeptagonCounterclockwise, 288),
        (Law::HeptagonClockwise, 288),
        (Law::ActionComposition, 160),
        (Law::FractionalisationCocycle, 48),
        (Law::FEquivariance, 576),
        (Law::BraidEquivariance, 80),
    ];
    for signs in Signs::all() {
        let report = toric_duality(signs).verify();
        assert!(report.holds(), "{signs:?}\n{report}");
        let counts: Vec<_> = report
            .tallies()
            .iter()
            .map(|t| (t.law(), t.checked()))
            .collect();
        assert_eq!(counts, expected);
        let report = toric_duality_sectors(signs).verify();
        assert!(report.holds(), "{signs:?}\n{report}");
    }
}

/// Compares the parity formulas in the library with values transcribed one
/// by one from the published solution, using floating point exponentials.
#[test]
fn values_match_a_separate_transcription() {
    type Complex = (f64, f64);
    let turn = |angle: f64| -> Complex { (angle.cos(), angle.sin()) };
    let pi = std::f64::consts::PI;
    let near = |x: Complex, y: Complex| (x.0 - y.0).hypot(x.1 - y.1) < 1e-12;
    for signs in Signs::all() {
        let data = toric_duality(signs);
        let [kappa, se, sp] =
            [signs.schur, signs.electric, signs.fermion].map(|bit| if bit { -1.0 } else { 1.0 });
        let real = |x: f64| -> Complex { (x, 0.0) };
        let r = |a, b, c| Number::from(data.r(a, b, c)).approximate();
        let u = |a, b, c| Number::from(data.u(1, a, b, c)).approximate();
        // The angle of sqrt(kappa) is 0 or pi/2.
        let root = if signs.schur { pi / 2.0 } else { 0.0 };
        let theory = toric_duality_sectors(signs);
        for (s, same, other) in [
            (1.0, SIGMA_PLUS, SIGMA_MINUS),
            (-1.0, SIGMA_MINUS, SIGMA_PLUS),
        ] {
            for (label, expected) in [
                ([E, same, other], real(1.0)),
                ([M, same, other], real(1.0)),
                ([PSI, same, same], (0.0, 1.0)),
                ([same, E, other], real(se)),
                ([same, M, other], (0.0, s * se * sp)),
                ([same, PSI, same], (0.0, s * sp)),
                ([same, same, VACUUM], turn(s * (root + sp * pi / 8.0))),
                ([same, same, PSI], turn(-3.0 * s * (root + sp * pi / 8.0))),
            ] {
                let [a, b, c] = label;
                assert!(near(r(a, b, c), expected), "{signs:?} R {label:?}");
            }
            // s_e R^{+-}_e = R^{++}_1 and s_e R^{+-}_m = R^{++}_psi.
            for (mixed, pure) in [(E, VACUUM), (M, PSI)] {
                let (x, y) = (r(same, other, mixed), r(same, same, pure));
                assert!(near((se * x.0, se * x.1), y));
            }
            let quarter = |sign: f64| {
                let (re, im) = turn(sign * s * sp * pi / 4.0);
                (kappa * se * re, kappa * se * im)
            };
            for (label, expected) in [
                ([same, E, other], quarter(-1.0)),
                ([other, M, same], quarter(-1.0)),
                ([E, same, other], quarter(1.0)),
                ([M, other, same], quarter(1.0)),
                ([same, PSI, same], real(s * sp)),
                ([PSI, same, same], real(s * sp)),
                ([same, same, VACUUM], real(1.0)),
                ([same, same, PSI], real(s * sp)),
                ([same, other, E], quarter(1.0)),
                ([same, other, M], quarter(-1.0)),
            ] {
                let [a, b, c] = label;
                assert!(near(u(a, b, c), expected), "{signs:?} U {label:?}");
            }
            let twist = Number::from(theory.twist(same)).approximate();
            assert!(near(twist, turn(s * (root - sp * pi / 8.0))));
        }
        let magnitude = kappa * std::f64::consts::FRAC_1_SQRT_2;
        let block = [SIGMA_PLUS, SIGMA_PLUS, SIGMA_PLUS, SIGMA_PLUS];
        for (e, f, sign) in [(0, 0, 1.0), (0, 3, 1.0), (3, 0, 1.0), (3, 3, -1.0)] {
            let entry = data.f([block[0], block[1], block[2], block[3], e, f]);
            assert!(near(entry.approximate(), real(sign * magnitude)));
        }
        // U_1 on the anyons is sqrt(theta_a theta_b / theta_ab) (-1)^{a_m b_e}.
        assert!(near(u(E, M, PSI), (0.0, -1.0)) && near(u(M, E, PSI), (0.0, 1.0)));
        assert!(near(u(PSI, PSI, VACUUM), real(1.0)));
    }
}

/// Direct sums over every label in the field with `p` elements, using a
/// primitive sixteenth root of unity. Forbidden symbols are zero, so the sums
/// share no admissibility logic with the library.
fn check_modulo(p: u64) {
    let power = |base: u64, exponent: u64| (0..exponent).fold(1, |x, _| x * base % p);
    let zeta = (2..p).find(|&x| power(x, 8) == p - 1).unwrap();
    let roots: Vec<u64> = (0..16).map(|k| power(zeta, k)).collect();
    let half = p.div_ceil(2);
    let reduce = |x: Number| {
        let terms = x.coefficients().into_iter().zip(&roots);
        let sum: u64 = terms
            .map(|(c, root)| c.rem_euclid(i128::from(p)) as u64 * root % p)
            .sum();
        sum % p * power(half, u64::from(x.shift())) % p
    };
    let phase = |x: Phase| roots[usize::from(x.exponent())];

    // Two parities classify the channels once the grades agree.
    let grade = |a: usize| usize::from(a >= 4);
    let parity = |a: usize| [0, 1, 1, 0, 0, 1][a];
    let electric = |a: usize| [0, 1, 0, 1, 0, 0][a];
    let allowed = |a: usize, b: usize, c: usize| {
        let all_anyons = a < 4 && b < 4 && c < 4;
        (grade(a) + grade(b) + grade(c)) % 2 == 0
            && (parity(a) + parity(b) + parity(c)) % 2 == 0
            && (!all_anyons || (electric(a) + electric(b) + electric(c)) % 2 == 0)
    };
    let act = |k: usize, a: usize| if k == 1 { [0, 2, 1, 3, 4, 5][a] } else { a };
    let index = |labels: &[usize]| labels.iter().fold(0, |sum, x| 6 * sum + x);
    let triples = || {
        let digits = |i: usize| [i / 36, i / 6 % 6, i % 6];
        (0..216).map(digits)
    };

    for schur in [false, true] {
        let data = toric_duality(Signs {
            schur,
            ..Signs::default()
        });
        let mut f_table = vec![0; 6_usize.pow(6)];
        for labels in data.fusion().squares() {
            f_table[index(&labels)] = reduce(data.f(labels));
        }
        let tabulate = |value: &dyn Fn(usize, usize, usize) -> Phase| -> Vec<u64> {
            let entry = |[a, b, c]: [usize; 3]| {
                if allowed(a, b, c) {
                    phase(value(a, b, c))
                } else {
                    0
                }
            };
            triples().map(entry).collect()
        };
        let r_table = tabulate(&|a, b, c| data.r(a, b, c));
        let inverse_table = tabulate(&|a, b, c| data.r(a, b, c).inverse());
        let u_tables = [0, 1].map(|k| tabulate(&|a, b, c| data.u(k, a, b, c)));
        let f = |a, b, c, d, e, g| f_table[index(&[a, b, c, d, e, g])];
        let r = |a, b, c| r_table[index(&[a, b, c])];
        let r_inverse = |a, b, c| inverse_table[index(&[a, b, c])];
        let u = |k: usize, a, b, c| u_tables[k][index(&[a, b, c])];

        let mut nonzero = 0;
        for [a, b, c] in triples() {
            let k = grade(c);
            let (a_, b_) = (act(k, a), act(k, b));
            let c1 = act(grade(a), c);
            let c2 = act(grade(b), c1);
            for [d, e, g] in triples() {
                let labels = [a, b, c, d, e, g];
                let left = r(a, c, e) * f(a, c, b_, d, e, g) % p * r(b, c, g) % p;
                let right = (0..6).fold(0, |sum, x| {
                    let first = f(c, a_, b_, d, e, act(k, x)) * u(k, a, b, x) % p;
                    (sum + first * r(x, c, d) % p * f(a, b, c, d, x, g)) % p
                });
                assert_eq!(left, right, "modulo {p}, counterclockwise {labels:?}");
                nonzero += usize::from(left != 0);
                // All eta symbols are one in this gauge.
                let left = r_inverse(c, a, e) * f(a, c1, b, d, e, g) % p * r_inverse(c1, b, g) % p;
                let right = (0..6).fold(0, |sum, x| {
                    let first = f(c, a, b, d, e, x) * r_inverse(c, x, d) % p;
                    (sum + first * f(a, b, c2, d, x, g)) % p
                });
                assert_eq!(left, right, "modulo {p}, clockwise {labels:?}");
                let [x, y, z, t, l, m] = labels.map(|v| act(1, v));
                let left = u(1, x, y, l) * u(1, l, z, t) % p * f(x, y, z, t, l, m) % p;
                let right = f(a, b, c, d, e, g) * u(1, y, z, m) % p * u(1, x, m, t) % p;
                assert_eq!(left, right, "modulo {p}, action {labels:?}");
            }
        }
        assert_eq!(nonzero, 288);
    }
}

#[test]
fn sums_modulo_17() {
    check_modulo(17);
}

#[test]
fn sums_modulo_97() {
    check_modulo(97);
}

#[test]
fn sums_modulo_113() {
    check_modulo(113);
}

#[test]
fn sums_modulo_12289() {
    check_modulo(12_289);
}

/// Changes the sign of one symbol at a time. Every single change must fail.
fn assert_constrained(schur: bool, changes: impl Fn(&CrossedData) -> Vec<(String, CrossedData)>) {
    let data = toric_duality(Signs {
        schur,
        ..Signs::default()
    });
    for (name, changed) in changes(&data) {
        assert!(!changed.verify().holds(), "{name}");
    }
}

/// Flips the F entries whose position is `part` modulo 3.
fn flipped_f(data: &CrossedData, part: usize) -> Vec<(String, CrossedData)> {
    let flip = |labels: [usize; 6]| {
        let mut changed = data.clone();
        changed.set_f(labels, -data.f(labels)).unwrap();
        (format!("F {labels:?}"), changed)
    };
    let squares = data.fusion().squares().into_iter();
    squares.skip(part).step_by(3).map(flip).collect()
}

fn flipped_braiding_and_action(data: &CrossedData) -> Vec<(String, CrossedData)> {
    let mut changes = Vec::new();
    let mut record = |name: String, change: &dyn Fn(&mut CrossedData)| {
        let mut changed = data.clone();
        change(&mut changed);
        changes.push((name, changed));
    };
    for [a, b, c] in data.fusion().vertices() {
        let value = data.r(a, b, c) * Phase::MINUS_ONE;
        let labels = [a, b, c];
        record(format!("R {labels:?}"), &|x| {
            x.set_r(labels, value).unwrap()
        });
        for k in 0..2 {
            let value = data.u(k, a, b, c) * Phase::MINUS_ONE;
            let labels = [k, a, b, c];
            record(format!("U {labels:?}"), &|x| {
                x.set_u(labels, value).unwrap()
            });
        }
    }
    for x in 0..24 {
        let labels = [x / 4, x / 2 % 2, x % 2];
        record(format!("eta {labels:?}"), &|x| {
            x.set_eta(labels, Phase::MINUS_ONE).unwrap()
        });
    }
    changes
}

// The test harness runs these parts in parallel. Together they flip all 288
// entries of F for both signs of the indicator.
#[test]
fn first_part_of_f_is_constrained_for_positive_indicator() {
    assert_constrained(false, |data| flipped_f(data, 0));
}

#[test]
fn second_part_of_f_is_constrained_for_positive_indicator() {
    assert_constrained(false, |data| flipped_f(data, 1));
}

#[test]
fn third_part_of_f_is_constrained_for_positive_indicator() {
    assert_constrained(false, |data| flipped_f(data, 2));
}

#[test]
fn first_part_of_f_is_constrained_for_negative_indicator() {
    assert_constrained(true, |data| flipped_f(data, 0));
}

#[test]
fn second_part_of_f_is_constrained_for_negative_indicator() {
    assert_constrained(true, |data| flipped_f(data, 1));
}

#[test]
fn third_part_of_f_is_constrained_for_negative_indicator() {
    assert_constrained(true, |data| flipped_f(data, 2));
}

#[test]
fn each_sign_of_r_u_eta_is_constrained() {
    assert_constrained(false, flipped_braiding_and_action);
}

#[test]
fn each_sign_of_r_u_eta_is_constrained_for_negative_indicator() {
    assert_constrained(true, flipped_braiding_and_action);
}

/// An associator that solves every pentagon may still have no crossed braiding
/// with the given anyons. Exchanging the roles of `e` and `m` in F alone keeps
/// unitarity and the pentagon but contradicts `R^{em} = -1`.
#[test]
fn pentagon_does_not_imply_heptagon() {
    let data = toric_duality(Signs::default());
    let swap = |x: usize| data.fusion().act(1, x);
    let changed = CrossedData::new(
        data.fusion().clone(),
        |labels| data.f(labels.map(swap)),
        |a, b, c| data.r(a, b, c),
        |k, a, b, c| data.u(k, a, b, c),
        |_, _, _| Phase::ONE,
    )
    .unwrap();
    let report = changed.verify();
    assert_eq!(report.tally(Law::Pentagon).unwrap().failed(), 0);
    assert_eq!(report.tally(Law::FUnitarity).unwrap().failed(), 0);
    assert!(
        report
            .tally(Law::HeptagonCounterclockwise)
            .unwrap()
            .failed()
            > 0
    );
    assert!(report.tally(Law::HeptagonClockwise).unwrap().failed() > 0);
}

/// Dropping U gives ordinary monoidal data that fail the crossed equations.
#[test]
fn symmetry_action_cannot_be_strict() {
    let data = toric_duality(Signs::default());
    let strict = CrossedData::new(
        data.fusion().clone(),
        |labels| data.f(labels),
        |a, b, c| data.r(a, b, c),
        |_, _, _, _| Phase::ONE,
        |_, _, _| Phase::ONE,
    )
    .unwrap();
    let report = strict.verify();
    let broken = [
        Law::HeptagonCounterclockwise,
        Law::FEquivariance,
        Law::BraidEquivariance,
    ];
    assert_eq!(report.broken(), broken);
    let first = report
        .tally(Law::BraidEquivariance)
        .unwrap()
        .first_failure()
        .unwrap();
    // The exchange of e and m turns R^{em} = -1 into R^{me} = 1.
    assert_eq!(first.labels(), [1, E, M, PSI]);
    assert_eq!(
        (first.left(), first.right()),
        (Number::ONE, Phase::MINUS_ONE.into())
    );
}

#[test]
fn redundant_signs_are_gauge() {
    for signs in Signs::all() {
        let data = toric_duality(signs);
        let flipped = Signs {
            electric: !signs.electric,
            ..signs
        };
        assert_eq!(
            data.vertex_gauge(duality_gauge).unwrap(),
            toric_duality(flipped)
        );

        let flipped = Signs {
            fermion: !signs.fermion,
            ..signs
        };
        let schur = Phase::sign(signs.schur);
        let relabelled = data.relabel(&duality_relabelling()).unwrap();
        let regauged = relabelled
            .symmetry_gauge(|a, g| {
                if a >= SIGMA_PLUS && g == 1 {
                    schur
                } else {
                    Phase::ONE
                }
            })
            .unwrap();
        assert_eq!(regauged, toric_duality(flipped));
    }
}

#[test]
fn layer_exchanges_the_two_theories() {
    let layer = order_two_layer(true);
    assert!(layer.verify().holds());
    assert!(order_two_layer(false).verify().holds());
    for schur in [false, true] {
        let signs = Signs {
            schur,
            ..Signs::default()
        };
        let stacked = toric_duality(signs).stack(&layer).unwrap();
        assert!(stacked.verify().holds());
        // The published phase is -kappa on sigma+ and kappa on sigma-.
        let kappa = Phase::sign(schur);
        let gauged = stacked
            .symmetry_gauge(|a, g| match (a, g) {
                (SIGMA_PLUS, 1) => kappa * Phase::MINUS_ONE,
                (SIGMA_MINUS, 1) => kappa,
                _ => Phase::ONE,
            })
            .unwrap();
        assert_eq!(
            gauged,
            toric_duality(Signs {
                schur: !schur,
                ..signs
            })
        );
        let twice = stacked.stack(&layer).unwrap();
        let undone = twice
            .symmetry_gauge(|a, g| Phase::sign(a >= SIGMA_PLUS && g == 1))
            .unwrap();
        assert_eq!(undone, toric_duality(signs));
        assert_eq!(
            toric_duality(signs).stack(&order_two_layer(false)).unwrap(),
            toric_duality(signs)
        );
    }
}

/// Every law must hold in every gauge. This makes all eta, U and unitary
/// conjugations nontrivial.
fn assert_covariant(theories: &[CrossedData]) {
    for (i, data) in theories.iter().enumerate() {
        assert!(data.verify().holds(), "theory {i}");
        for seed in 0..3 {
            let changed = random_gauge(data, seed + 100 * i as u64);
            assert_ne!(changed, *data);
            let report = changed.verify();
            assert!(report.holds(), "theory {i}, seed {seed}\n{report}");
        }
    }
}

#[test]
fn duality_laws_are_gauge_covariant() {
    assert_covariant(&Signs::all().map(toric_duality));
}

#[test]
fn unpermuted_laws_are_gauge_covariant() {
    let theories = [VACUUM, E, M, PSI]
        .map(|w| [false, true].map(|twisted| toric_unpermuted(w, twisted).unwrap()));
    assert_covariant(theories.as_flattened());
}

/// These groups distinguish g from its inverse and gh from hg.
#[test]
fn group_layer_laws_are_gauge_covariant() {
    assert_covariant(&[Group::cyclic(3), symmetric_group()].map(group_layer));
}

/// One invertible defect per group element, with trivial symbols.
fn group_layer(group: Group) -> CrossedData {
    let n = group.order();
    let action = (0..n).map(|g| (0..n).map(|h| group.conjugate(g, h)).collect());
    let channels = (0..n).map(|g| (0..n).map(|h| vec![group.product(g, h)]).collect());
    let (action, channels) = (action.collect(), channels.collect());
    let fusion = CrossedFusion::new(group, (0..n).collect(), action, channels).unwrap();
    let one = |_, _, _| Phase::ONE;
    CrossedData::new(fusion, |_| Number::ONE, one, |_, _, _, _| Phase::ONE, one).unwrap()
}

fn symmetric_group() -> Group {
    let elements = [
        [0, 1, 2],
        [1, 2, 0],
        [2, 0, 1],
        [1, 0, 2],
        [0, 2, 1],
        [2, 1, 0],
    ];
    let row = |g: [usize; 3]| {
        let products = elements.map(|h| h.map(|x| g[x]));
        products
            .map(|gh| elements.iter().position(|&x| x == gh).unwrap())
            .to_vec()
    };
    let group = Group::new(elements.map(row).to_vec()).unwrap();
    assert!(!group.is_abelian());
    group
}

/// The Frobenius-Schur sign survives every gauge and renaming, so the two
/// signs give inequivalent theories. Defect twists do change.
#[test]
fn schur_indicator_is_invariant() {
    let root = Number::sqrt_two_power(1);
    let dimensions = vec![
        Number::ONE,
        Number::ONE,
        Number::ONE,
        Number::ONE,
        root,
        root,
    ];
    for signs in Signs::all() {
        let expected = Phase::sign(signs.schur);
        let mut changed_twist = false;
        for seed in 0..8 {
            let data = random_gauge(&toric_duality(signs), seed);
            let data = data.relabel(&[0, 2, 1, 3, 5, 4]).unwrap();
            let theory = CrossedModular::new(data, dimensions.clone()).unwrap();
            assert_eq!(
                (theory.schur(SIGMA_PLUS), theory.schur(SIGMA_MINUS)),
                (expected, expected)
            );
            assert!(theory.verify().holds());
            changed_twist |= theory.twist(SIGMA_MINUS) != toric_duality_sectors(signs).twist(4);
        }
        assert!(changed_twist);
    }
}

#[test]
fn gauged_duality_is_two_opposite_ising_theories() {
    for signs in Signs::all() {
        let (charges, gauged) = gauge(&toric_duality_sectors(signs)).unwrap();
        let report = gauged.verify();
        assert!(report.holds(), "{signs:?}\n{report}");
        let orbits: Vec<_> = charges.iter().map(|a| a.orbit().to_vec()).collect();
        let fixed = [
            vec![0],
            vec![0],
            vec![E, M],
            vec![3],
            vec![3],
            vec![4],
            vec![4],
            vec![5],
            vec![5],
        ];
        assert_eq!(orbits, fixed);

        // Published identification, with the left layer as the first factor.
        // Pairs are numbered 3a + b with a, b in 1, sigma, psi.
        let nu = if signs.schur { 3 } else { 1 };
        let ising = ModularData::ising(nu).unwrap();
        assert!(ising.verify().holds());
        let (left, right) = if signs.schur {
            (ising.conjugate(), ising)
        } else {
            (ising.clone(), ising.conjugate())
        };
        let pair = left.product(&right);
        assert!(pair.verify().holds());
        // Reversing s_psi exchanges the two defects. The accompanying symmetry
        // gauge also exchanges their characters when the indicator is -1.
        let names = match (signs.fermion, signs.schur) {
            (false, _) => [0, 8, 4, 2, 6, 1, 7, 3, 5],
            (true, false) => [0, 8, 4, 2, 6, 3, 5, 1, 7],
            (true, true) => [0, 8, 4, 2, 6, 5, 3, 7, 1],
        };
        assert!(gauged.matches(&pair, &names), "{signs:?}");
        let other = ModularData::ising(4 - nu).unwrap();
        let other = other.product(&other.conjugate());
        assert!(!gauged.matches(&other, &names));
        // No renaming can match, since the twist spectra differ.
        let spectrum = |x: &ModularData| {
            let mut twists: Vec<_> = (0..x.rank()).map(|a| x.twist(a)).collect();
            twists.sort();
            twists
        };
        assert_ne!(spectrum(&gauged), spectrum(&other));
    }
}

/// Gauged data do not depend on the gauge, up to renaming characters.
#[test]
fn gauging_is_gauge_invariant() {
    let root = Number::sqrt_two_power(1);
    let one = Number::ONE;
    let mut tested = 0;
    for schur in [false, true] {
        let data = toric_duality(Signs {
            schur,
            ..Signs::default()
        });
        let (_, expected) = gauge(&toric_duality_sectors(Signs {
            schur,
            ..Signs::default()
        }))
        .unwrap();
        for seed in 0..12 {
            let mut random = Random(seed);
            let gamma: Vec<_> = (0..6).map(|_| random.phase()).collect();
            let changed = data
                .symmetry_gauge(|a, g| {
                    if a == 0 || g == 0 {
                        Phase::ONE
                    } else {
                        gamma[a]
                    }
                })
                .unwrap();
            let theory =
                CrossedModular::new(changed, vec![one, one, one, one, root, root]).unwrap();
            let (charges, gauged) = gauge(&theory).unwrap();
            assert!(gauged.verify().holds());
            // chi changes by the inverse of gamma.
            let names: Vec<_> = charges
                .iter()
                .enumerate()
                .map(|(i, a)| match (a.orbit()[0], a.character()) {
                    (x, Some(value)) => {
                        let original = if x == 0 { value } else { value * gamma[x] };
                        let first = [0, 9, 9, 3, 5, 7][x];
                        first + usize::from(original == Phase::MINUS_ONE)
                    }
                    (_, None) => i,
                })
                .collect();
            assert!(gauged.matches(&expected, &names));
            tested += 1;
        }
    }
    assert_eq!(tested, 24);
}

/// Theories whose symmetry fixes all anyons test nontrivial eta symbols and
/// projective characters. Both twisted psi theories have the same gauged spectrum.
#[test]
fn unpermuted_theories_gauge_to_modular_data() {
    let mut spectra = Vec::new();
    for w in [VACUUM, E, M, PSI] {
        for twisted in [false, true] {
            let data = toric_unpermuted(w, twisted).unwrap();
            let theory = CrossedModular::new(data, vec![Number::ONE; 8]).unwrap();
            assert!(theory.verify().holds());
            let (_, gauged) = gauge(&theory).unwrap();
            let report = gauged.verify();
            assert!(report.holds(), "{w} {twisted}\n{report}");
            assert_eq!(gauged.rank(), 16);
            let mut twists: Vec<_> = (0..16).map(|a| gauged.twist(a)).collect();
            twists.sort();
            spectra.push(twists);
        }
    }
    assert_eq!(spectra[6], spectra[7]);
    assert_ne!(spectra[0], spectra[1]);
}

#[test]
fn malformed_input_is_rejected() {
    let structure = |result: Result<CrossedFusion, CrossedError>| match result {
        Err(CrossedError::Structure { rule, .. }) => rule,
        other => panic!("expected a structural error, got {other:?}"),
    };
    let n = 6;
    let good = duality_fusion();
    let grades: Vec<_> = (0..n).map(|a| good.grade(a)).collect();
    let action: Vec<Vec<_>> = (0..2)
        .map(|g| (0..n).map(|a| good.act(g, a)).collect())
        .collect();
    let channels: Vec<Vec<Vec<usize>>> = (0..n)
        .map(|a| (0..n).map(|b| good.channels(a, b).to_vec()).collect())
        .collect();
    let build = |grades: &[usize], action: &[Vec<usize>], channels: &[Vec<Vec<usize>>]| {
        CrossedFusion::new(
            Group::cyclic(2),
            grades.to_vec(),
            action.to_vec(),
            channels.to_vec(),
        )
    };
    assert_eq!(build(&grades, &action, &channels).unwrap(), good);

    // A trivial action contradicts e x sigma = sigma x m.
    let trivial = vec![(0..n).collect::<Vec<_>>(); 2];
    // Fusion with a defect does not see which of e and m was used, so the
    // failure appears as unequal numbers of fixed charges, not as a shape error.
    assert!(build(&grades, &trivial, &channels).is_ok());
    let mut bad = channels.clone();
    bad[4][4] = vec![0, 0];
    assert_eq!(
        structure(build(&grades, &action, &bad)),
        Shape::Multiplicity
    );
    bad[4][4] = vec![0];
    assert_eq!(
        structure(build(&grades, &action, &bad)),
        Shape::FusionAssociativity
    );
    bad[4][4] = vec![0, 6];
    assert_eq!(structure(build(&grades, &action, &bad)), Shape::LabelRange);
    let mut bad = action.clone();
    bad[1] = vec![0, 2, 3, 1, 4, 5];
    assert_eq!(structure(build(&grades, &bad, &channels)), Shape::Action);
    assert_eq!(
        structure(build(&[0, 0, 0, 0, 0, 1], &action, &channels)),
        Shape::Grading
    );
    assert_eq!(
        structure(build(&grades[..5], &action, &channels)),
        Shape::TableSize
    );

    assert!(Group::new(vec![vec![0, 1], vec![1, 1]]).is_err());
    assert!(Group::new(vec![]).is_err());

    let mut data = toric_duality(Signs::default());
    assert!(data.set_r([1, 1, 1], Phase::ONE).is_err());
    assert!(data.set_eta([6, 0, 0], Phase::ONE).is_err());
    let huge = Number::new([1 << 20, 0, 0, 0, 0, 0, 0, 0], 0);
    assert!(data.set_f([0; 6], huge).is_err());
    assert_eq!(
        data.relabel(&[1, 0, 2, 3, 4, 5]),
        Err(CrossedError::Relabelling)
    );
    assert_eq!(
        data.relabel(&[0, 1, 2, 3, 4]),
        Err(CrossedError::Relabelling)
    );
    assert_eq!(
        data.relabel(&[0, 1, 2, 3, 4, 4]),
        Err(CrossedError::Relabelling)
    );
    assert_eq!(
        data.vertex_gauge(|_, _, _| Phase::I),
        Err(CrossedError::UnitGauge { charge: 0 })
    );
    assert_eq!(data.stack(&data), Err(CrossedError::Layer));
    assert!(CrossedModular::new(data, vec![Number::ONE; 6]).is_err());
}
