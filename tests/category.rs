use canonicalisation::category::{
    Error, TORIC_FUSION_ORDER, layer_associator, symmetry_module, twist, underlying,
};
use canonicalisation::crossed::models::{
    E, M, PSI, Signs, order_two_layer, toric_duality, toric_unpermuted,
};
use canonicalisation::crossed::{Number, Phase as Root};
use canonicalisation::fusion::models::{Indicator, toric_twist};
use canonicalisation::fusion::{Complex, FusionRing, FusionSystem, Rational, Scalar, Surd};
use canonicalisation::pointed::{Certificate, Group, Phase};
use std::collections::HashSet;

#[test]
fn same_associator_through_three_interfaces() {
    let layer = order_two_layer(true);
    let spt = layer_associator(&layer).unwrap();
    let unit = layer_associator(&order_two_layer(false)).unwrap();
    assert_eq!(spt.stack(&spt).unwrap(), unit);
    let cert = unit.compare(&spt).unwrap();
    assert!(matches!(cert, Certificate::Obstruction(_)) && unit.verify(&spt, &cert).unwrap());
    for signs in Signs::all() {
        let crossed = toric_duality(signs);
        let full = underlying(&crossed).unwrap();
        let fusion = full.restrict(&TORIC_FUSION_ORDER).unwrap();
        let kappa = if signs.schur {
            Indicator::Negative
        } else {
            Indicator::Positive
        };
        assert_eq!(
            fusion,
            toric_twist(kappa).map_symbols(|&x| Complex::from(x))
        );
        let grades = [0, 0, 1, 0, 0, 1];
        let by_turns = twist(&fusion, &grades, &spt).unwrap();
        let grading = fusion.ring().grading(&grades.map(|g| g == 1)).unwrap();
        assert_eq!(by_turns, fusion.stack_spt(&grading).unwrap());
        let stacked = crossed.stack(&layer).unwrap();
        assert!(stacked.verify().holds());
        assert_eq!(
            by_turns,
            underlying(&stacked)
                .unwrap()
                .restrict(&TORIC_FUSION_ORDER)
                .unwrap()
        );
        assert_ne!(by_turns, fusion);
        assert!(by_turns.verify().unwrap().is_consistent());
    }
}

#[test]
fn symmetry_gauge_is_the_inverse_arrow_rephasing() {
    let data = toric_duality(Signs::default());
    let m = symmetry_module(&data).unwrap();
    assert_eq!(m.action().internal_hom(E, M).unwrap(), [1]);
    assert_eq!(m.action().internal_hom(E, E).unwrap(), [0]);
    assert_eq!(m.action().internal_hom(PSI, PSI).unwrap(), [0, 1]);
    assert!(m.action().internal_hom(E, PSI).unwrap().is_empty());
    let rephased = data
        .symmetry_gauge(|x, g| Root::new((x * g) as i32))
        .unwrap();
    let u: Vec<_> = (0..6)
        .flat_map(|x| [Phase::ZERO, Phase::new(x, 16).unwrap().inverse()])
        .collect();
    let other = symmetry_module(&rephased).unwrap();
    assert_ne!(m, other);
    assert_eq!(m.regauge(&u).unwrap(), other);
    assert!(m.verify(&other, &m.compare(&other).unwrap()).unwrap());
    let mut broken = rephased;
    broken.set_eta([E, 1, 1], Root::MINUS_ONE).unwrap();
    assert!(matches!(symmetry_module(&broken), Err(Error::Pointed(_))));
}

#[test]
fn forgetting_is_strict_and_out_of_field_entries_are_rejected() {
    let data = toric_duality(Signs::default());
    assert_eq!(layer_associator(&data), Err(Error::NotPointedLayer));
    let mut broken = data.clone();
    broken.set_r([E, M, PSI], Root::I).unwrap();
    assert!(!broken.verify().holds());
    assert_eq!(underlying(&broken), underlying(&data));
    let mut layer = order_two_layer(true);
    layer
        .set_f([1, 1, 1, 1, 0, 0], Number::from(Root::new(1)))
        .unwrap();
    assert!(matches!(underlying(&layer), Err(Error::OutsideField(_))));
    assert!(layer_associator(&layer).is_err());
    let spt = layer_associator(&order_two_layer(true)).unwrap();
    let f = underlying(&data).unwrap();
    assert_eq!(
        twist(&f, &[0, 1, 0, 0, 1, 1], &spt),
        Err(Error::InvalidGrading)
    );
    // The unpermuted fermionic fractionalisation example needs i.
    let unpermuted = toric_unpermuted(PSI, true).unwrap();
    let complex = underlying(&unpermuted).unwrap();
    assert!(complex.symbols().iter().any(|v| v.im != Surd::integer(0)));
    assert!(complex.verify().unwrap().is_consistent());
}

#[test]
fn all_eight_klein_layers_pull_back_to_cup_products() {
    let v = Group::new((0..4).map(|a| (0..4).map(|b| a ^ b).collect()).collect()).unwrap();
    let system = toric_twist(Indicator::Positive).map_symbols(|&x| Complex::from(x));
    let grades = [0, 0, 2, 1, 1, 3];
    let x = system.ring().grading(&grades.map(|g| g & 1 != 0)).unwrap();
    let s = system.ring().grading(&grades.map(|g| g & 2 != 0)).unwrap();
    let mut keys = HashSet::new();
    let mut restrictions = HashSet::new();
    for mask in 0..8 {
        let mut pointed = v.untwisted().unwrap();
        let mut fusion = system.clone();
        for (i, cup) in [[0, 0, 0], [1, 1, 1], [0, 1, 1]].into_iter().enumerate() {
            if mask & (1 << i) == 0 {
                continue;
            }
            let terms = (0..64usize).map(|j| {
                let bits = [j / 16, j / 4 % 4, j % 4];
                if (0..3).all(|k| (bits[k] >> cup[k]) & 1 == 1) {
                    Phase::HALF
                } else {
                    Phase::ZERO
                }
            });
            let factor = v.associator(terms.collect()).unwrap();
            pointed = pointed.stack(&factor).unwrap();
            fusion = fusion.twist_by_cup(cup.map(|i| [&x, &s][i])).unwrap();
        }
        let diag = [1, 2, 3].map(|i| pointed.phases()[21 * i]);
        assert!(restrictions.insert(diag));
        assert!(keys.insert(pointed.normal_form().unwrap().phases));
        assert_eq!(fusion, twist(&system, &grades, &pointed).unwrap());
        assert!(fusion.verify().unwrap().is_consistent());
    }
    assert_eq!(keys.len(), 8);
}

#[test]
fn pullback_keeps_primitive_eighth_roots_and_rejects_thirds() {
    // On C_n the carry cocycle is a/n turns when b + c wraps, zero otherwise.
    for n in [3usize, 4, 8] {
        let grades = (0..n).collect::<Vec<_>>();
        let mul = |a, b| (a + b) % n;
        let g = Group::new(
            (0..n)
                .map(|a| (0..n).map(|b| mul(a, b)).collect())
                .collect(),
        )
        .unwrap();
        let phases = (0..n.pow(3))
            .map(|j| {
                let (a, b, c) = (j / (n * n), j / n % n, j % n);
                Phase::new((a * ((b + c) / n)) as u64, n as u64).unwrap()
            })
            .collect();
        let layer = g.associator(phases).unwrap();
        let ring = FusionRing::new((0..n).map(|a| a.to_string()), |a, b| vec![mul(a, b)]).unwrap();
        let plain = FusionSystem::new(ring.into(), |_| Complex::<Surd>::one());
        let result = twist(&plain, &grades, &layer);
        if n == 3 {
            assert_eq!(
                result,
                Err(Error::NotAnEighthRoot(Phase::new(1, 3).unwrap()))
            );
            continue;
        }
        let twisted = result.unwrap();
        let r = Surd::new(Rational::ZERO, Rational::new(1, 2).unwrap());
        let root = if n == 4 {
            Complex::i()
        } else {
            Complex { re: r, im: r }
        };
        let mut powers = vec![Complex::one()];
        for i in 1..n {
            powers.push(powers[i - 1].try_mul(&root).unwrap());
        }
        for (&m, &v) in twisted.ring().moves().iter().zip(twisted.symbols()) {
            assert_eq!(v, powers[if m.b + m.c >= n { m.a } else { 0 }]);
        }
        assert!(twisted.verify().unwrap().is_consistent());
    }
}
