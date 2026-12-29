//! Exact fusion systems checked against tree moves, printed tables and
//! exhaustive sign gauges.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use canonicalisation::fusion::fibre::FibreObstruction;
use canonicalisation::fusion::gauge::{GaugeLattice, Monomial, RelabelledEquivalence, Separation};
use canonicalisation::fusion::models::{
    Indicator, ising, pointed_z2, tambara_yamagami, toric_label as t, toric_twist,
};
use canonicalisation::fusion::ring::{Grading, Move};
use canonicalisation::fusion::{
    Complex, Equivalence, FusionError, FusionRing, FusionSystem, Gauge, Rational, Scalar, Surd,
};

const SIGNS: [Indicator; 2] = [Indicator::Positive, Indicator::Negative];

/// The lower right entry of `F^{σσσ}_σ` for the first defect species.
#[rustfmt::skip]
const LOWER_RIGHT: Move = Move { a: 2, b: 2, c: 2, d: 2, e: 1, f: 1 };

fn flip(system: &FusionSystem<Surd>, index: Move) -> FusionSystem<Surd> {
    let value = system.symbol(index).unwrap().negated();
    system.with_symbol(index, value).unwrap()
}

/// A fusion tree with its channel at every node.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Tree {
    Leaf(usize),
    Node(usize, Box<Tree>, Box<Tree>),
}

type State = BTreeMap<Tree, Surd>;

impl Tree {
    fn label(&self) -> usize {
        match self {
            Self::Leaf(label) | Self::Node(label, _, _) => *label,
        }
    }

    fn join(label: usize, left: Self, right: Self) -> Self {
        Self::Node(label, Box::new(left), Box::new(right))
    }

    /// Rotates `((x y) z)` to a superposition of `(x (y z))` at the root.
    fn rotate(&self, system: &FusionSystem<Surd>) -> State {
        let Self::Node(d, xy, z) = self else {
            panic!("a leaf has no associator")
        };
        let Self::Node(e, x, y) = &**xy else {
            panic!("the left child must be a product")
        };
        (0..system.ring().rank())
            .filter_map(|f| {
                #[rustfmt::skip]
                let index = Move { a: x.label(), b: y.label(), c: z.label(), d: *d, e: *e, f };
                let right = Self::join(f, (**y).clone(), (**z).clone());
                let value = *system.symbol(index)?;
                Some((Self::join(*d, (**x).clone(), right), value))
            })
            .collect()
    }
}

fn accumulate(state: &mut State, tree: Tree, value: Surd) {
    let total = state.entry(tree).or_insert_with(Surd::zero);
    *total = total.try_add(&value).unwrap();
}

fn apply(state: &State, step: impl Fn(&Tree) -> State) -> State {
    let mut image = State::new();
    for (tree, amplitude) in state {
        for (target, value) in step(tree) {
            accumulate(&mut image, target, amplitude.try_mul(&value).unwrap());
        }
    }
    image.retain(|_, value| !value.is_zero());
    image
}

/// Compares the two routes as linear maps between explicit tree bases.
/// Returns the number of matrix entries and the number that disagree.
fn tree_pentagon(system: &FusionSystem<Surd>) -> (usize, usize) {
    let ring = system.ring();
    let leaf = |label| Box::new(Tree::Leaf(label));
    let rank = ring.rank();
    let mut starts = BTreeMap::<[usize; 5], Vec<Tree>>::new();
    let mut ends = BTreeMap::<[usize; 5], usize>::new();
    for code in 0..rank.pow(4) {
        let [a, b, c, d] = [0, 1, 2, 3].map(|i| code / rank.pow(i) % rank);
        for &e in ring.fuse(a, b) {
            for &f in ring.fuse(e, c) {
                for &t in ring.fuse(f, d) {
                    let inner = Tree::Node(e, leaf(a), leaf(b));
                    let left = Tree::join(f, inner, Tree::Leaf(c));
                    let tree = Tree::join(t, left, Tree::Leaf(d));
                    starts.entry([a, b, c, d, t]).or_default().push(tree);
                }
            }
        }
        for &g in ring.fuse(c, d) {
            for &h in ring.fuse(b, g) {
                for &t in ring.fuse(a, h) {
                    *ends.entry([a, b, c, d, t]).or_default() += 1;
                }
            }
        }
    }

    let root = |tree: &Tree| tree.rotate(system);
    let on_left = |tree: &Tree| match tree {
        Tree::Node(t, left, right) => left
            .rotate(system)
            .into_iter()
            .map(|(left, value)| (Tree::join(*t, left, (**right).clone()), value))
            .collect(),
        Tree::Leaf(_) => unreachable!(),
    };
    let on_right = |tree: &Tree| match tree {
        Tree::Node(t, left, right) => right
            .rotate(system)
            .into_iter()
            .map(|(right, value)| (Tree::join(*t, (**left).clone(), right), value))
            .collect(),
        Tree::Leaf(_) => unreachable!(),
    };

    let (mut entries, mut failures) = (0, 0);
    for (legs, trees) in starts {
        for tree in trees {
            entries += ends[&legs];
            let start = State::from([(tree, Surd::one())]);
            let short = apply(&apply(&start, root), root);
            let long = apply(&apply(&apply(&start, on_left), root), on_right);
            let keys: BTreeSet<&Tree> = short.keys().chain(long.keys()).collect();
            failures += keys
                .into_iter()
                .filter(|&key| short.get(key) != long.get(key))
                .count();
        }
    }
    (entries, failures)
}

/// A seeded xorshift generator.
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize % bound
    }

    /// A gauge with small nonzero factors in Q(√2), many of them irrational.
    fn gauge(&mut self, ring: &Arc<FusionRing>) -> Gauge<Surd> {
        let choices = [
            Surd::one(),
            Surd::integer(-1),
            Surd::integer(2),
            Surd::SQRT_2,
            Surd::integer(3),
            Surd::new(Rational::ONE, Rational::ONE),
            Surd::new(Rational::new(-1, 2).unwrap(), Rational::ZERO),
        ];
        Gauge::new(Arc::clone(ring), |_| choices[self.below(choices.len())]).unwrap()
    }
}

#[test]
fn both_ising_systems_satisfy_136_pentagons() {
    for sign in SIGNS {
        let system = ising(sign);
        let report = system.verify().unwrap();
        assert_eq!(report.equations(), 136);
        assert!(report.is_consistent() && report.has_strict_unit() && report.is_unitary());
        assert_eq!(tree_pentagon(&system), (136, 0));

        let half = Surd::new(Rational::ZERO, Rational::new(1, 2).unwrap());
        let scale = if sign == Indicator::Positive {
            half
        } else {
            half.negated()
        };
        assert_eq!(
            system.matrix([2, 2, 2, 2]).unwrap(),
            [[scale, scale], [scale, scale.negated()]]
        );
        assert_eq!(system.indicator(2), Ok(Some(sign)));
        assert_eq!(system.indicator(1), Ok(Some(Indicator::Positive)));
    }
}

#[test]
fn one_wrong_sign_breaks_twelve_pentagons() {
    for sign in SIGNS {
        let corrupt = flip(&ising(sign), LOWER_RIGHT);
        let report = corrupt.verify().unwrap();
        assert_eq!(report.equations(), 136);
        assert_eq!(report.failures().len(), 12);
        assert_eq!(report.singular(), [[2, 2, 2, 2]]);
        assert!(!report.is_consistent() && !report.is_unitary());
        assert_eq!(tree_pentagon(&corrupt), (136, 12));
    }
}

#[test]
fn every_single_sign_error_is_detected() {
    for system in SIGNS.map(ising).into_iter().chain(SIGNS.map(toric_twist)) {
        let system = &system;
        let moves = system.ring().moves();
        std::thread::scope(|scope| {
            for chunk in moves.chunks(moves.len().div_ceil(4)) {
                scope.spawn(move || {
                    for &index in chunk {
                        let report = flip(system, index).verify().unwrap();
                        assert!(!report.is_consistent(), "missed {index:?}");
                    }
                });
            }
        });
    }
}

/// The symbols of arXiv:1410.4540, equations (615)–(617), for charges
/// `(electric, magnetic)` and defects distinguished by fusion with `e`.
fn printed_toric_symbol(index: Move, sign: Indicator) -> Surd {
    let magnetic = |label| label == t::M || label == t::PSI;
    let defect = |label| label == t::SIGMA_PLUS || label == t::SIGMA_MINUS;
    let (minus, scale) = match (defect(index.a), defect(index.b), defect(index.c)) {
        (false, true, false) => (magnetic(index.a) && magnetic(index.c), false),
        (true, false, true) => (magnetic(index.b) && magnetic(index.d), false),
        (true, true, true) => (magnetic(index.e) && magnetic(index.f), true),
        _ => (false, false),
    };
    let magnitude = if scale {
        Surd::SQRT_2.try_inverse().unwrap()
    } else {
        Surd::one()
    };
    if minus ^ (scale && sign == Indicator::Negative) {
        magnitude.negated()
    } else {
        magnitude
    }
}

#[test]
fn six_object_system_matches_the_printed_table() {
    for sign in SIGNS {
        let system = toric_twist(sign);
        let ring = system.ring();
        for (a, b, channels) in [
            (t::E, t::M, vec![t::PSI]),
            (t::E, t::SIGMA_PLUS, vec![t::SIGMA_MINUS]),
            (t::SIGMA_MINUS, t::M, vec![t::SIGMA_PLUS]),
            (t::PSI, t::SIGMA_MINUS, vec![t::SIGMA_MINUS]),
            (t::SIGMA_PLUS, t::SIGMA_PLUS, vec![t::ONE, t::PSI]),
            (t::SIGMA_MINUS, t::SIGMA_MINUS, vec![t::ONE, t::PSI]),
            (t::SIGMA_PLUS, t::SIGMA_MINUS, vec![t::E, t::M]),
        ] {
            assert_eq!(ring.fuse(a, b), channels);
            assert_eq!(ring.fuse(b, a), channels);
        }
        let printed = FusionSystem::new(Arc::clone(ring), |m| printed_toric_symbol(m, sign));
        assert_eq!(system, printed);

        let report = system.verify().unwrap();
        assert_eq!(report.equations(), 2176);
        assert!(report.is_consistent() && report.has_strict_unit() && report.is_unitary());
        assert_eq!(tree_pentagon(&system), (2176, 0));
        for label in [t::SIGMA_PLUS, t::SIGMA_MINUS] {
            assert_eq!(system.indicator(label), Ok(Some(sign)));
        }
        for label in [t::ONE, t::PSI, t::E, t::M] {
            assert_eq!(system.indicator(label), Ok(Some(Indicator::Positive)));
        }

        // Each species together with ψ is one copy of the Ising system.
        for species in [t::SIGMA_PLUS, t::SIGMA_MINUS] {
            let one_species = system.restrict(&[t::ONE, t::PSI, species]).unwrap();
            assert_eq!(one_species, ising(sign));
        }
        let charges = system.restrict(&[t::ONE, t::PSI, t::E, t::M]).unwrap();
        assert!(charges.symbols().iter().all(Surd::is_one));
        assert_eq!(
            system.restrict(&[t::ONE, t::SIGMA_PLUS]),
            Err(FusionError::NotASubring)
        );

        assert_eq!(tree_pentagon(&flip(&system, LOWER_RIGHT)), (2176, 36));
        let report = flip(&system, LOWER_RIGHT).verify().unwrap();
        assert_eq!(report.failures().len(), 36);
    }
}

#[test]
fn normal_forms_undo_seeded_gauge_changes() {
    let mut random = Random(0x1f0_2026);
    for system in SIGNS.map(ising).into_iter().chain(SIGNS.map(toric_twist)) {
        let ring = Arc::clone(system.ring());
        let fixed = system.canonicalise().unwrap();
        assert_eq!(fixed.system, system, "the printed table is a normal form");

        for _ in 0..12 {
            let gauge = random.gauge(&ring);
            let moved = system.transform(&gauge).unwrap();
            let report = moved.verify().unwrap();
            assert!(report.is_consistent(), "the pentagon is gauge covariant");

            let canonical = moved.canonicalise().unwrap();
            assert_eq!(canonical.system, system);
            assert_eq!(moved.transform(&canonical.gauge).unwrap(), system);
            let back = moved.transform(&gauge.inverse().unwrap()).unwrap();
            assert_eq!(back, system);

            let Equivalence::Equivalent(witness) = system.equivalence(&moved).unwrap() else {
                panic!("a gauge change must preserve the class")
            };
            assert_eq!(system.transform(&witness).unwrap(), moved);
            let round = gauge.then(&canonical.gauge).unwrap();
            assert_eq!(system.transform(&round).unwrap(), system);
            for label in 0..ring.rank() {
                assert_eq!(
                    moved.indicator_scalar(label),
                    system.indicator_scalar(label)
                );
            }
        }
    }
}

/// Enumerates all 1024 sign gauges without using the lattice reduction.
#[test]
fn sign_orbits_match_the_lattice_rank() {
    let systems = SIGNS.map(ising);
    let mut orbits = Vec::new();
    for system in &systems {
        let ring = Arc::clone(system.ring());
        let lattice = GaugeLattice::new(system).unwrap();
        assert_eq!(ring.vertices().len(), 10);
        assert_eq!((lattice.rank(), lattice.stabiliser_rank()), (7, 3));
        assert!(lattice.torsion().is_empty());

        let mut orbit = BTreeSet::new();
        for mask in 0..1 << 10 {
            let mut bit = 0;
            let gauge = Gauge::new(Arc::clone(&ring), |_| {
                bit += 1;
                Surd::integer(1 - 2 * (mask >> (bit - 1) & 1))
            })
            .unwrap();
            let moved = system.transform(&gauge).unwrap();
            if orbit.insert(format!("{:?}", moved.symbols())) {
                assert_eq!(moved.canonicalise().unwrap().system, *system);
            }
        }
        // No torsion means that signs move all seven effective directions.
        assert_eq!(orbit.len(), 1 << 7);
        orbits.push(orbit);
    }
    assert!(orbits[0].is_disjoint(&orbits[1]));
}

fn check_separation(
    left: &FusionSystem<Surd>,
    right: &FusionSystem<Surd>,
    separation: &Separation<Surd>,
) {
    let ring = left.ring();
    match separation {
        Separation::Invariant {
            monomial,
            left: x,
            right: y,
        } => {
            assert!(monomial.weight(ring).unwrap().iter().all(|&w| w == 0));
            assert_eq!(monomial.evaluate(left).as_ref(), Ok(x));
            assert_eq!(monomial.evaluate(right).as_ref(), Ok(y));
            assert_ne!(x, y);
        }
        Separation::SquareClass { monomial, ratio } => {
            assert!(monomial.weight(ring).unwrap().iter().all(|&w| w % 2 == 0));
            let (x, y) = (
                monomial.evaluate(left).unwrap(),
                monomial.evaluate(right).unwrap(),
            );
            assert_eq!(y.try_div(&x).as_ref(), Ok(ratio));
            assert_eq!(ratio.square_root(), Ok(None));
        }
        Separation::Support { symbol } => {
            let zero = |system: &FusionSystem<Surd>| system.symbols()[*symbol].is_zero();
            assert_ne!(zero(left), zero(right));
        }
    }
}

#[test]
fn indicators_separate_the_two_stacks() {
    let mut random = Random(7);
    for (build, odd) in [
        (
            ising as fn(Indicator) -> FusionSystem<Surd>,
            vec![false, false, true],
        ),
        (toric_twist, vec![false, false, true, false, false, true]),
    ] {
        let [plus, minus] = SIGNS.map(build);
        let grading = plus.ring().grading(&odd).unwrap();
        assert_eq!(plus.stack_spt(&grading).unwrap(), minus);
        assert_eq!(
            plus.stack_spt(&grading)
                .unwrap()
                .stack_spt(&grading)
                .unwrap(),
            plus
        );

        let moved = minus.transform(&random.gauge(minus.ring())).unwrap();
        let Equivalence::Distinct(separation) = plus.equivalence(&moved).unwrap() else {
            panic!("the indicator is gauge invariant")
        };
        check_separation(&plus, &moved, &separation);

        let relabellings = plus.ring().automorphisms();
        let RelabelledEquivalence::Distinct(separations) =
            plus.equivalence_up_to(&moved, &relabellings).unwrap()
        else {
            panic!("relabelling cannot change the indicator of every defect")
        };
        for (relabelling, separation) in relabellings.iter().zip(&separations) {
            check_separation(&plus.relabel(relabelling).unwrap(), &moved, separation);
        }

        // The invariant is one explicit symbol times its unit correction.
        #[rustfmt::skip]
        let indicator = Monomial::new(plus.ring(), [
            (Move { a: 2, b: 2, c: 2, d: 2, e: 0, f: 0 }, 1),
            (Move { a: 2, b: 0, c: 2, d: 0, e: 2, f: 2 }, 1),
        ]).unwrap();
        assert!(
            indicator
                .weight(plus.ring())
                .unwrap()
                .iter()
                .all(|&w| w == 0)
        );
        let value = indicator.evaluate(&plus).unwrap();
        assert_eq!(indicator.evaluate(&moved), Ok(value.negated()));
    }
}

/// `F^{aaσ₊} F^{σ₊aa} F^{aσ₊a} F^{σ₊1σ₊}` for a charge exchanging the species.
#[rustfmt::skip]
fn charge_square(ring: &FusionRing, a: usize) -> Monomial {
    let (p, m) = (t::SIGMA_PLUS, t::SIGMA_MINUS);
    Monomial::new(ring, [
        (Move { a, b: a, c: p, d: p, e: 0, f: m }, 1),
        (Move { a: p, b: a, c: a, d: p, e: m, f: 0 }, 1),
        (Move { a, b: p, c: a, d: p, e: m, f: m }, 1),
        (Move { a: p, b: 0, c: p, d: 0, e: p, f: p }, 1),
    ]).unwrap()
}

#[test]
fn exchanging_e_and_m_needs_an_imaginary_gauge() {
    for sign in SIGNS {
        let system = toric_twist(sign);
        let ring = system.ring();
        let lattice = GaugeLattice::new(&system).unwrap();
        assert_eq!((lattice.rank(), lattice.stabiliser_rank()), (34, 6));
        assert_eq!(lattice.torsion(), [2]);

        let swap = ring.relabelling(&[0, 1, 2, t::M, t::E, 5]).unwrap();
        let species = ring
            .relabelling(&[0, 1, t::SIGMA_MINUS, 3, 4, t::SIGMA_PLUS])
            .unwrap();
        assert_eq!(ring.automorphisms().len(), 4);
        assert_eq!(system.relabel(&species).unwrap(), system);

        let swapped = system.relabel(&swap).unwrap();
        let Equivalence::Distinct(separation) = system.equivalence(&swapped).unwrap() else {
            panic!("Q(√2) contains no square root of minus one")
        };
        assert!(matches!(separation, Separation::SquareClass { .. }));
        check_separation(&system, &swapped, &separation);
        assert!(matches!(
            swapped.canonicalise(),
            Err(FusionError::MissingSquareRoot { .. })
        ));

        // The hand certificate scales by the square of one gauge ratio.
        for (a, value) in [(t::E, 1), (t::M, -1)] {
            let square = charge_square(ring, a);
            let weight = square.weight(ring).unwrap();
            let expected = ring.vertices().iter().map(|&vertex| match vertex {
                [x, 5, 2] if x == a => -2,
                [5, x, 2] if x == a => 2,
                _ => 0,
            });
            assert!(weight.into_iter().eq(expected));
            assert_eq!(square.evaluate(&system), Ok(Surd::integer(value)));
            assert_eq!(square.evaluate(&swapped), Ok(Surd::integer(-value)));
        }

        // Adjoining i supplies the root and an explicit gauge.
        let [system, swapped] = [&system, &swapped].map(complexify);
        let Equivalence::Equivalent(gauge) = system.equivalence(&swapped).unwrap() else {
            panic!("the two choices agree over the complex numbers")
        };
        assert_eq!(system.transform(&gauge).unwrap(), swapped);
        assert!(gauge.factors().iter().any(|x| !x.im.is_zero()));
        assert_eq!(swapped.canonicalise().unwrap().system, system);
    }
}

/// The parities of the e-bit and of the defect number.
fn toric_gradings(ring: &FusionRing) -> [Grading; 2] {
    [
        ring.grading(&[false, false, false, true, true, true])
            .unwrap(),
        ring.grading(&[false, false, true, false, false, true])
            .unwrap(),
    ]
}

fn complexify(system: &FusionSystem<Surd>) -> FusionSystem<Complex<Surd>> {
    system.map_symbols(|&x| Complex::from(x))
}

#[test]
fn a_real_system_can_be_a_complex_gauge_transform() {
    // For the e-bit x and the defect parity s, transforming by i^{x_a s_b}
    // multiplies F by the real sign (-1)^{x_a s_c (x_b + s_b)}.
    let system = toric_twist(Indicator::Positive);
    let ring = system.ring();
    let [x, s] = &toric_gradings(ring);
    let twisted = system
        .twist_by_cup([x, x, s])
        .unwrap()
        .twist_by_cup([x, s, s])
        .unwrap();
    assert!(twisted.verify().unwrap().is_consistent());
    let Equivalence::Distinct(separation) = system.equivalence(&twisted).unwrap() else {
        panic!("the transformation is not real")
    };
    check_separation(&system, &twisted, &separation);

    let gauge = Gauge::new(Arc::clone(ring), |[a, b, _]| {
        if x.odd()[a] && s.odd()[b] {
            Complex::i()
        } else {
            Complex::one()
        }
    })
    .unwrap();
    assert_eq!(
        complexify(&system).transform(&gauge).unwrap(),
        complexify(&twisted)
    );
}

#[test]
fn pentagons_alone_allow_unequal_species() {
    let [plus, minus] = SIGNS.map(toric_twist);
    let ring = plus.ring();
    let [x, s] = &toric_gradings(ring);
    let mixed = plus.twist_by_cup([x, s, s]).unwrap();
    assert!(mixed.verify().unwrap().is_consistent());
    assert_eq!(tree_pentagon(&mixed), (2176, 0));

    // The charges are untouched, but the species carry opposite indicators.
    let charges = [t::ONE, t::PSI, t::E, t::M];
    assert_eq!(mixed.restrict(&charges), plus.restrict(&charges));
    for (species, sign) in [t::SIGMA_PLUS, t::SIGMA_MINUS].into_iter().zip(SIGNS) {
        let single = mixed.restrict(&[t::ONE, t::PSI, species]).unwrap();
        assert!(single.equivalence(&ising(sign)).unwrap().is_equivalent());
    }
    for other in [&plus, &minus] {
        let answer = complexify(&mixed)
            .equivalence_up_to(&complexify(other), &ring.automorphisms())
            .unwrap();
        assert!(matches!(answer, RelabelledEquivalence::Distinct(_)));
    }

    // Three independent cocycles realise all indicators of e, σ₊ and σ₋.
    let mut indicators = BTreeSet::new();
    for mask in 0..8 {
        let mut system = plus.clone();
        for (bit, cup) in [[x, x, x], [s, s, s], [x, s, s]].into_iter().enumerate() {
            if mask >> bit & 1 == 1 {
                system = system.twist_by_cup(cup).unwrap();
            }
        }
        assert!(system.verify().unwrap().is_consistent());
        let signs = [t::E, t::SIGMA_PLUS, t::SIGMA_MINUS]
            .map(|label| system.indicator(label).unwrap() == Some(Indicator::Positive));
        indicators.insert(signs);
    }
    assert_eq!(indicators.len(), 8);
}

#[test]
fn stabilisers_contain_one_gauge_beyond_natural_isomorphisms() {
    let system = toric_twist(Indicator::Positive);
    let ring = system.ring();
    let scalars: Vec<Surd> = [1, 2, -3, 5, 7, -2].map(Surd::integer).into();
    let natural = Gauge::natural(Arc::clone(ring), &scalars).unwrap();
    assert_eq!(system.transform(&natural).unwrap(), system);

    let signs = GaugeLattice::new(&system)
        .unwrap()
        .sign_stabilisers::<Surd>();
    let [extra] = &signs[..] else {
        panic!("one torsion pivot gives one sign")
    };
    assert_eq!(system.transform(extra).unwrap(), system);
    // Fusion commutes, so a natural isomorphism is symmetric in its factors.
    let asymmetric = |gauge: &Gauge<Surd>| {
        ring.vertices()
            .iter()
            .any(|&[a, b, c]| gauge.factor([a, b, c]) != gauge.factor([b, a, c]))
    };
    assert!(asymmetric(extra) && !asymmetric(&natural));

    let single = ising(Indicator::Positive);
    let lattice = GaugeLattice::new(&single).unwrap();
    assert!(lattice.sign_stabilisers::<Surd>().is_empty());
}

#[test]
fn self_dual_systems_fall_into_the_expected_classes() {
    assert_eq!(
        tambara_yamagami(&[1], Indicator::Negative).unwrap(),
        ising(Indicator::Negative)
    );
    for invalid in [&[0][..], &[1, 3], &[3, 3], &[4, 1]] {
        assert_eq!(
            tambara_yamagami(invalid, Indicator::Positive),
            Err(FusionError::InvalidForm)
        );
    }

    // The four symmetric invertible forms on two bits and both signs.
    let forms = [[1, 2], [3, 1], [2, 3], [2, 1]];
    let systems: Vec<FusionSystem<Surd>> = SIGNS
        .into_iter()
        .flat_map(|sign| forms.map(|form| tambara_yamagami(&form, sign).unwrap()))
        .collect();
    let relabellings = systems[0].ring().automorphisms();
    assert_eq!(relabellings.len(), 6);

    let mut classes: Vec<Vec<usize>> = Vec::new();
    for (index, system) in systems.iter().enumerate() {
        let report = system.verify().unwrap();
        assert_eq!(report.equations(), 1216);
        assert!(report.is_consistent() && report.is_unitary());
        assert_eq!(
            system.ring().integral_dimensions(),
            Some(vec![1, 1, 1, 1, 2])
        );

        let home = classes.iter().position(|class| {
            let answer = systems[class[0]].equivalence_up_to(system, &relabellings);
            matches!(answer.unwrap(), RelabelledEquivalence::Equivalent { .. })
        });
        match home {
            Some(home) => classes[home].push(index),
            None => classes.push(vec![index]),
        }
        // Without relabelling, all eight are pairwise distinct.
        for other in &systems[..index] {
            let Equivalence::Distinct(separation) = system.equivalence(other).unwrap() else {
                panic!("distinct bicharacters need a relabelling")
            };
            check_separation(system, other, &separation);
        }
    }
    assert_eq!(classes, [vec![0, 1, 2], vec![3], vec![4, 5, 6], vec![7]]);
}

#[test]
fn fibre_functors_are_obstructed_by_dimension_or_indicator() {
    for sign in SIGNS {
        for system in [ising(sign), toric_twist(sign)] {
            assert_eq!(system.ring().integral_dimensions(), None);
            assert_eq!(
                system.fibre_obstruction(),
                Ok(Some(FibreObstruction::Dimension {
                    label: 2,
                    square: 2
                }))
            );
        }
        let charges = toric_twist(sign).restrict(&[0, 1, 3, 4]).unwrap();
        assert_eq!(charges.fibre_obstruction(), Ok(None));
    }
    assert_eq!(
        pointed_z2(Indicator::Positive).fibre_obstruction(),
        Ok(None)
    );
    let odd = pointed_z2(Indicator::Negative);
    assert!(odd.verify().unwrap().is_consistent());
    let obstruction = Ok(Some(FibreObstruction::Indicator { label: 1 }));
    assert_eq!(odd.fibre_obstruction(), obstruction);
    let mut random = Random(11);
    let moved = odd.transform(&random.gauge(odd.ring())).unwrap();
    assert_eq!(moved.fibre_obstruction(), obstruction);

    // The golden ratio is irrational, but x² = 1 + x is no sum of invertibles.
    assert_eq!(
        fibonacci().dimension_obstruction(),
        Some(FibreObstruction::NoIntegralDimensions)
    );
}

fn fibonacci() -> FusionRing {
    FusionRing::new(["1", "x"], |a, b| match a + b {
        2 => vec![0, 1],
        sum => vec![sum],
    })
    .unwrap()
}

/// Counts trees by listing every sequence of intermediate channels.
fn enumerate(ring: &FusionRing, word: &[usize]) -> Vec<u128> {
    let mut paths = vec![vec![0]];
    for &label in word {
        paths = paths
            .iter()
            .flat_map(|path: &Vec<usize>| {
                let channels = ring.fuse(*path.last().unwrap(), label);
                channels.iter().map(move |&c| [&path[..], &[c]].concat())
            })
            .collect();
    }
    let mut counts = vec![0; ring.rank()];
    for path in paths {
        counts[*path.last().unwrap()] += 1;
    }
    counts
}

#[test]
fn counts_agree_with_explicit_paths() {
    let mut random = Random(99);
    let rings = [
        ising(Indicator::Positive).ring().as_ref().clone(),
        toric_twist(Indicator::Positive).ring().as_ref().clone(),
        tambara_yamagami(&[2, 1], Indicator::Positive)
            .unwrap()
            .ring()
            .as_ref()
            .clone(),
        fibonacci(),
    ];
    for ring in &rings {
        for length in 0..=9 {
            let word: Vec<usize> = (0..length).map(|_| random.below(ring.rank())).collect();
            let expected = enumerate(ring, &word);
            let counts = ring.count_channels(word).unwrap();
            for (label, &count) in expected.iter().enumerate() {
                assert_eq!(counts.get(label).unwrap().value(), Some(count));

                let word = vec![label; length];
                let powers = ring.count_copies(label, length as u64).unwrap();
                assert_eq!(powers, ring.count_channels(word.clone()).unwrap());
                for (total, count) in enumerate(ring, &word).into_iter().enumerate() {
                    let power = powers.get(total).unwrap();
                    assert_eq!(power.value(), Some(count));
                    assert_eq!(power.to_order().to_string(), count.to_string());
                }
            }
        }
    }
}

#[test]
fn a_million_defects_have_exact_counts() {
    let ring = Arc::clone(ising(Indicator::Positive).ring());
    let counts = ring.count_copies(2, 1_000_000).unwrap();
    for total in [0, 1] {
        assert_eq!(counts.get(total).unwrap().qubits(), Some(499_999));
    }
    assert_eq!(counts.get(2).unwrap().value(), Some(0));
    let odd = ring.count_copies(2, 999_999).unwrap();
    assert_eq!(odd.get(2).unwrap().to_string(), "2^499999");

    // Mixed species. The parity of σ₋ and of the charges fixes the totals.
    let ring = Arc::clone(toric_twist(Indicator::Negative).ring());
    let mut random = Random(5);
    let word: Vec<usize> = (0..1_000_000)
        .map(|_| [t::SIGMA_PLUS, t::SIGMA_MINUS][random.below(2)])
        .collect();
    let electric = word.iter().filter(|&&x| x == t::SIGMA_MINUS).count() % 2 == 1;
    let counts = ring.count_channels(word.iter().copied()).unwrap();
    for total in 0..6 {
        let expected = match total {
            t::ONE | t::PSI if !electric => Some(499_999),
            t::E | t::M if electric => Some(499_999),
            _ => None,
        };
        assert_eq!(counts.get(total).unwrap().qubits(), expected);
    }

    let extreme = ring.count_copies(t::SIGMA_PLUS, u64::MAX - 1).unwrap();
    assert_eq!(extreme.get(0).unwrap().qubits(), Some(u64::MAX / 2 - 1));
    let exact = ring.count_copies(t::SIGMA_PLUS, 202).unwrap();
    assert_eq!(
        exact.get(0).unwrap().to_order().to_string(),
        "1267650600228229401496703205376"
    );
    assert_eq!(
        fibonacci().count_copies(1, 1000),
        Err(FusionError::CountOverflow)
    );
}

#[test]
fn malformed_rings_are_rejected() {
    let build = |rule: fn(usize, usize) -> Vec<usize>| FusionRing::new(["1", "x"], rule);
    assert_eq!(
        FusionRing::new([""; 0], |_, _| vec![0]),
        Err(FusionError::EmptyRing)
    );
    for (rule, error) in [
        (
            (|_, _| vec![2]) as fn(usize, usize) -> Vec<usize>,
            FusionError::LabelOutOfBounds { label: 2, rank: 2 },
        ),
        (|_, _| vec![], FusionError::EmptyProduct { factors: [0, 0] }),
        (|_, _| vec![0], FusionError::UnitLaw { label: 1 }),
        (
            |a, b| {
                if a & b == 1 {
                    vec![0, 1, 1]
                } else {
                    vec![a ^ b]
                }
            },
            FusionError::Multiplicity { vertex: [1, 1, 1] },
        ),
        (
            |a, b| if a & b == 1 { vec![1] } else { vec![a ^ b] },
            FusionError::NoDual { label: 1 },
        ),
    ] {
        assert_eq!(build(rule), Err(error));
    }
    let nonassociative = FusionRing::new(["1", "x", "y"], |a, b| match (a, b) {
        (0, c) | (c, 0) => vec![c],
        (1, 1) | (2, 2) => vec![0],
        _ => vec![1],
    });
    assert!(matches!(
        nonassociative,
        Err(FusionError::NonAssociative { .. })
    ));
}

#[test]
fn malformed_requests_are_rejected() {
    let system = ising(Indicator::Positive);
    let ring = system.ring();
    assert_eq!(
        ring.grading(&[false, true, true]),
        Err(FusionError::NotAGrading { vertex: [1, 2, 2] })
    );
    assert_eq!(
        ring.grading(&[false]),
        Err(FusionError::WrongLength {
            expected: 3,
            actual: 1
        })
    );
    assert_eq!(
        ring.relabelling(&[0, 2, 1]),
        Err(FusionError::NotAnAutomorphism)
    );
    assert_eq!(
        ring.relabelling(&[0, 1, 1]),
        Err(FusionError::NotAnAutomorphism)
    );
    assert_eq!(
        Gauge::new(Arc::clone(ring), |v| Surd::integer(i64::from(
            v != [2, 2, 1]
        ))),
        Err(FusionError::ZeroGauge { vertex: [2, 2, 1] })
    );
    #[rustfmt::skip]
    let forbidden = Move { a: 2, b: 2, c: 2, d: 0, e: 0, f: 0 };
    assert_eq!(system.symbol(forbidden), None);
    assert_eq!(
        system.with_symbol(forbidden, Surd::one()),
        Err(FusionError::Inadmissible)
    );
    let other = toric_twist(Indicator::Positive);
    assert_eq!(system.equivalence(&other), Err(FusionError::RingMismatch));
    assert_eq!(
        system.transform(&Gauge::identity(Arc::clone(other.ring()))),
        Err(FusionError::RingMismatch)
    );
    assert_eq!(
        ring.count_channels([3]),
        Err(FusionError::LabelOutOfBounds { label: 3, rank: 3 })
    );
}

#[test]
fn cubic_torsion_is_resolved_or_refused() {
    let names = (0..9).map(|a| a.to_string());
    let ring = FusionRing::new(names, |a, b| {
        vec![(a / 3 + b / 3) % 3 * 3 + (a % 3 + b % 3) % 3]
    });
    let ring = Arc::new(ring.unwrap());
    let trivial = FusionSystem::new(Arc::clone(&ring), |_| Surd::one());
    let lattice = GaugeLattice::new(&trivial).unwrap();
    assert_eq!(lattice.torsion(), [3]);
    assert!(lattice.sign_stabilisers::<Surd>().is_empty());
    assert_eq!(trivial.canonicalise().unwrap().system, trivial);

    // Doubling a factor of nonzero weight makes the cubic monomial a power of
    // eight. The solver declines to extract its root. Other factors are undone.
    let cubic = lattice.pivots().iter().find(|pivot| pivot.degree == 3);
    let weight = cubic.unwrap().monomial.weight(&ring).unwrap();
    assert!(weight.iter().all(|w| w % 3 == 0));
    let (affected, unaffected): (Vec<usize>, Vec<usize>) =
        (0..weight.len()).partition(|&vertex| weight[vertex] != 0);
    assert_eq!((affected.len(), unaffected.len()), (4, 77));
    let sample = unaffected.iter().step_by(19);
    for &vertex in affected.iter().chain(sample) {
        let gauge = Gauge::new(Arc::clone(&ring), |v| {
            Surd::integer(1 + i64::from(v == ring.vertices()[vertex]))
        });
        let moved = trivial.transform(&gauge.unwrap()).unwrap();
        let answer = moved.canonicalise().map(|canonical| canonical.system);
        if weight[vertex] == 0 {
            assert_eq!(answer.as_ref(), Ok(&trivial));
        } else {
            assert_eq!(answer, Err(FusionError::UnsupportedTorsion { degree: 3 }));
        }
    }
}

#[test]
fn zero_entries_belong_to_the_gauge_class() {
    let system = ising(Indicator::Positive);
    let hollow = system.with_symbol(LOWER_RIGHT, Surd::zero()).unwrap();
    let Equivalence::Distinct(separation) = system.equivalence(&hollow).unwrap() else {
        panic!("a gauge change cannot create a zero")
    };
    assert!(matches!(separation, Separation::Support { .. }));
    check_separation(&system, &hollow, &separation);

    let mut random = Random(3);
    let moved = hollow.transform(&random.gauge(hollow.ring())).unwrap();
    assert!(hollow.equivalence(&moved).unwrap().is_equivalent());
    assert_eq!(
        hollow.canonicalise().unwrap().system,
        moved.canonicalise().unwrap().system
    );
}

#[test]
fn overflow_is_reported_as_inconclusive() {
    let system = ising(Indicator::Positive);
    let huge = Surd::from(Rational::new(i128::MAX, 1).unwrap());
    let broken = system.with_symbol(LOWER_RIGHT, huge).unwrap();
    assert!(matches!(broken.verify(), Err(FusionError::Scalar(_))));
}

#[test]
fn replay_rejects_mutated_or_incomplete_witnesses() {
    let [a, b] = SIGNS.map(ising);
    let mut random = Random(82);
    let moved = a.transform(&random.gauge(a.ring())).unwrap();
    let mut canonical = moved.canonicalise().unwrap();
    assert!(canonical.verify(&moved).unwrap());
    canonical.gauge = Gauge::identity(Arc::clone(a.ring()));
    canonical.system = moved.clone();
    assert!(!canonical.verify(&moved).unwrap());

    let positive = a.equivalence(&moved).unwrap();
    assert!(positive.verify(&a, &moved).unwrap());
    assert!(!positive.verify(&b, &moved).unwrap());
    let mut negative = moved.equivalence(&b).unwrap();
    assert!(negative.verify(&moved, &b).unwrap());
    let Equivalence::Distinct(Separation::Invariant { left, right, .. }) = &mut negative else {
        panic!()
    };
    *left = *right;
    assert!(!negative.verify(&moved, &b).unwrap());
    assert!(
        !Separation::Support { symbol: usize::MAX }
            .verify(&a, &b)
            .unwrap()
    );

    let names = a.ring().automorphisms();
    let mut separated = a.equivalence_up_to(&b, &names).unwrap();
    assert!(separated.verify(&a, &b, &names).unwrap());
    let RelabelledEquivalence::Distinct(ref mut parts) = separated else {
        panic!()
    };
    parts.pop();
    assert!(!separated.verify(&a, &b, &names).unwrap());
    let renamed = a.equivalence_up_to(&moved, &names).unwrap();
    assert!(renamed.verify(&a, &moved, &names).unwrap());
    assert!(!renamed.verify(&a, &moved, &[]).unwrap());

    let a = toric_twist(Indicator::Positive);
    let swap = a.ring().relabelling(&[0, 1, 2, 4, 3, 5]).unwrap();
    let b = a.relabel(&swap).unwrap();
    let mut nonreal = a.equivalence(&b).unwrap();
    assert!(nonreal.verify(&a, &b).unwrap());
    let Equivalence::Distinct(Separation::SquareClass { ratio, .. }) = &mut nonreal else {
        panic!()
    };
    *ratio = Surd::one();
    assert!(!nonreal.verify(&a, &b).unwrap());
}
