//! Fibonacci and Yang–Lee data against exhaustive prime-field searches, a
//! Kauffman bracket state sum, published values and systematic mutations.

use std::fmt;
use std::sync::Arc;

use canonicalisation::fibonacci::braiding::{braided, braided_family, classify_braided};
use canonicalisation::fibonacci::links::jones;
use canonicalisation::fibonacci::metric::{Positivity, positivity};
use canonicalisation::fibonacci::{
    BraidWord, BraidedSystem, FibonacciError, Golden, Metric, ModularData, ONE, Pentagonal,
    Radical, Species, TAU, classify, family, galois_conjugate, ring, system, tau_move, unitary,
};
use canonicalisation::fusion::fibre::FibreObstruction;
use canonicalisation::fusion::gauge::{GaugeLattice, Separation};
use canonicalisation::fusion::models::{Indicator, pointed_z2};
use canonicalisation::fusion::{
    Complex, Equivalence, FusionError, FusionRing, FusionSystem, Gauge, Rational, Scalar,
    ScalarError, Surd,
};

/// The integers modulo a prime. Used only as an exhaustive oracle.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Residue<const P: u64>(u64);

impl<const P: u64> Residue<P> {
    fn all() -> impl Iterator<Item = Self> + Clone {
        (0..P).map(Self)
    }
}

impl<const P: u64> fmt::Display for Residue<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} mod {P}", self.0)
    }
}

impl<const P: u64> Scalar for Residue<P> {
    fn zero() -> Self {
        Self(0)
    }
    fn one() -> Self {
        Self(1 % P)
    }
    fn try_add(&self, rhs: &Self) -> Result<Self, ScalarError> {
        Ok(Self((self.0 + rhs.0) % P))
    }
    fn try_mul(&self, rhs: &Self) -> Result<Self, ScalarError> {
        Ok(Self(self.0 * rhs.0 % P))
    }
    fn negated(&self) -> Self {
        Self((P - self.0) % P)
    }
    fn try_inverse(&self) -> Result<Self, ScalarError> {
        Self::all()
            .find(|x| x.0 * self.0 % P == 1)
            .ok_or(ScalarError::DivisionByZero)
    }
    fn conjugate(&self) -> Self {
        *self
    }
    fn square_root(&self) -> Result<Option<Self>, ScalarError> {
        Ok(Self::all().find(|x| x.0 * x.0 % P == self.0))
    }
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

    fn gauge<S: Scalar>(&mut self, choices: &[S]) -> Gauge<S> {
        Gauge::new(ring(), |_| choices[self.below(choices.len())].clone()).unwrap()
    }
}

fn golden(a: i64, b: i64) -> Golden {
    Golden::new(Rational::integer(a), Rational::integer(b))
}

fn golden_choices() -> Vec<Golden> {
    let half = Golden::new(Rational::new(-1, 2).unwrap(), Rational::ZERO);
    vec![
        golden(1, 0),
        golden(-1, 0),
        golden(3, 0),
        half,
        golden(0, 1),
        golden(2, -1),
        golden(-1, 2),
    ]
}

fn pentagonal_choices() -> Vec<Pentagonal> {
    let mut choices: Vec<_> = (0..5).map(Pentagonal::root).collect();
    choices.push(Pentagonal::embed(golden(-2, 1)));
    choices.push(Pentagonal::one().try_add(&Pentagonal::ZETA).unwrap());
    choices.push(Pentagonal::new(golden(2, 0), golden(0, 1)));
    choices
}

fn sum<S: Scalar>(terms: &[S]) -> S {
    terms
        .iter()
        .fold(S::zero(), |sum, x| sum.try_add(x).unwrap())
}

#[test]
fn both_tables_satisfy_all_fifty_pentagons() {
    for species in Species::ALL {
        let table = system(species);
        let report = table.verify().unwrap();
        assert_eq!(report.equations(), 50);
        assert!(report.is_consistent() && report.has_strict_unit());
        assert!(!report.is_unitary(), "this basis is not orthonormal");

        let a = species.parameter();
        assert_eq!(
            table.matrix([TAU; 4]).unwrap(),
            [[a, Golden::one()], [a, a.negated()]]
        );
        assert_eq!(table.indicator_scalar(TAU), Ok(Some(a)));
        let d = species.dimension();
        assert_eq!(d.try_mul(&d), d.try_add(&Golden::one()));
        assert_eq!(d.try_mul(&a), Ok(Golden::one()));
        assert_eq!(table.canonicalise().unwrap().system, table);
    }
    assert_eq!(Species::Fibonacci.dimension(), Golden::PHI);
    assert_eq!(Species::YangLee.dimension(), golden(1, -1));
    assert_eq!(family(&golden(1, 0)), Ok(None));
}

#[test]
fn every_single_symbol_change_is_detected() {
    for species in Species::ALL {
        let table = system(species);
        assert_eq!(table.symbols().len(), 15);
        for &index in table.ring().moves() {
            let value = *table.symbol(index).unwrap();
            for factor in [golden(-1, 0), golden(2, 0), golden(0, 1), golden(0, 0)] {
                let changed = table
                    .with_symbol(index, value.try_mul(&factor).unwrap())
                    .unwrap();
                assert!(!changed.verify().unwrap().is_consistent(), "{index:?}");
                assert_eq!(classify(&changed), Err(FibonacciError::InconsistentFusion));
            }
        }
        let corner = table
            .with_symbol(tau_move(TAU, TAU), species.parameter())
            .unwrap();
        assert_eq!(corner.verify().unwrap().failures().len(), 4);
    }
}

/// Lists all tables with strict unit over a prime field, without using gauges.
fn strict_solutions<const P: u64>() -> Vec<[Residue<P>; 5]> {
    let mut found = Vec::new();
    for code in 0..P.pow(5) {
        let x = [0, 1, 2, 3, 4].map(|i| Residue::<P>(code / P.pow(i) % P));
        let table = FusionSystem::new(ring(), |m| match (m.a & m.b & m.c, m.d, m.e, m.f) {
            (1, 0, _, _) => x[0],
            (1, _, e, f) => x[1 + 2 * e + f],
            _ => Residue::one(),
        });
        if table.verify().unwrap().is_consistent() {
            found.push(x);
        }
    }
    found
}

fn check_prime<const P: u64>(parameters: &[u64], roots: &[u64]) {
    let solutions = strict_solutions::<P>();
    // Each class contains one table for each nonzero upper right entry.
    assert_eq!(solutions.len() as u64, (P - 1) * parameters.len() as u64);
    for [f, p, q, u, v] in solutions {
        assert!(f.is_one() && parameters.contains(&p.0));
        assert_eq!((q.try_mul(&u), v), (Ok(p), p.negated()));
    }
    check_braidings::<P>(parameters, roots);
}

/// Tries every pair of nontrivial R-symbols for each table over a prime field.
fn check_braidings<const P: u64>(parameters: &[u64], roots: &[u64]) {
    let mut classes = Vec::new();
    for a in Residue::<P>::all() {
        let table = family(&a).unwrap();
        assert_eq!(table.is_some(), parameters.contains(&a.0));
        let Some(table) = table else { continue };
        let answer = classify(&table).unwrap();
        assert!(answer.verify(&table).unwrap() && answer.parameter == a);
        for r in Residue::all() {
            for s in Residue::all() {
                let braid = BraidedSystem::new(table.clone(), |vertex| match vertex {
                    [TAU, TAU, ONE] => r,
                    [TAU, TAU, _] => s,
                    _ => Residue::one(),
                })
                .unwrap();
                if braid.verify().unwrap().is_consistent() {
                    let root = classify_braided(&braid).unwrap().root;
                    assert_eq!(braided_family(&root).unwrap(), Some(braid));
                    classes.push(root.0);
                }
            }
        }
    }
    classes.sort_unstable();
    assert_eq!(classes, roots);
}

#[test]
fn prime_fields_contain_exactly_the_predicted_classes() {
    check_prime::<2>(&[], &[]);
    check_prime::<3>(&[], &[]);
    check_prime::<5>(&[2], &[1]);
    check_prime::<7>(&[], &[]);
    check_braidings::<11>(&[3, 7], &[3, 4, 5, 9]);
    // Both fusion classes exist modulo 19 but no braiding does.
    check_braidings::<19>(&[4, 14], &[]);
}

#[test]
fn characteristic_five_has_a_symmetric_degenerate_braiding() {
    let braid = braided_family(&Residue::<5>(1)).unwrap().unwrap();
    assert!(braid.fusion().verify().unwrap().is_consistent());
    assert!(braid.verify().unwrap().is_consistent());
    assert!(braid.is_symmetric().unwrap());
    let data = ModularData::fibonacci(&braid).unwrap();
    assert_eq!(data.total(), Ok(Residue(0)));
    let report = data.verify(&braid).unwrap();
    assert!(report.balanced && !report.nondegenerate && !report.verlinde);

    // Away from characteristic five no Fibonacci braiding is symmetric.
    for root in [3, 4, 5, 9] {
        let braid = braided_family(&Residue::<11>(root)).unwrap().unwrap();
        assert!(!braid.is_symmetric().unwrap());
        let data = ModularData::fibonacci(&braid).unwrap();
        assert!(data.verify(&braid).unwrap().is_modular());
    }
}

#[test]
fn seeded_gauges_are_undone_and_classified() {
    let mut random = Random(0xf1b0);
    for species in Species::ALL {
        let table = system(species);
        let lattice = GaugeLattice::new(&table).unwrap();
        assert_eq!((lattice.rank(), lattice.stabiliser_rank()), (3, 2));
        assert!(lattice.torsion().is_empty());
        for _ in 0..40 {
            let moved = table.transform(&random.gauge(&golden_choices())).unwrap();
            assert!(moved.verify().unwrap().is_consistent());
            assert_eq!(moved.canonicalise().unwrap().system, table);

            let mut answer = classify(&moved).unwrap();
            assert_eq!(answer.species(), Some(species));
            assert_eq!(answer.verify(&moved), Ok(true));
            answer.parameter = species.conjugate().parameter();
            assert_eq!(answer.verify(&moved), Ok(false));
            answer.parameter = golden(2, 0);
            assert_eq!(answer.verify(&moved), Ok(false));
            answer.parameter = species.parameter();
            let wrong = |v| golden(1 + i64::from(v == [TAU, TAU, ONE]), 0);
            let wrong = Gauge::new(ring(), wrong).unwrap();
            answer.gauge = answer.gauge.then(&wrong).unwrap();
            assert_eq!(answer.verify(&moved), Ok(false));
        }
    }
}

#[test]
fn galois_conjugation_is_not_a_gauge_change() {
    let mut random = Random(5);
    for species in Species::ALL {
        let gauge = random.gauge(&golden_choices());
        let moved = system(species).transform(&gauge).unwrap();
        let conjugate = galois_conjugate(&moved).unwrap();
        assert!(conjugate.verify().unwrap().is_consistent());
        assert_eq!(
            classify(&conjugate).unwrap().species(),
            Some(species.conjugate())
        );
        assert_eq!(galois_conjugate(&conjugate).unwrap(), moved);
        // Conjugation maps a gauge orbit to the conjugate orbit.
        let factors = gauge.factors().iter().map(|x| x.exchange().unwrap());
        let mut factors = factors.collect::<Vec<_>>().into_iter();
        let image = Gauge::new(ring(), |_| factors.next().unwrap()).unwrap();
        assert_eq!(
            system(species.conjugate()).transform(&image).unwrap(),
            conjugate
        );

        let answer = moved.equivalence(&conjugate).unwrap();
        assert!(answer.verify(&moved, &conjugate).unwrap());
        let Equivalence::Distinct(Separation::Invariant {
            monomial,
            left,
            right,
        }) = answer
        else {
            panic!("a gauge-invariant monomial separates the species")
        };
        assert!(monomial.weight(&ring()).unwrap().iter().all(|&w| w == 0));
        assert_ne!(left, right);
    }

    // Enlarging the field adds gauges but never joins the two classes.
    let [plus, minus] = Species::ALL.map(system);
    fn embed<S: Scalar>(table: &FusionSystem<Golden>, map: fn(Golden) -> S) -> FusionSystem<S> {
        table.map_symbols(|&x| map(x))
    }
    let braided = embed(&plus, Pentagonal::embed).equivalence(&embed(&minus, Pentagonal::embed));
    assert!(!braided.unwrap().is_equivalent());
    let radical = embed(&plus, Radical::embed).equivalence(&embed(&minus, Radical::embed));
    assert!(!radical.unwrap().is_equivalent());
}

#[test]
fn only_fibonacci_has_a_positive_metric() {
    let mut random = Random(31);
    for _ in 0..20 {
        let gauge = random.gauge(&golden_choices());
        let moved = system(Species::Fibonacci).transform(&gauge).unwrap();
        let Positivity::Positive(metric) = positivity(&moved).unwrap() else {
            panic!("1/φ is positive")
        };
        assert!(metric.is_positive().unwrap() && metric.preserved_by(&moved).unwrap());
        // Doubling the length of the cup breaks the isometry.
        let doubled = Metric::new(ring(), |v| {
            let factor = golden(1 + i64::from(v == [TAU, TAU, ONE]), 0);
            metric.length(v).unwrap().try_mul(&factor).unwrap()
        });
        assert!(!doubled.unwrap().preserved_by(&moved).unwrap());

        let moved = system(Species::YangLee).transform(&gauge).unwrap();
        let Positivity::Indefinite { entry, metric } = positivity(&moved).unwrap() else {
            panic!("-φ is negative")
        };
        assert!(metric.preserved_by(&moved).unwrap() && !metric.is_positive().unwrap());
        let excess = entry.try_mul(&entry).unwrap();
        let excess = excess.try_add(&golden(-1, 0)).unwrap();
        assert_eq!(excess.signum(), Ok(1));
    }
    let table = system(Species::Fibonacci);
    let flat = Metric::new(ring(), |_| Golden::one()).unwrap();
    assert_eq!(flat.preserved_by(&table), Ok(false));
    assert!(Metric::new(ring(), |_| Golden::zero()).is_err());
}

#[test]
fn the_unitary_table_needs_a_larger_field() {
    let table = unitary();
    let report = table.verify().unwrap();
    assert!(report.is_consistent() && report.is_unitary() && report.has_strict_unit());

    let rational = system(Species::Fibonacci).map_symbols(|&x| Radical::embed(x));
    let answer = rational.equivalence(&table).unwrap();
    assert!(answer.verify(&rational, &table).unwrap());
    let Equivalence::Equivalent(gauge) = answer else {
        panic!("the bases differ by the lengths of the vertices")
    };
    let irrational = |x: &Radical| !x.coordinates().1.is_zero();
    assert!(gauge.factors().iter().any(irrational));
    // In Q(√5) a unitary table would have an entry with square 1 - a² = a.
    assert_eq!(Golden::INVERSE_PHI.square_root(), Ok(None));
    assert_eq!(
        Golden::INVERSE_PHI.relative_norm(),
        Ok(Rational::integer(-1))
    );
}

#[test]
fn neither_species_has_a_fibre_functor() {
    for species in Species::ALL {
        assert_eq!(
            system(species).fibre_obstruction(),
            Ok(Some(FibreObstruction::NoIntegralDimensions))
        );
    }
    // Trees on n leaves are counted by consecutive Fibonacci numbers.
    let (mut previous, mut current) = (1, 0);
    for n in 0..=180 {
        let counts = ring().count_copies(TAU, n).unwrap();
        assert_eq!(counts.get(ONE).unwrap().value(), Some(previous));
        assert_eq!(counts.get(TAU).unwrap().value(), Some(current));
        (previous, current) = (current, previous + current);
    }
}

#[test]
fn four_roots_give_four_braidings() {
    let mut random = Random(77);
    assert!(braided(0).is_none() && braided(10).is_none());
    // Residue, spin of τ in fifths, central charge modulo four in fifths.
    for (k, spin, charge) in [(1, 3, 6), (2, 1, 2), (3, 4, 18), (4, 2, 14)] {
        let normal = braided(k).unwrap();
        let species = if k == 1 || k == 4 {
            Species::Fibonacci
        } else {
            Species::YangLee
        };
        assert_eq!(
            normal.fusion(),
            &system(species).map_symbols(|&x| Pentagonal::embed(x))
        );
        let report = normal.verify().unwrap();
        assert_eq!(report.equations(), 30);
        assert!(report.is_consistent() && report.is_unitary());
        assert!(!normal.is_symmetric().unwrap());
        assert_eq!(normal.reversed().unwrap(), braided(-k).unwrap());

        let data = ModularData::fibonacci(&normal).unwrap();
        assert!(data.verify(&normal).unwrap().is_modular());
        assert_eq!(data.links()[1][1], Pentagonal::one().negated());
        assert_eq!(data.spin(TAU), Rational::new(spin, 5).ok());
        assert_eq!(
            data.central_charge().unwrap(),
            Rational::new(charge, 5).ok()
        );

        for _ in 0..8 {
            let gauge = random.gauge(&pentagonal_choices());
            let moved = normal.transform(&gauge).unwrap();
            assert!(moved.verify().unwrap().is_consistent());
            let answer = classify_braided(&moved).unwrap();
            assert_eq!(answer.root, Pentagonal::root(k));
            assert_eq!(answer.verify(&moved), Ok(true));
            for other in (1..5).filter(|&other| other != k) {
                let wrong = braided(other).unwrap();
                assert_eq!(answer.verify(&wrong), Ok(false));
            }
        }
    }
}

#[test]
fn every_wrong_crossing_is_detected() {
    for k in 1..5 {
        let normal = braided(k).unwrap();
        for &vertex in normal.fusion().ring().vertices() {
            for j in 0..5 {
                for sign in [Pentagonal::one(), Pentagonal::one().negated()] {
                    let value = Pentagonal::root(j).try_mul(&sign).unwrap();
                    let changed = normal.with_symbol(vertex, value).unwrap();
                    assert_eq!(changed.verify().unwrap().is_consistent(), changed == normal);
                }
            }
            let hollow = normal.with_symbol(vertex, Pentagonal::zero()).unwrap();
            let report = hollow.verify().unwrap();
            assert_eq!(report.vanishing(), [vertex]);
            assert_eq!(report.equations(), 30);
            assert_eq!(
                classify_braided(&hollow),
                Err(FibonacciError::InconsistentBraiding)
            );
        }
        // The braiding of one species does not fit the F-symbols of the other.
        let other = braided(2 * k).unwrap();
        let mixed = BraidedSystem::new(other.fusion().clone(), |v| *normal.symbol(v).unwrap());
        assert!(!mixed.unwrap().verify().unwrap().is_consistent());
    }
}

/// The hexagon verifier knows nothing about the Fibonacci fusion rules.
#[test]
fn hexagons_agree_with_known_pointed_braidings() {
    type C = Complex<Surd>;
    let i = C::i();
    let units = [C::one(), i, C::one().negated(), i.negated()];
    for (indicator, valid) in [(Indicator::Positive, [0, 2]), (Indicator::Negative, [1, 3])] {
        let fusion = pointed_z2(indicator).map_symbols(|&x| C::from(x));
        for (j, value) in units.into_iter().enumerate() {
            let braid = BraidedSystem::new(fusion.clone(), |v| {
                if v == [1, 1, 0] { value } else { C::one() }
            })
            .unwrap();
            let report = braid.verify().unwrap();
            assert_eq!(report.equations(), 16);
            assert_eq!(report.is_consistent(), valid.contains(&j));
            if valid.contains(&j) {
                let data = ModularData::new(&braid, vec![C::one(); 2]).unwrap();
                assert_eq!(data.twists()[1], value);
                // The semions are modular. The boson and fermion are transparent.
                let modular = data.verify(&braid).unwrap().is_modular();
                assert_eq!(modular, indicator == Indicator::Negative);
                assert_eq!(braid.is_symmetric().unwrap(), !modular);
            }
        }
    }

    // The toric code, with labels e = 1 and m = 2.
    let klein = FusionRing::new(["1", "e", "m", "ψ"], |a, b| vec![a ^ b]).unwrap();
    let trivial = FusionSystem::new(Arc::new(klein), |_| Surd::one());
    let sign = |minus: bool| Surd::integer(if minus { -1 } else { 1 });
    let toric = BraidedSystem::new(trivial, |[a, b, _]| sign(a & 1 == 1 && b & 2 == 2)).unwrap();
    assert!(toric.verify().unwrap().is_consistent());
    let data = ModularData::new(&toric, vec![Surd::one(); 4]).unwrap();
    assert!(data.verify(&toric).unwrap().is_modular());
    assert_eq!(data.twists(), [1, 1, 1, -1].map(Surd::integer));
    assert_eq!(data.gauss_sums(), Ok([2, 2].map(Surd::integer)));

    // Permutations of three letters as pairs (rotation, reflection).
    let symmetric = FusionRing::new(["1", "r", "s", "x", "y", "z"], |a, b| {
        let turn = if a >= 3 { 3 - b % 3 } else { b % 3 };
        vec![(a % 3 + turn) % 3 + 3 * ((a / 3) ^ (b / 3))]
    })
    .unwrap();
    let group = FusionSystem::new(Arc::new(symmetric), |_| Surd::one());
    assert_eq!(
        BraidedSystem::new(group, |_| Surd::one()),
        Err(FibonacciError::Noncommutative { factors: [1, 3] })
    );
}

type Matrix = Vec<Vec<Pentagonal>>;

fn product(left: &Matrix, right: &Matrix) -> Matrix {
    let entry = |row: &[Pentagonal], column: usize| {
        let terms = row.iter().zip(right);
        sum(&terms
            .map(|(x, other)| x.try_mul(&other[column]).unwrap())
            .collect::<Vec<_>>())
    };
    left.iter()
        .map(|row| (0..row.len()).map(|column| entry(row, column)).collect())
        .collect()
}

fn word(strands: usize, crossings: &[i32]) -> BraidWord {
    BraidWord::new(strands, crossings.iter().copied()).unwrap()
}

#[test]
fn path_matrices_represent_the_braid_group() {
    const BUDGET: usize = 13;
    let dimensions = [[1, 0], [0, 1], [1, 1], [1, 2], [2, 3], [3, 5], [5, 8]];
    for k in 1..5 {
        let system = braided(k).unwrap();
        for (strands, dimension) in dimensions.iter().enumerate() {
            for total in [ONE, TAU] {
                let matrix = |crossings: &[i32]| {
                    let word = word(strands, crossings);
                    system.braid_matrix(TAU, total, &word, BUDGET).unwrap()
                };
                let identity = matrix(&[]);
                assert_eq!(identity.len(), dimension[total]);
                for i in 1..strands as i32 {
                    assert_eq!(matrix(&[i, -i]), identity);
                    assert_eq!(product(&matrix(&[i]), &matrix(&[-i])), identity);
                    for j in 1..strands as i32 {
                        let split = product(&matrix(&[i]), &matrix(&[j]));
                        assert_eq!(matrix(&[i, j]), split);
                        match (i - j).abs() {
                            0 => {}
                            1 => assert_eq!(matrix(&[i, j, i]), matrix(&[j, i, j])),
                            _ => assert_eq!(matrix(&[i, j]), matrix(&[j, i])),
                        }
                    }
                }
            }
        }
    }
}

/// `V = (-A³)^{-w} Σ_s A^{σ(s)} δ^{loops(s) - 1}` over all smoothings, with
/// `A = ζ^k` and `δ = -A² - A⁻²`. A positive crossing is `A·1 + A⁻¹·e`. The
/// word must not be empty.
fn bracket(word: &BraidWord, k: i64) -> Pentagonal {
    let (n, length) = (word.strands(), word.crossings().len());
    let power = |e: i64| Pentagonal::root(k * e);
    let delta = power(2).try_add(&power(-2)).unwrap().negated();
    let mut total = Pentagonal::zero();
    for mask in 0_u32..1 << length {
        // Node (level, strand) is an arc end between consecutive crossings.
        let mut parent: Vec<usize> = (0..n * length).collect();
        fn find(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }
        let mut exponent = 0;
        let mut loops = parent.len() as i64;
        let mut join = |x, y| {
            let (x, y) = (find(&mut parent, x), find(&mut parent, y));
            loops -= i64::from(x != y);
            parent[x] = y;
        };
        for (level, &crossing) in word.crossings().iter().enumerate() {
            let next = (level + 1) % length;
            let i = crossing.unsigned_abs() as usize - 1;
            let cup = mask >> level & 1 == 1;
            exponent += i64::from(crossing.signum()) * if cup { -1 } else { 1 };
            for strand in (0..n).filter(|s| !(i..i + 2).contains(s)) {
                join(level * n + strand, next * n + strand);
            }
            if cup {
                join(level * n + i, level * n + i + 1);
                join(next * n + i, next * n + i + 1);
            } else {
                join(level * n + i, next * n + i);
                join(level * n + i + 1, next * n + i + 1);
            }
        }
        let term = power(exponent).try_mul(&delta.try_pow(loops - 1).unwrap());
        total = total.try_add(&term.unwrap()).unwrap();
    }
    let w = word.writhe();
    let sign = Pentagonal::one().negated().try_pow(w).unwrap();
    total
        .try_mul(&power(-3 * w))
        .unwrap()
        .try_mul(&sign)
        .unwrap()
}

#[test]
fn closures_agree_with_the_kauffman_bracket() {
    let mut random = Random(0x70e5);
    for round in 0..60 {
        let strands = 2 + round % 4;
        let length = 2 + random.below(7);
        let crossings: Vec<i32> = (0..length)
            .map(|_| {
                let i = 1 + random.below(strands - 1) as i32;
                if random.below(2) == 0 { i } else { -i }
            })
            .collect();
        let word = word(strands, &crossings);
        for k in 1..5 {
            let value = jones(&word, k, 100).unwrap().unwrap();
            assert_eq!(value, bracket(&word, k), "{word:?} at {k}");
            // The mirror image has the complex conjugate value.
            let mirror = jones(&word.mirror(), k, 100).unwrap().unwrap();
            assert_eq!(mirror, value.conjugate());
        }
    }
}

#[test]
fn known_links_and_markov_moves() {
    // Coefficients of powers of √t, as pairs (exponent, coefficient).
    type Known<'a> = (&'a str, usize, &'a [i32], &'a [(i64, i64)]);
    let table: [Known; 7] = [
        ("unknot", 1, &[], &[(0, 1)]),
        ("two circles", 2, &[], &[(1, -1), (-1, -1)]),
        ("Hopf", 2, &[1, 1], &[(1, -1), (5, -1)]),
        ("trefoil", 2, &[1, 1, 1], &[(2, 1), (6, 1), (8, -1)]),
        (
            "figure eight",
            3,
            &[1, -2, 1, -2],
            &[(4, 1), (2, -1), (0, 1), (-2, -1), (-4, 1)],
        ),
        (
            "cinquefoil",
            2,
            &[1; 5],
            &[(4, 1), (8, 1), (10, -1), (12, 1), (14, -1)],
        ),
        (
            "Borromean rings",
            3,
            &[1, -2, 1, -2, 1, -2],
            &[
                (0, 4),
                (2, -2),
                (-2, -2),
                (4, 3),
                (-4, 3),
                (6, -1),
                (-6, -1),
            ],
        ),
    ];
    for (name, strands, crossings, polynomial) in table {
        for k in 1..5 {
            let terms: Vec<Pentagonal> = polynomial
                .iter()
                .map(|&(e, c)| {
                    let c = Pentagonal::embed(golden(c, 0));
                    Pentagonal::root(3 * k * e).try_mul(&c).unwrap()
                })
                .collect();
            let value = jones(&word(strands, crossings), k, 10).unwrap();
            assert_eq!(value, Some(sum(&terms)), "{name} at {k}");

            // Stabilise with either sign, conjugate and rotate.
            for sign in [1, -1] {
                let new = strands as i32 * sign;
                let longer = [crossings, &[new]].concat();
                assert_eq!(jones(&word(strands + 1, &longer), k, 10).unwrap(), value);
                let conjugated = [&[-new], &longer[..], &[new]].concat();
                assert_eq!(
                    jones(&word(strands + 1, &conjugated), k, 10).unwrap(),
                    value
                );
            }
        }
    }
}

#[test]
fn a_unitary_braid_has_infinite_order_by_its_conjugate() {
    // M = σ₁σ₂⁻¹ on three strands has determinant one and trace a².
    let (fibonacci, yang_lee) = (braided(1).unwrap(), braided(2).unwrap());
    let step = word(3, &[1, -2]);
    let [m, conjugate] =
        [&fibonacci, &yang_lee].map(|s| s.braid_matrix(TAU, TAU, &step, 2).unwrap());
    let trace = |m: &Matrix| sum(&[m[0][0], m[1][1]]);
    let determinant = |m: &Matrix| {
        let [x, y] = [(0, 0, 1, 1), (0, 1, 1, 0)].map(|(a, b, c, d)| m[a][b].try_mul(&m[c][d]));
        x.unwrap().try_add(&y.unwrap().negated()).unwrap()
    };
    assert!(determinant(&m).is_one() && determinant(&conjugate).is_one());
    assert_eq!(trace(&m), Pentagonal::embed(golden(2, -1)));
    assert_eq!(trace(&conjugate), Pentagonal::embed(golden(1, 1)));

    // The conjugate traces grow without bound, so no power is the identity.
    let (mut power, mut image) = (m.clone(), conjugate.clone());
    let mut last = golden(2, 0);
    for _ in 1..40 {
        let (value, zero) = trace(&image).coordinates();
        assert!(zero.is_zero());
        let growth = value.try_add(&last.negated()).unwrap();
        assert_eq!(growth.signum(), Ok(1));
        let back = trace(&power).automorphism(2).unwrap();
        assert_eq!(back, Some(Pentagonal::embed(value)));
        // The unitary traces stay between -2 and 2.
        let (bounded, _) = trace(&power).coordinates();
        for side in [bounded, bounded.negated()] {
            assert_eq!(side.try_add(&golden(2, 0)).unwrap().signum(), Ok(1));
        }
        last = value;
        power = product(&power, &m);
        image = product(&image, &conjugate);
    }
}

#[test]
fn malformed_requests_are_rejected() {
    for (strands, crossings, position) in [
        (3, vec![1, 0], 1),
        (3, vec![3], 0),
        (3, vec![2, -3], 1),
        (0, vec![1], 0),
        (2, vec![i32::MIN], 0),
    ] {
        let crossing = crossings[position];
        assert_eq!(
            BraidWord::new(strands, crossings),
            Err(FibonacciError::InvalidCrossing { position, crossing })
        );
    }
    let system = braided(1).unwrap();
    let long = word(500, &[1]);
    assert_eq!(
        system.braid_matrix(TAU, TAU, &long, 1000),
        Err(FibonacciError::PathBudgetExceeded { budget: 1000 })
    );
    assert_eq!(
        jones(&word(4, &[1]), 1, 2),
        Err(FibonacciError::PathBudgetExceeded { budget: 2 })
    );
    assert_eq!(jones(&word(2, &[1]), 5, 2), Ok(None));
    let label = FusionError::LabelOutOfBounds { label: 2, rank: 2 };
    assert_eq!(
        system.braid_matrix(TAU, 2, &word(2, &[]), 9),
        Err(label.into())
    );
    assert_eq!(
        system.with_symbol([ONE, ONE, TAU], Pentagonal::one()),
        Err(FusionError::Inadmissible.into())
    );

    let one = Pentagonal::one();
    assert_eq!(
        ModularData::new(&system, vec![one; 2])
            .map(drop)
            .unwrap_err(),
        FibonacciError::InvalidDimension { label: TAU }
    );
    assert!(ModularData::new(&system, vec![one]).is_err());

    let other = pointed_z2(Indicator::Positive).map_symbols(|_| Golden::one());
    assert_eq!(classify(&other), Err(FusionError::RingMismatch.into()));
    let huge = Golden::new(Rational::new(i128::MAX, 1).unwrap(), Rational::ONE);
    let table = canonicalisation::fibonacci::system(Species::Fibonacci);
    let overflow = table.with_symbol(tau_move(ONE, TAU), huge).unwrap();
    assert_eq!(
        classify(&overflow),
        Err(FusionError::Scalar(ScalarError::Overflow).into())
    );
}
