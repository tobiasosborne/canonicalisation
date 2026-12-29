use std::collections::{BTreeMap, HashMap};
use std::path::Path;
use std::process::Command;

use canonicalisation::Sign;
use canonicalisation::invar::{
    Canoniser, Case, Census, Contraction, Error, Evidence, Expression, Geometry, Hierarchy,
    Identity, Monomial, Options, Reduction, Source, Stage, connected_scalars, scalars,
};
use canonicalisation::linear::{Rational, Vector, read_certificate, read_system, verify};

const FULL: bool = !cfg!(debug_assertions);

/// Tables 1 and 2 of arXiv:0802.1274. The columns are `Canon`, `Invars`,
/// `Cyclic`, `Bianchi`, `Commute` and `4D`.
const PUBLISHED: [(&str, [u64; 6]); 48] = [
    ("0", [1, 1, 1, 1, 1, 1]),
    ("0,0", [4, 3, 2, 2, 2, 2]),
    ("2", [2, 2, 2, 1, 1, 1]),
    ("0,0,0", [13, 9, 5, 5, 5, 3]),
    ("0,2", [14, 12, 9, 5, 3, 3]),
    ("1,1", [12, 12, 9, 4, 4, 4]),
    ("4", [12, 12, 11, 6, 1, 1]),
    ("0,0,0,0", [57, 38, 15, 15, 15, 4]),
    ("0,0,2", [119, 99, 48, 27, 15, 10]),
    ("0,1,1", [137, 125, 63, 23, 23, 17]),
    ("0,4", [138, 126, 84, 47, 3, 3]),
    ("1,3", [138, 138, 95, 32, 5, 5]),
    ("2,2", [89, 86, 59, 23, 7, 7]),
    ("6", [105, 105, 90, 50, 1, 1]),
    ("0,0,0,0,0", [288, 204, 54, 54, 54, 5]),
    ("0,0,0,2", [1193, 1020, 313, 175, 79, 26]),
    ("0,0,1,1", [1922, 1749, 564, 194, 194, 76]),
    ("0,0,4", [1647, 1473, 648, 361, 17, 12]),
    ("0,1,3", [3237, 3099, 1387, 442, 53, 42]),
    ("0,2,2", [1735, 1622, 727, 244, 46, 34]),
    ("1,1,2", [1641, 1617, 741, 143, 67, 52]),
    ("0,6", [1770, 1665, 1025, 570, 3, 3]),
    ("1,5", [1770, 1770, 1115, 362, 5, 5]),
    ("2,4", [1770, 1746, 1093, 356, 9, 9]),
    ("3,3", [962, 962, 612, 211, 9, 9]),
    ("8", [1155, 1155, 945, 525, 1, 1]),
    ("0,0,0,0,0,0", [2070, 1613, 270, 270, 270, 8]),
    ("0,0,0,0,2", [14408, 12722, 2495, 1371, 549, 66]),
    ("0,0,0,1,1", [29427, 27022, 5439, 1725, 1725, 245]),
    ("0,0,0,4", [21750, 19617, 5622, 3094, 99, 37]),
    ("0,0,1,3", [64635, 60984, 17662, 5440, 577, 242]),
    ("0,0,2,2", [33252, 30974, 9030, 2861, 445, 169]),
    ("0,1,1,2", [64500, 62465, 18272, 3226, 1235, 505]),
    ("1,1,1,1", [5684, 5606, 1733, 210, 210, 86]),
    ("0,0,6", [27675, 25590, 10600, 5840, 17, 12]),
    ("0,1,5", [54930, 53160, 22330, 6938, 55, 44]),
    ("0,2,4", [54930, 52764, 22063, 6861, 93, 72]),
    ("1,1,4", [27540, 27396, 11695, 2121, 83, 66]),
    ("0,3,3", [27986, 27024, 11402, 3597, 68, 53]),
    ("1,2,3", [54930, 54654, 23255, 4204, 212, 171]),
    ("2,2,2", [9280, 9104, 3879, 715, 66, 49]),
    ("0,8", [26670, 25515, 14910, 8225, 3, 3]),
    ("1,7", [26670, 26670, 15855, 5000, 5, 5]),
    ("2,6", [26670, 26460, 15675, 4950, 9, 9]),
    ("3,5", [26670, 26670, 15855, 5000, 11, 11]),
    ("4,4", [13685, 13607, 8111, 2615, 12, 12]),
    ("10", [15120, 15120, 11970, 6615, 1, 1]),
    ("0,0,0,0,0,0,0", [19610, 16532, 1639, 1639, 1639, 7]),
];

/// Table 3. The columns are the same.
const PUBLISHED_DUAL: [(&str, [u64; 6]); 15] = [
    ("0*", [1, 1, 0, 0, 0, 0]),
    ("0,0*", [5, 4, 1, 1, 1, 1]),
    ("2*", [3, 3, 0, 0, 0, 0]),
    ("0,0,0*", [35, 27, 6, 6, 6, 2]),
    ("0,2*", [63, 58, 13, 5, 1, 1]),
    ("1,1*", [36, 36, 9, 2, 2, 2]),
    ("4*", [32, 32, 11, 4, 0, 0]),
    ("0,0,0,0*", [288, 232, 40, 40, 40, 1]),
    ("0,0,2*", [1059, 967, 212, 98, 29, 6]),
    ("0,1,1*", [1095, 1047, 236, 54, 54, 13]),
    ("0,4*", [920, 876, 285, 128, 1, 1]),
    ("1,3*", [920, 920, 296, 60, 2, 2]),
    ("2,2*", [484, 478, 163, 37, 3, 3]),
    ("6*", [435, 435, 220, 95, 0, 0]),
    ("0,0,0,0,0*", [3031, 2582, 330, 330, 330, 2]),
];

const GENERAL: [Stage; 4] = [Stage::Slots, Stage::Cyclic, Stage::Bianchi, Stage::Commute];

fn case(text: &str) -> Case {
    text.parse().unwrap()
}

fn read(text: &str) -> Expression {
    text.parse().unwrap()
}

/// Products are needed for the identities of a dimension.
fn options(dimension: Option<usize>) -> Options {
    Options {
        products: dimension.is_some(),
        dimension,
        ..Options::default()
    }
}

#[test]
fn characters_give_the_published_columns() {
    let rows = PUBLISHED.iter().chain(&PUBLISHED_DUAL);
    for (name, row) in rows {
        let case = case(name);
        if !FULL && case.slots() > 20 {
            continue;
        }
        assert_eq!(scalars(&case, Stage::Slots, None), row[0], "{case}");
        let counts = GENERAL.map(|stage| connected_scalars(&case, stage));
        assert_eq!(counts, row[1..5], "{case}");
        // Dimensions from half the number of slots on impose nothing.
        let high = scalars(&case, Stage::Commute, Some(case.slots() / 2));
        assert_eq!(high, scalars(&case, Stage::Commute, None));
        assert!(scalars(&case, Stage::Commute, Some(4)) <= high);
    }
}

#[test]
fn the_published_cases_are_all_cases() {
    let mut names = Vec::new();
    for order in (2..=12).step_by(2) {
        names.extend(Case::of_order(order).unwrap());
    }
    names.push(case("0,0,0,0,0,0,0"));
    let mut published: Vec<Case> = PUBLISHED.iter().map(|(name, _)| case(name)).collect();
    names.sort();
    published.sort();
    assert_eq!(names, published);
    assert!(Case::of_order(3).unwrap().is_empty());
    assert_eq!(case("8").closure().unwrap(), Case::of_order(10).unwrap());
    let reached = case("0,1,3").closure().unwrap();
    assert_eq!(reached, [case("0,0,1,1"), case("0,1,3")]);
}

/// The last column of Tables 1 and 2 where it differs from the one before.
const DUALS: [(&str, u64); 13] = [
    ("0,0,0,0", 3),
    ("0,0,0,0,0", 3),
    ("0,0,0,2", 25),
    ("0,0,1,1", 74),
    ("0,0,0,0,0,0", 4),
    ("0,0,0,0,2", 58),
    ("0,0,0,1,1", 228),
    ("0,0,0,4", 36),
    ("0,0,1,3", 240),
    ("0,0,2,2", 165),
    ("0,1,1,2", 503),
    ("1,1,1,1", 83),
    ("0,0,0,0,0,0,0", 3),
];

/// Pairs of dual cases whose product has the factors of the given case.
fn dual_pairs(case: &Case) -> Vec<[Case; 2]> {
    let orders: Vec<usize> = case.orders().iter().map(|&k| usize::from(k)).collect();
    let mut pairs: Vec<[Case; 2]> = (1..(1 << orders.len()) - 1)
        .filter_map(|set: usize| {
            let part = |side: usize| {
                let own = (orders.iter().enumerate()).filter(|(i, _)| set >> i & 1 == side);
                Case::dual(&own.map(|(_, &k)| k).collect::<Vec<_>>()).ok()
            };
            let mut pair = [part(0)?, part(1)?];
            pair.sort();
            Some(pair)
        })
        .collect();
    pairs.sort();
    pairs.dedup();
    pairs
}

/// Two volume forms make a metric expression. So the product of two dual
/// scalars is an ordinary scalar, which the paper then no longer counts.
#[test]
fn products_of_two_duals_explain_the_last_column() {
    let dual: HashMap<Case, u64> = (PUBLISHED_DUAL.iter())
        .map(|(name, row)| (case(name), row[5]))
        .collect();
    let count = |c: &Case| dual.get(c).copied();
    let expected: HashMap<Case, u64> = DUALS.iter().map(|(n, left)| (case(n), *left)).collect();
    let mut removed = 0;
    for (name, row) in PUBLISHED {
        let case = case(name);
        let products: u64 = (dual_pairs(&case).iter())
            .map(|[a, b]| match (count(a), count(b)) {
                (Some(n), _) if a == b => n * (n + 1) / 2,
                (Some(m), Some(n)) => m * n,
                (Some(0), None) | (None, Some(0)) => 0,
                _ => panic!("{a} and {b} are not in Table 3"),
            })
            .sum();
        assert_eq!(
            expected.get(&case).unwrap_or(&row[5]) + products,
            row[5],
            "{case}"
        );
        removed += products;
    }
    assert_eq!(removed, 51);
}

/// Metrics show that those products are independent of each other and of all
/// products of ordinary scalars. So they do replace as many scalars.
#[test]
fn products_of_two_duals_are_independent() {
    let cases: &[&str] = if FULL {
        &["0,0,0,0", "0,0,0,2", "0,1,3"]
    } else {
        &["0,0,0,0"]
    };
    for name in cases {
        let reduction = Reduction::new(&[case(name)], options(Some(4))).unwrap();
        let connected = |own: &Case| -> Vec<Monomial> {
            let reduction = Reduction::new(std::slice::from_ref(own), options(Some(4))).unwrap();
            (reduction.basis(Stage::Dimension).unwrap().into_iter())
                .filter(|m| m.parts().len() == 1 && m.case().as_ref() == Some(own))
                .cloned()
                .collect()
        };
        let basis = reduction.basis(Stage::Dimension).unwrap();
        let mut functions: Vec<Vec<Monomial>> = (basis.iter().filter(|m| m.parts().len() > 1))
            .map(|&m| vec![m.clone()])
            .collect();
        let ordinary = functions.len();
        for own in reduction.hierarchy().cases() {
            for [a, b] in dual_pairs(own) {
                let (left, right) = (connected(&a), connected(&b));
                for (i, x) in left.iter().enumerate() {
                    let least = if a == b { i } else { 0 };
                    functions.extend(right[least..].iter().map(|y| vec![x.clone(), y.clone()]));
                }
            }
        }
        let duals = functions.len() - ordinary;
        let left: u64 = (reduction.hierarchy().cases().iter())
            .map(|own| {
                let all = PUBLISHED.iter().find(|row| case(row.0) == *own).unwrap().1[5];
                (DUALS.iter().find(|row| case(row.0) == *own)).map_or(all, |row| row.1)
            })
            .sum();
        assert_eq!(basis.len() - ordinary - duals, left as usize, "{name}");
        let top = usize::from(*case(name).orders().last().unwrap());
        let mut matrix: Vec<Vec<u64>> = (0..functions.len() as u64)
            .map(|seed| {
                let metric = Geometry::random(4, top, 500 + seed).unwrap();
                let value = |m: &Monomial| u128::from(metric.evaluate_monomial(m).unwrap());
                (functions.iter())
                    .map(|f| f.iter().fold(1, |v, m| v * value(m) % PRIME) as u64)
                    .collect()
            })
            .collect();
        assert_eq!(rank(&mut matrix), functions.len(), "{name}");
    }
}

/// Without the terms of more curvatures each case stands alone.
#[test]
fn graded_relations_give_the_same_counts() {
    let mut cases = vec!["0,2", "1,1", "4", "1,3", "2,2", "0,2*"];
    if FULL {
        cases.extend([
            "0,1,3", "0,2,2", "8", "0,8", "4,4", "2,2,2", "1,1,1,1", "0,1,1*",
        ]);
    }
    for name in cases {
        let options = Options {
            remainder: false,
            ..Options::default()
        };
        let reduction = Reduction::new(&[case(name)], options).unwrap();
        assert_eq!(reduction.hierarchy().cases(), [case(name)]);
        let (_, row) = (PUBLISHED.iter().chain(&PUBLISHED_DUAL))
            .find(|r| r.0 == name)
            .unwrap();
        for stage in GENERAL {
            let count = reduction.basis(stage).unwrap().len();
            assert_eq!(count as u64, row[stage as usize + 1], "{name} {stage}");
        }
    }
}

/// Solves the explicit relations and counts what is left of each case.
fn check_explicit(name: &str, dimension: Option<usize>) {
    let reduction = Reduction::new(&[case(name)], options(dimension)).unwrap();
    let hierarchy = reduction.hierarchy();
    let system = reduction.system();
    let last = if dimension.is_some() {
        Stage::Dimension
    } else {
        Stage::Commute
    };
    let certificate = reduction.quotient(last).unwrap().certificate();
    assert_eq!(
        verify(system, certificate).unwrap().len(),
        system.stages().len()
    );
    let table: HashMap<Case, [u64; 6]> = (PUBLISHED.iter().chain(&PUBLISHED_DUAL))
        .map(|(name, row)| (case(name), *row))
        .collect();
    for own in hierarchy.cases() {
        let published = table[own];
        for stage in Stage::ALL {
            let Ok(basis) = reduction.basis(stage) else {
                assert!(dimension.is_none() && stage == Stage::Dimension);
                continue;
            };
            let basis: Vec<_> = basis
                .into_iter()
                .filter(|m| m.case().as_ref() == Some(own))
                .collect();
            let connected = basis.iter().filter(|m| m.parts().len() == 1).count();
            assert_eq!(
                connected as u64,
                published[stage as usize + 1],
                "{own} {stage}"
            );
            if let Some(d) = dimension {
                let total = match stage {
                    Stage::Dimension => scalars(own, Stage::Commute, Some(d)),
                    _ => scalars(own, stage, None),
                };
                assert_eq!(basis.len() as u64, total, "{own} {stage}");
            }
        }
    }
}

#[test]
fn explicit_relations_give_the_published_columns() {
    // Exact commutators, so each case includes all cases that they reach.
    for name in ["0", "0,0,0", "4", "1,3", "2,2", "0,2*", "1,1*"] {
        check_explicit(name, None);
    }
    for name in ["0,0", "0,0,0", "4", "0,1,1", "0,0,0*", "0,2*"] {
        check_explicit(name, Some(4));
    }
    if FULL {
        check_explicit("6", None);
        check_explicit("0,1,3", None);
        check_explicit("1,3", Some(4));
        check_explicit("0,1,3", Some(4));
        check_explicit("1,3*", Some(4));
    }
}

#[test]
fn an_exhaustive_search_finds_no_further_dimension_identity() {
    let cases: &[&str] = if FULL {
        &["4", "1,3", "0,0,2"]
    } else {
        &["0,2", "1,1"]
    };
    for name in cases {
        for dimension in [2, 3, 4] {
            let sampled = options(Some(dimension));
            let exhaustive = Options {
                exhaustive: true,
                ..sampled
            };
            let a = Reduction::new(&[case(name)], sampled).unwrap();
            let b = Reduction::new(&[case(name)], exhaustive).unwrap();
            // Different rows, but the same normal forms.
            assert_eq!(rules(&a), rules(&b), "{name} in dimension {dimension}");
        }
    }
}

/// The normal form of each scalar in the last quotient.
fn rules(reduction: &Reduction) -> Vec<Vector> {
    let quotient = reduction.quotient(Stage::Dimension).unwrap();
    (0..reduction.hierarchy().columns().len())
        .map(|c| quotient.normal_form(&Vector::unit(c)).unwrap())
        .collect()
}

/// Tries all 145,312 sources of the closure of `{0,1,3}` in dimension four.
///
/// `cargo test --release --test invar -- --ignored`
#[test]
#[ignore = "takes a minute in a release build"]
fn the_main_case_has_no_further_dimension_identity() {
    let sampled = options(Some(4));
    let exhaustive = Options {
        exhaustive: true,
        ..sampled
    };
    let a = Reduction::new(&[case("0,1,3")], sampled).unwrap();
    let b = Reduction::new(&[case("0,1,3")], exhaustive).unwrap();
    assert_eq!(a.basis(Stage::Commute).unwrap().len(), 287);
    assert_eq!(b.basis(Stage::Dimension).unwrap().len(), 152);
    assert_eq!(rules(&a), rules(&b));
}

/// Adds up a dimension identity in all orders of the marks.
#[test]
fn alternations_include_every_order() {
    fn visit(
        right: &mut Vec<usize>,
        fixed: usize,
        negative: bool,
        add: &mut dyn FnMut(&[usize], bool),
    ) {
        if fixed == right.len() {
            return add(right, negative);
        }
        for i in fixed..right.len() {
            right.swap(fixed, i);
            visit(right, fixed + 1, negative ^ (i != fixed), add);
            right.swap(fixed, i);
        }
    }
    let mut canoniser = Canoniser::default();
    let mut nontrivial = 0;
    for text in [
        "dimension 1 {0,0} 01eef0f1",
        "dimension 2 {0,0,0} eee00112f2ff",
        "dimension 2 {0,2} eee0f1ff01",
        "dimension 3 {0,0,2} eeef0112eff02f",
        "dimension 4 {0,0,0} eeeeefffff00",
        "dimension 4 {0,1,1} e0e1ffffe1e0fe",
        "dimension 4 {0,0}* eef0eff0eeff",
        "dimension 4 {0,0,0}* eeee0f1ffe1f02f2",
        "dimension 5 {0,0,0} eeeeeeffffff",
    ] {
        let source: Source = text.parse().unwrap();
        let word = source.word();
        let slots = |mark: u8| {
            (0..word.len())
                .filter(|&s| word[s] == mark)
                .collect::<Vec<_>>()
        };
        let (left, mut right) = (slots(14), slots(15));
        let mut sum = Expression::default();
        visit(&mut right, 0, false, &mut |right, negative| {
            let mut names = word.clone();
            for (i, (&a, &b)) in left.iter().zip(right).enumerate() {
                (names[a], names[b]) = (20 + i as u8, 20 + i as u8);
            }
            let mut rest = names.as_slice();
            let mut factors = Vec::new();
            for &k in source.case().orders() {
                let (factor, tail) = rest.split_at(4 + usize::from(k));
                factors.push(factor.to_vec());
                rest = tail;
            }
            let term = Contraction::new(factors, rest.try_into().ok()).unwrap();
            let sign = Rational::from(if negative { -1 } else { 1 });
            sum.add_contraction(&term, &sign, &mut canoniser);
        });
        assert_eq!(relation(&source, true), sum, "{text}");
        nontrivial += usize::from(!sum.is_zero());
    }
    assert!(nontrivial >= 6, "{nontrivial}");
}

#[test]
fn the_orbits_cover_all_contractions() {
    let mut cases = vec![
        "0", "2", "0,0", "0,0,0", "1,1", "0,1,1", "1,3", "0,0*", "1,1*",
    ];
    if FULL {
        cases.extend(["0,0,0,0", "0,1,3", "0,0,1,1", "0,1,1*", "10"]);
    }
    for name in cases {
        let case = case(name);
        for connected in [false, true] {
            let census = Census::new(&case, connected);
            assert!(census.is_complete(), "{case}");
            let expected = if connected {
                connected_scalars(&case, Stage::Slots)
            } else {
                scalars(&case, Stage::Slots, None)
            };
            assert_eq!(census.surviving as u64, expected, "{case}");
        }
    }
}

/// A small deterministic generator.
struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n as u64) as usize
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.below(i + 1));
        }
    }

    fn contraction(&mut self, case: &Case) -> Contraction {
        let mut names: Vec<u8> = (0..case.slots() as u8 / 2).flat_map(|n| [n, n]).collect();
        self.shuffle(&mut names);
        let mut rest = names.as_slice();
        let mut take = |n: usize| {
            let (head, tail) = rest.split_at(n);
            rest = tail;
            head.to_vec()
        };
        let factors = case
            .orders()
            .iter()
            .map(|&k| take(4 + usize::from(k)))
            .collect();
        let last = case.is_dual().then(|| take(4).try_into().unwrap());
        Contraction::new(factors, last).unwrap()
    }
}

const RIEMANN: [([usize; 4], bool); 8] = [
    ([0, 1, 2, 3], false),
    ([1, 0, 2, 3], true),
    ([0, 1, 3, 2], true),
    ([1, 0, 3, 2], false),
    ([2, 3, 0, 1], false),
    ([3, 2, 0, 1], true),
    ([2, 3, 1, 0], true),
    ([3, 2, 1, 0], false),
];

/// All notations for a product of undifferentiated or differentiated
/// curvatures, by applying every slot symmetry and order of the factors.
fn brute_force(contraction: &Contraction) -> (Vec<u8>, [bool; 2]) {
    fn rename(word: &[u8]) -> Vec<u8> {
        let mut seen: Vec<u8> = Vec::new();
        word.iter()
            .map(|n| {
                let known = seen.iter().position(|m| m == n);
                known.unwrap_or_else(|| {
                    seen.push(*n);
                    seen.len() - 1
                }) as u8
            })
            .collect()
    }
    fn visit(
        rest: &mut Vec<Vec<u8>>,
        word: &mut Vec<u8>,
        negative: bool,
        best: &mut BTreeMap<Vec<u8>, [bool; 2]>,
    ) {
        if rest.is_empty() {
            best.entry(rename(word)).or_default()[usize::from(negative)] = true;
            return;
        }
        let least = rest.iter().map(Vec::len).min().unwrap();
        for i in 0..rest.len() {
            if rest[i].len() != least {
                continue;
            }
            let factor = rest.remove(i);
            for (slots, odd) in RIEMANN {
                let length = word.len();
                word.extend(slots.map(|s| factor[s]));
                word.extend(&factor[4..]);
                visit(rest, word, negative ^ odd, best);
                word.truncate(length);
            }
            rest.insert(i, factor);
        }
    }
    let mut all = BTreeMap::new();
    visit(
        &mut contraction.factors().to_vec(),
        &mut Vec::new(),
        false,
        &mut all,
    );
    all.pop_first().unwrap()
}

#[test]
fn least_words_agree_with_all_notations() {
    let mut random = Random(0x1234_5678_9abc_def1);
    let mut canoniser = Canoniser::default();
    let mut signs = [0; 3];
    for name in ["0,0", "0,2", "1,1", "4", "0,1,1", "1,3"] {
        let case = case(name);
        for _ in 0..if FULL { 400 } else { 30 } {
            let input = random.contraction(&case);
            let output = canoniser.canonicalise(&input);
            let (word, reached) = brute_force(&input);
            let sign = match reached {
                [true, true] => Sign::Zero,
                [true, false] => Sign::Positive,
                _ => Sign::Negative,
            };
            assert_eq!(output.sign, sign, "{input}");
            signs[reached[0] as usize + 2 * reached[1] as usize - 1] += 1;
            if let [part] = output.monomial.parts() {
                assert_eq!(part.word(), word, "{input}");
            }
        }
    }
    assert!(signs.iter().all(|&n| n > 10), "{signs:?}");
}

#[test]
fn every_notation_has_the_same_normal_order() {
    let mut random = Random(77);
    let mut canoniser = Canoniser::default();
    for name in ["0,0,0,0", "0,1,3", "0,0,1,1", "8", "0,1,1*", "0,0,0*"] {
        let case = case(name);
        for _ in 0..if FULL { 200 } else { 20 } {
            let input = random.contraction(&case);
            let mut negative = false;
            let mut factors = input.factors().to_vec();
            for factor in &mut factors {
                let (slots, odd) = RIEMANN[random.below(8)];
                let old: Vec<u8> = factor.clone();
                (0..4).for_each(|i| factor[i] = old[slots[i]]);
                negative ^= odd;
            }
            random.shuffle(&mut factors);
            let last = input.alternating().map(|mut slots| {
                let i = random.below(3);
                slots.swap(i, i + 1);
                negative ^= true;
                slots
            });
            let mut names: Vec<u8> = (0..case.slots() as u8 / 2).map(|n| 3 * n + 40).collect();
            random.shuffle(&mut names);
            let rename = |n: &u8| names[usize::from(*n)];
            let factors = factors
                .iter()
                .map(|f| f.iter().map(rename).collect())
                .collect();
            let other = Contraction::new(factors, last.map(|s| s.map(|n| rename(&n)))).unwrap();
            let (a, b) = (
                canoniser.canonicalise(&input),
                canoniser.canonicalise(&other),
            );
            assert_eq!(a.monomial, b.monomial);
            let expected = match (a.sign, negative) {
                (Sign::Positive, true) => Sign::Negative,
                (Sign::Negative, true) => Sign::Positive,
                (sign, _) => sign,
            };
            assert_eq!(b.sign, expected, "{input} and {other}");
        }
    }
}

/// Applies a map of slots and returns the sign, checking that it is allowed.
fn replay(input: &Contraction, map: &[usize]) -> (Vec<Vec<u8>>, bool) {
    let mut tensors = input.factors().to_vec();
    tensors.extend(input.alternating().map(|s| s.to_vec()));
    let mut starts = vec![0];
    for tensor in &tensors {
        starts.push(starts.last().unwrap() + tensor.len());
    }
    let names: Vec<u8> = tensors.concat();
    let mut used = vec![false; tensors.len()];
    let mut out = Vec::new();
    let mut negative = false;
    let mut at = 0;
    while at < map.len() {
        let factor = (0..tensors.len())
            .find(|&i| map[at] < starts[i + 1])
            .unwrap();
        assert!(!std::mem::replace(&mut used[factor], true));
        let slots: Vec<usize> = map[at..at + tensors[factor].len()]
            .iter()
            .map(|s| s - starts[factor])
            .collect();
        if factor == input.factors().len() {
            let inversions = (0..4).flat_map(|i| (0..i).map(move |j| (j, i)));
            negative ^= inversions.filter(|&(j, i)| slots[j] > slots[i]).count() % 2 == 1;
        } else {
            assert!(slots[4..].iter().copied().eq(4..slots.len()));
            let turn = RIEMANN
                .iter()
                .find(|(turn, _)| slots[..4] == *turn)
                .unwrap();
            negative ^= turn.1;
        }
        out.push(slots.iter().map(|s| names[starts[factor] + s]).collect());
        at += slots.len();
    }
    assert!(used.iter().all(|&u| u));
    (out, negative)
}

#[test]
fn transports_replay_to_the_normal_order() {
    let mut random = Random(99);
    let mut canoniser = Canoniser::default();
    let mut zeros = 0;
    for name in ["0,0", "0,0,2", "0,1,1", "0,1,3", "0,0*", "0,0,0*", "4*"] {
        let case = case(name);
        for _ in 0..if FULL { 300 } else { 40 } {
            let input = random.contraction(&case);
            let transport = canoniser.transport(&input);
            assert_eq!(transport.canonical, canoniser.canonicalise(&input));
            let (tensors, negative) = replay(&input, &transport.pullback);
            // Names of the parts, compared as a pattern of equal names.
            let word: Vec<u8> = tensors.concat();
            let mut expected = Vec::new();
            for (i, part) in transport.canonical.monomial.parts().iter().enumerate() {
                expected.extend(part.word().iter().map(|&n| 32 * i as u8 + n));
            }
            let pairs = |w: &[u8]| -> Vec<usize> {
                w.iter()
                    .map(|n| w.iter().position(|m| m == n).unwrap())
                    .collect()
            };
            if expected.len() == word.len() {
                assert_eq!(pairs(&word), pairs(&expected), "{input}");
            }
            match transport.canonical.sign {
                Sign::Zero => {
                    zeros += 1;
                    let opposite = transport.opposite.unwrap();
                    let (other, sign) = replay(&input, &opposite);
                    assert_ne!(sign, negative);
                    assert_eq!(pairs(&other.concat()), pairs(&word), "{input}");
                }
                sign => {
                    assert_eq!(sign == Sign::Negative, negative);
                    assert!(transport.opposite.is_none());
                }
            }
        }
    }
    assert!(zeros > 20);
}

const PRIME: u128 = (1 << 61) - 1;

fn value(expression: &Expression, geometry: &Geometry) -> u128 {
    let zero = Rational::default();
    expression.terms().fold(0, |sum, (monomial, coefficient)| {
        let size = if *coefficient < zero {
            -coefficient
        } else {
            coefficient.clone()
        };
        let part = |n: &canonicalisation::linear::Integer| n.to_i64().unwrap() as u128;
        // The denominators in these tests are small.
        let mut inverse = 1;
        let (mut base, mut power) = (part(size.denominator()), PRIME - 2);
        while power > 0 {
            if power % 2 == 1 {
                inverse = inverse * base % PRIME;
            }
            base = base * base % PRIME;
            power /= 2;
        }
        let scalar = u128::from(geometry.evaluate_monomial(monomial).unwrap());
        let term = part(size.numerator()) * inverse % PRIME * scalar % PRIME;
        (sum + if *coefficient < zero {
            PRIME - term
        } else {
            term
        }) % PRIME
    })
}

fn relation(source: &Source, remainder: bool) -> Expression {
    (source.relation(remainder).terms().iter())
        .map(|(monomial, c)| (monomial.clone(), Rational::from(*c)))
        .collect()
}

/// Every relation must hold on a metric that was not used to derive it, and
/// the scalars that survive must be independent on such metrics.
#[test]
fn metrics_confirm_all_relations_and_the_basis() {
    let cases: &[&str] = if FULL {
        &["0,0,0", "4", "1,3", "0,0,2", "0,1,1", "0,2*", "0,1,3"]
    } else {
        &["0,0", "2", "1,1", "0,2"]
    };
    for name in cases {
        let options = options(Some(4));
        let reduction = Reduction::new(&[case(name)], options).unwrap();
        let hierarchy = reduction.hierarchy();
        let top = usize::from(*case(name).orders().last().unwrap());
        let metric = |seed| Geometry::random(4, top, seed).unwrap();
        let values = |geometry: &Geometry, columns: &mut dyn Iterator<Item = usize>| {
            columns
                .map(|c| geometry.evaluate_monomial(&hierarchy.columns()[c]).unwrap())
                .collect::<Vec<u64>>()
        };
        let all = values(&metric(1), &mut (0..hierarchy.columns().len()));
        for row in hierarchy.rows() {
            let sum = row.terms.iter().fold(0_i128, |sum, &(c, v)| {
                (sum + i128::from(v) * i128::from(all[c])) % PRIME as i128
            });
            assert_eq!(sum, 0, "{}", row.source);
        }
        // As many metrics as scalars give a matrix of full rank.
        let basis: Vec<usize> = reduction
            .quotient(Stage::Dimension)
            .unwrap()
            .basis()
            .collect();
        let mut matrix: Vec<Vec<u64>> = (0..basis.len())
            .map(|i| values(&metric(100 + i as u64), &mut basis.iter().copied()))
            .collect();
        assert_eq!(rank(&mut matrix), basis.len(), "{name}");
    }
}

/// The rank modulo the prime, by plain elimination.
fn rank(matrix: &mut [Vec<u64>]) -> usize {
    let mut rank = 0;
    for column in 0..matrix.first().map_or(0, Vec::len) {
        let Some(pivot) = (rank..matrix.len()).find(|&i| matrix[i][column] != 0) else {
            continue;
        };
        matrix.swap(rank, pivot);
        let (head, tail) = matrix.split_at_mut(rank + 1);
        let row = &head[rank];
        for other in tail {
            let (a, b) = (u128::from(row[column]), u128::from(other[column]));
            for (x, y) in other.iter_mut().zip(row) {
                *x = ((a * u128::from(*x) + (PRIME - b) * u128::from(*y)) % PRIME) as u64;
            }
        }
        rank += 1;
    }
    rank
}

#[test]
fn metrics_reject_changed_relations() {
    let metric = Geometry::random(4, 3, 5).unwrap();
    // The remainder consists of all terms with one more curvature.
    let source: Source = "commute 1 0 {0,2} 0123012434".parse().unwrap();
    let full = relation(&source, true);
    let graded = relation(&source, false);
    assert!(full.terms().len() > graded.terms().len());
    assert_eq!(value(&full, &metric), 0);
    assert_ne!(value(&graded, &metric), 0);
    let mut checked = 0;
    for text in [
        "cyclic 0 {0,0} 01230123",
        "bianchi 1 0 {1,1} 0123401234",
        "bianchi 1 1 {0,1,1} 01230124534566",
        "commute 1 0 {0,2} 0123012434",
        "commute 1 0 {1,3} 012340123545",
        "commute 1 1 {1,3} 012340123554",
        "dimension 4 {0,0,0} eeeeefffff00",
        "cyclic 0 {0,0}* 012301452345",
    ] {
        let source: Source = text.parse().unwrap();
        let good = relation(&source, true);
        assert_eq!(value(&good, &metric), 0, "{source}");
        for (monomial, coefficient) in good.terms() {
            // Reverse one sign, drop one term, or change one coefficient.
            for factor in [-2, -1, 1] {
                let mut bad = good.clone();
                bad.add(monomial.clone(), &(coefficient * &Rational::from(factor)));
                if metric.evaluate_monomial(monomial) != Some(0) {
                    assert_ne!(value(&bad, &metric), 0, "{source}: {monomial}");
                    checked += 1;
                }
            }
        }
    }
    assert!(checked > 30, "{checked}");
}

#[test]
fn sources_reproduce_their_rows() {
    let hierarchy = Hierarchy::new(&[case("0,2")], options(Some(3))).unwrap();
    for row in hierarchy.rows() {
        let text = row.source.to_string();
        let source: Source = text.parse().unwrap();
        assert_eq!(source, row.source);
        let terms: Vec<(usize, i64)> = (source.relation(true).terms().iter())
            .map(|(monomial, c)| (hierarchy.column(monomial).unwrap(), *c))
            .collect();
        assert_eq!(terms, row.terms, "{text}");
        let rebuilt = Source::new(source.identity(), source.case().clone(), &source.word());
        assert_eq!(rebuilt.unwrap(), source);
    }
    let kinds = |test: fn(Identity) -> bool| {
        hierarchy
            .rows()
            .iter()
            .filter(|r| test(r.source.identity()))
            .count()
    };
    assert!(kinds(|i| matches!(i, Identity::Cyclic { .. })) > 0);
    assert!(kinds(|i| matches!(i, Identity::Bianchi { .. })) > 0);
    assert!(kinds(|i| matches!(i, Identity::Commutator { .. })) > 0);
    assert!(kinds(|i| matches!(i, Identity::Dimension { dimension: 3 })) > 0);
    for bad in [
        "",
        "cyclic 0 {0,0}",
        "cyclic 2 {0,0} 01230123",
        "cyclic 0 {0,0} 0123012",
        "cyclic 0 {0,0} 01230122",
        "cyclic 0 {0,0} 10230123",
        "bianchi 0 0 {0,2} 0123012344",
        "bianchi 1 2 {0,2} 0123012344",
        "commute 1 1 {0,2} 0123012344",
        "dimension 4 {0,0,0} eeeefffff000",
        "dimension 18446744073709551615 {0,0} 01230123",
        "cyclic 18446744073709551615 {0,0} 01230123",
        "gauss 0 {0,0} 01230123",
    ] {
        assert!(bad.parse::<Source>().is_err(), "{bad}");
    }
}

/// Decides `left = right` in both ways, with evidence, and on a metric.
fn check_identity(left: &str, right: &str, stage: Stage, dimension: Option<usize>, holds: bool) {
    let (a, b) = (read(left), read(right));
    let cases = Reduction::cases_of([&a, &b]);
    let options = Options {
        products: dimension.is_some() || left.contains('S') || right.contains('S'),
        dimension,
        ..Options::default()
    };
    let reduction = Reduction::new(&cases, options).unwrap();
    let same = reduction.reduce(&a, stage).unwrap() == reduction.reduce(&b, stage).unwrap();
    assert_eq!(same, holds, "{left} = {right}");
    let difference = a.minus(&b);
    match reduction.compare(&a, &b, stage).unwrap() {
        Evidence::Equal(rows) => {
            assert!(holds);
            let mut sum = Expression::default();
            for (coefficient, source) in &rows {
                for (monomial, c) in relation(source, true).terms() {
                    sum.add(monomial.clone(), &(c * coefficient));
                }
            }
            assert_eq!(sum, difference, "{left} = {right}");
        }
        Evidence::Different(values) => {
            assert!(!holds, "{left} = {right}");
            let values: HashMap<_, _> = values.into_iter().collect();
            let apply = |e: &Expression| {
                e.terms()
                    .fold(Rational::default(), |mut sum, (monomial, c)| {
                        if let Some(v) = values.get(monomial) {
                            sum += &(c * v);
                        }
                        sum
                    })
            };
            assert!(apply(&difference).is_one());
            let last = stage as usize;
            for row in reduction.hierarchy().stages()[..last]
                .iter()
                .copied()
                .flatten()
            {
                assert!(
                    apply(&relation(&row.source, true)).is_zero(),
                    "{}",
                    row.source
                );
            }
        }
    }
    // Four dimensions are enough to refute a false identity below.
    let top = cases.iter().flat_map(|c| c.orders()).max().unwrap();
    let metric = Geometry::random(dimension.unwrap_or(4), usize::from(*top), 11).unwrap();
    if holds {
        assert_eq!(value(&difference, &metric), 0, "{left} = {right}");
    }
}

#[test]
fn familiar_identities_hold_and_near_misses_fail() {
    use Stage::{Bianchi, Commute, Cyclic, Slots};
    let _ = Slots;
    // Cyclic symmetry gives one half, not one.
    let square = "R(a,b,c,d) R(a,b,c,d)";
    let crossed = "R(a,b,c,d) R(a,c,b,d)";
    check_identity(crossed, &format!("1/2 {square}"), Cyclic, None, true);
    check_identity(crossed, square, Cyclic, None, false);
    check_identity(crossed, &format!("-1/2 {square}"), Commute, None, false);
    // The contracted differential identity.
    let slope = "Ric(a,b;b) S(;a)";
    check_identity(slope, "1/2 S(;a) S(;a)", Bianchi, None, true);
    check_identity(slope, "1/2 S(;a) S(;a)", Cyclic, None, false);
    check_identity(slope, "S(;a) S(;a)", Commute, None, false);
    // Two derivatives of a scalar commute, those of a tensor do not.
    check_identity(
        "Ric(a,b) S(;a,b)",
        "Ric(a,b) S(;b,a)",
        Slots.max(Cyclic),
        None,
        true,
    );
    let (near, far) = ("Ric(a,b) Ric(a,c;b,c)", "Ric(a,b) Ric(a,c;c,b)");
    let ricci = "Ric(a,b) Ric(b,c) Ric(c,a) - R(a,b,c,d) Ric(a,c) Ric(b,d)";
    check_identity(near, &format!("{far} + {ricci}"), Commute, None, true);
    check_identity(near, far, Commute, None, false);
    check_identity(
        near,
        &format!("{far} - {}", ricci.replace(" - ", " + ")),
        Commute,
        None,
        false,
    );
    check_identity(far, "1/2 Ric(a,b) S(;a,b)", Bianchi, None, true);
}

/// The cubic Euler density vanishes below six dimensions only.
#[test]
fn the_cubic_euler_density_depends_on_the_dimension() {
    let density = "S S S - 12 S Ric(a,b) Ric(a,b) + 3 S R(a,b,c,d) R(a,b,c,d) \
        + 16 Ric(a,b) Ric(b,c) Ric(c,a) + 24 Ric(a,b) Ric(c,d) R(a,c,b,d) \
        - 24 Ric(a,b) R(a,c,d,e) R(b,c,d,e) + 4 R(a,b,c,d) R(c,d,e,f) R(e,f,a,b) \
        - 8 R(a,c,b,d) R(c,e,d,f) R(e,a,f,b)";
    check_identity(density, "0", Stage::Dimension, Some(4), true);
    check_identity(density, "0", Stage::Dimension, Some(5), true);
    check_identity(density, "0", Stage::Dimension, Some(6), false);
    check_identity(density, "0", Stage::Commute, Some(4), false);
    for (old, new) in [("- 8 ", "+ 8 "), ("+ 16 ", "+ 15 "), ("- 12 ", "- 11 ")] {
        check_identity(
            &density.replace(old, new),
            "0",
            Stage::Dimension,
            Some(4),
            false,
        );
    }
    let metric = |d| Geometry::random(d, 0, 3).unwrap();
    assert_eq!(value(&read(density), &metric(5)), 0);
    assert_ne!(value(&read(density), &metric(6)), 0);
}

/// Equations (1) and (3) of the paper and its examples for steps 2 and 3.
#[test]
fn the_examples_of_the_paper_hold() {
    let input = read("R(a,b,c,d) R(e,c,f,g;e) R(b,d,h,g;h,f,a)");
    let output = read("R(a,b,c,d) R(a,e,f,g;e) R(b,c,f,h;h,g,d)");
    assert_eq!(input, read("0").minus(&output));
    let (word, _) = output.terms().next().unwrap();
    assert_eq!(
        word.parts()[0].word(),
        [0, 1, 2, 3, 0, 4, 5, 6, 4, 1, 2, 5, 7, 7, 6, 3]
    );
    let zero = [
        (
            "2 R(a,b,c,d) R(a,e,f,g;e) R(b,c,f,h;h,g,d) + R(a,b,c,d) R(a,e,f,g;e) R(c,d,f,h;h,g,b)",
            Stage::Cyclic,
        ),
        (
            "R(a,b,c,d) R(a,e,f,g;e) R(b,c,f,h;h,g,d) - R(a,b,c,d) R(a,e,f,g;e) R(b,f,c,h;h,g,d) \
             + R(a,b,c,d) R(a,e,f,g;e) R(b,h,c,f;h,g,d)",
            Stage::Cyclic,
        ),
        (
            "R(a,b,c,d) R(a,e,f,g;e) R(b,c,f,h;h,g,d) + R(a,b,c,d) R(a,e,f,g;f) R(b,c,g,h;h,e,d) \
             - R(a,b,c,d) R(a,e,f,g;f) R(b,c,e,h;h,g,d)",
            Stage::Cyclic,
        ),
        (
            "R(a,b,c,d) R(a,e,f,g;e) R(b,c,f,h;h,g,d) + R(a,b,c,d) R(a,e,e,f;g) R(b,c,f,h;h,g,d) \
             - R(a,b,c,d) R(a,e,e,f;g) R(b,c,g,h;h,f,d)",
            Stage::Bianchi,
        ),
    ];
    if !FULL {
        return;
    }
    let reduction = Reduction::new(&[case("0,1,3")], Options::default()).unwrap();
    for (text, stage) in zero {
        let sum = read(text);
        assert!(reduction.reduce(&sum, stage).unwrap().is_zero(), "{text}");
        assert!(!reduction.reduce(&sum, Stage::Slots).unwrap().is_zero());
        // Every single term is needed.
        for (monomial, coefficient) in sum.terms() {
            let mut bad = sum.clone();
            bad.add(monomial.clone(), &-coefficient);
            assert!(!reduction.reduce(&bad, stage).unwrap().is_zero(), "{text}");
        }
    }
}

#[test]
fn notation_is_read_and_written() {
    for (text, output) in [
        ("0", "0"),
        ("3/6", "1/2"),
        ("- S + S", "0"),
        ("R(x,y,x,z) R(y,w,z,w)", "R(a,b,a,c) R(b,d,c,d)"),
        ("2 R(a,b,b,a)", "-2 R(a,b,a,b)"),
        ("R(a,a,b,b)", "0"),
        ("E(a,b,c,d) R(a,b,c,d)", "R(a,b,c,d) E(a,b,c,d)"),
        ("E(a,a,b,b) S", "0"),
        ("S(;a) . S(;a) - 1", "-1 + R(a,b,a,b;c) R(d,e,d,e;c)"),
    ] {
        let read: Expression = text.parse().unwrap();
        let written = read.to_string();
        assert_eq!(written, output, "{text}");
        assert_eq!(written.parse::<Expression>().unwrap(), read, "{written}");
    }
    let long = "a,".repeat(40);
    for bad in [
        "",
        "R(a,b,c)",
        "R(a,b,c,d)",
        "R(a,b,a,a)",
        "R(a,b,a,b;c)",
        "1/0",
        "S(a)",
        "E(a,b,c,d) E(a,b,c,d)",
        "E(a,b,c,d;a)",
        "S S)",
        "S + ",
        "Q(a,b)",
        "R(a,b,a,b",
        &format!("R({long}a)"),
        &"S ".repeat(9),
    ] {
        assert!(bad.parse::<Expression>().is_err(), "{bad}");
    }
}

#[test]
fn extreme_requests_are_errors() {
    let huge = usize::MAX;
    assert_eq!(Case::new(&[]), Err(Error::NoCurvature));
    assert_eq!(Case::new(&[1]), Err(Error::OddSlots(5)));
    assert_eq!(Case::new(&[huge]), Err(Error::TooManySlots));
    assert_eq!(Case::new(&[huge, huge]), Err(Error::TooManySlots));
    assert_eq!(Case::new(&[0; 9]), Err(Error::TooManySlots));
    assert_eq!(Case::of_order(huge), Err(Error::TooManySlots));
    assert_eq!(case("28").closure(), Err(Error::TooManySlots));
    assert!(matches!("{0,1".parse::<Case>(), Err(Error::Syntax(_))));
    // The largest case has no overflow in its factorials.
    assert_eq!(scalars(&case("28"), Stage::Commute, None), 1);
    let new = |dimension, products| {
        let options = Options {
            products,
            dimension,
            ..Options::default()
        };
        Hierarchy::new(&[case("0,0")], options)
    };
    assert_eq!(new(Some(4), false).unwrap_err(), Error::ProductsRequired);
    assert!(new(Some(0), true).is_err());
    let free = new(Some(huge), true).unwrap();
    assert!(free.stages()[3].is_empty());
    assert_eq!(scalars(&case("0,0"), Stage::Commute, Some(huge)), 3);
    assert_eq!(scalars(&case("0,0"), Stage::Commute, Some(0)), 0);
    for (d, k) in [(0, 0), (huge, 0), (2, huge), (1, 32), (4, 9)] {
        assert_eq!(Geometry::random(d, k, 0).unwrap_err(), Error::Components);
    }
    assert!(
        Geometry::random(2, 1, 0)
            .unwrap()
            .evaluate(&Contraction::default())
            .is_some()
    );
    let metric = Geometry::random(2, 1, 0).unwrap();
    let (scalar, _) = read("S(;a,a)")
        .terms()
        .next()
        .map(|(m, c)| (m.clone(), c.clone()))
        .unwrap();
    assert_eq!(metric.evaluate_monomial(&scalar), None);
    // An intermediate tensor would have 11^6 components.
    let wide = Geometry::random(11, 0, 0).unwrap();
    let complete = [
        [0, 1, 2, 3],
        [0, 4, 5, 6],
        [1, 4, 7, 8],
        [2, 5, 7, 9],
        [3, 6, 8, 9],
    ];
    let complete = Contraction::new(complete.map(|f| f.to_vec()).to_vec(), None).unwrap();
    assert_eq!(wide.evaluate(&complete), None);
    assert!(metric.evaluate(&complete).is_some());
    let none = Hierarchy::new(&[], Options::default()).unwrap();
    assert!(none.columns().is_empty() && none.rows().is_empty());
    let empty = Canoniser::default().canonicalise(&Contraction::default());
    assert!(empty.monomial.parts().is_empty() && empty.sign == Sign::Positive);
    let reduction = Reduction::new(&[case("0,0")], Options::default()).unwrap();
    assert!(matches!(
        reduction.reduce(&read("S S"), Stage::Cyclic),
        Err(Error::Unknown(_))
    ));
    assert_eq!(
        reduction.basis(Stage::Dimension).unwrap_err(),
        Error::Stage(Stage::Dimension)
    );
}

/// Numbers of factors, positions and dimensions come from the caller.
#[test]
fn identities_that_do_not_apply_are_errors() {
    let huge = usize::MAX;
    let word = [0, 1, 0, 1, 2, 3, 2, 3, 4, 4];
    for factor in [0, 1, 2, 7, 8, 255, 256, huge - 1, huge] {
        let new = |identity| Source::new(identity, case("0,2"), &word);
        assert_eq!(new(Identity::Cyclic { factor }).is_ok(), factor < 2);
        for first_pair in [false, true] {
            let identity = Identity::Bianchi { factor, first_pair };
            assert_eq!(new(identity).is_ok(), factor == 1);
        }
        for position in [0, 1, 2, 255, 256, huge - 1, huge] {
            let identity = Identity::Commutator { factor, position };
            assert_eq!(new(identity).is_ok(), factor == 1 && position == 0);
        }
        // This word has no marks.
        assert!(new(Identity::Dimension { dimension: factor }).is_err());
    }
    // Five and five marks belong to dimension four only.
    let marked = [14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 0, 0];
    for dimension in [0, 1, 3, 4, 5, 15, 16, 31, 32, 255, huge - 1, huge] {
        let identity = Identity::Dimension { dimension };
        let source = Source::new(identity, case("0,0,0"), &marked);
        assert_eq!(source.is_ok(), dimension == 4, "{dimension}");
    }
    // A commutator adds two slots, so it needs a case below the limit.
    let long: Vec<u8> = (0..16).flat_map(|n| [n, n]).collect();
    let identity = Identity::Commutator {
        factor: 0,
        position: 0,
    };
    assert!(Source::new(identity, case("28"), &long).is_err());
    assert!(Source::new(Identity::Cyclic { factor: 0 }, case("28"), &long).is_ok());
    assert!(Source::new(Identity::Cyclic { factor: 0 }, case("0"), &[0, 0, 200, 200]).is_err());
    // A dimension beyond half the slots gives no identity, even when all are tried.
    for dimension in [4, 5, 31, 32, 255, huge - 1, huge] {
        for exhaustive in [false, true] {
            let options = Options {
                exhaustive,
                ..options(Some(dimension))
            };
            let hierarchy = Hierarchy::new(&[case("0,0")], options).unwrap();
            assert!(hierarchy.stages()[3].is_empty(), "{dimension}");
        }
    }
}

fn run(arguments: &[&str]) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_canon-invar"))
        .args(arguments)
        .output()
        .unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (
        output.status.success(),
        text(output.stdout),
        text(output.stderr),
    )
}

#[test]
fn the_program_counts_reduces_and_compares() {
    let good = |arguments: &[&str]| {
        let (success, output, error) = run(arguments);
        assert!(success && error.is_empty(), "{arguments:?}: {error}");
        output
    };
    let numbers = |line: &str| -> Vec<u64> {
        line.split_whitespace()
            .skip(1)
            .filter_map(|n| n.parse().ok())
            .collect()
    };
    let table = good(&["table", "10", "--dimension", "4"]);
    assert_eq!(table.lines().count(), 13);
    let main = table
        .lines()
        .find(|line| line.starts_with("{0,1,3} "))
        .unwrap();
    assert_eq!(numbers(main), [3237, 3099, 1387, 442, 53, 5, 47]);
    assert_eq!(good(&["count", "{0,1,3}"]).lines().count(), 2);
    let solved = good(&["solve", "0,2", "--dimension", "4"]);
    let main = solved
        .lines()
        .find(|line| line.starts_with("{0,2} "))
        .unwrap();
    assert_eq!(numbers(main), [12, 9, 5, 3, 3]);
    assert_eq!(good(&["basis", "0,0", "--products"]).lines().count(), 3);
    assert_eq!(
        good(&["basis", "0,0", "--stage", "slots"]).lines().count(),
        3
    );
    assert_eq!(good(&["reduce", "Ric(a,b;a,b)"]), "1/2 R(a,b,a,b;c,c)\n");
    assert_eq!(good(&["reduce", "0"]), "0\n");
    let (left, right) = ("Ric(a,b) S(;a,b)", "Ric(a,b) S(;b,a)");
    assert!(good(&["compare", left, right]).starts_with("equal"));
    assert!(good(&["compare", left, "0"]).starts_with("different"));
    // Exact commutators know the terms that graded ones leave out.
    let (left, right) = ("Ric(a,b) Ric(a,c;b,c)", "Ric(a,b) Ric(a,c;c,b)");
    assert!(good(&["compare", left, right, "--graded"]).starts_with("equal"));
    assert!(good(&["compare", left, right]).starts_with("different"));
    for bad in [
        &[][..],
        &["table"],
        &["table", "18446744073709551616"],
        &["table", "18446744073709551615"],
        &["count"],
        &["solve", "1"],
        &["solve", "28"],
        &["solve", "0,0", "--dimension"],
        &["solve", "0,0", "--dimension", "0"],
        &["solve", "0,0", "--dimension", "-1"],
        &["solve", "0,0", "--exhaustive"],
        &["solve", "0,0", "--fast"],
        &["basis", "0,0", "--stage", "dimension"],
        &["basis", "0,0", "--stage", "last"],
        &["reduce", "R(a,b)"],
        &["compare", "S"],
    ] {
        let (success, output, error) = run(bad);
        assert!(!success && output.is_empty(), "{bad:?}");
        assert!(error.starts_with("canon-invar: "), "{bad:?}: {error}");
    }
}

#[test]
fn exported_files_agree_with_the_library() {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR")).join("invar-export");
    let path = directory.to_str().unwrap();
    let (success, _, error) = run(&["export", "1,1", path, "--dimension", "4"]);
    assert!(success, "{error}");
    let file = |name| std::fs::read_to_string(directory.join(name)).unwrap();
    let reduction = Reduction::new(&[case("1,1")], options(Some(4))).unwrap();
    let hierarchy = reduction.hierarchy();
    let columns: Vec<Expression> = file("columns").lines().map(read).collect();
    assert_eq!(columns.len(), hierarchy.columns().len());
    for (expression, column) in columns.iter().zip(hierarchy.columns()) {
        assert_eq!(
            expression.terms().next().unwrap(),
            (column, &Rational::from(1))
        );
    }
    let sources: Vec<Source> = file("sources")
        .lines()
        .map(|s| s.parse().unwrap())
        .collect();
    assert!(
        sources
            .iter()
            .eq(hierarchy.rows().iter().map(|row| &row.source))
    );
    let system = read_system(file("system").as_bytes()).unwrap();
    assert_eq!(system, *reduction.system());
    let proof = read_certificate(file("proof").as_bytes()).unwrap();
    assert_eq!(verify(&system, &proof).unwrap().len(), 4);
    // The proof does not fit a system with another coefficient.
    let mut changed = read_system(file("system").replacen("-1", "-2", 1).as_bytes()).unwrap();
    assert_ne!(changed, system);
    assert!(verify(&changed, &proof).is_err());
    changed = system;
    assert!(verify(&changed, &proof).is_ok());
}
