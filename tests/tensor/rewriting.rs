//! The four rules applied to written products until nothing new appears.
//!
//! This uses neither the normal order nor the compiled action. The canonical
//! form has to be the least written product with the factors in normal order.

use std::collections::BTreeMap;

use canonicalisation::Sign;
use canonicalisation::order::Order;
use canonicalisation::tensor::{Declarations, Monomial, Space};

use crate::random::{Limits, Random, problem, rewritings};

type Written = Vec<(usize, Vec<usize>)>;

fn written(monomial: &Monomial) -> Written {
    monomial
        .factors
        .iter()
        .map(|factor| (factor.kind, factor.labels.clone()))
        .collect()
}

/// All products reachable by the rules, with the signs that reach them.
fn closure(
    declarations: &Declarations,
    monomial: &Monomial,
    limit: usize,
) -> Option<BTreeMap<Written, [bool; 2]>> {
    let mut signs = BTreeMap::from([(written(monomial), [true, false])]);
    let mut open = vec![(monomial.clone(), false)];
    while let Some((current, negative)) = open.pop() {
        for (next, odd) in rewritings(declarations, &current) {
            let seen = signs.entry(written(&next)).or_default();
            let odd = negative ^ odd;
            if !std::mem::replace(&mut seen[usize::from(odd)], true) {
                open.push((next, odd));
            }
        }
        if signs.len() > limit {
            return None;
        }
    }
    Some(signs)
}

/// Whether ordered factors come first and the others are sorted by kind.
fn is_normal(declarations: &Declarations, product: &Written) -> bool {
    let key = |kind: usize| (!declarations.kinds[kind].ordered).then_some(kind);
    product
        .windows(2)
        .all(|pair| key(pair[0].0) <= key(pair[1].0))
}

/// Compares with the full closure. Returns the sign unless it is too large.
pub fn check(declarations: &Declarations, monomial: &Monomial, limit: usize) -> Option<Sign> {
    let signs = closure(declarations, monomial, limit)?;
    let labels = |product: &Written| -> Vec<usize> {
        product
            .iter()
            .flat_map(|(_, labels)| labels.clone())
            .collect()
    };
    let normal: Vec<_> = signs
        .iter()
        .filter(|(product, _)| is_normal(declarations, product))
        .collect();
    let (least, &[positive, negative]) = normal
        .iter()
        .copied()
        .min_by_key(|(product, _)| labels(product))
        .expect("some order of the factors is normal");
    let sign = match (positive, negative) {
        (true, true) => Sign::Zero,
        (true, false) => Sign::Positive,
        _ => Sign::Negative,
    };

    let space = Space::new(declarations.clone()).unwrap();
    let result = space.canonicalise(monomial, 1_000_000).unwrap();
    let context = format!("{declarations:?}\n{monomial:?}");
    assert_eq!(&written(result.monomial()), least, "{context}");
    assert_eq!(result.sign(), sign, "{context}");
    // Each move of the group gives a product in normal order, and equally
    // many moves give each of them.
    let mut order: Order = result.stabiliser_order();
    order *= normal.len();
    assert_eq!(result.group_order(), order, "{context}");

    let certified = space.certify(monomial, 1_000_000).unwrap();
    assert_eq!(certified.monomial(), result.monomial(), "{context}");
    assert_eq!(certified.sign(), sign, "{context}");
    let certificate = certified.certificate();
    assert_eq!(certificate.group_order(), result.group_order(), "{context}");
    assert_eq!(
        certificate.stabiliser_order(),
        result.stabiliser_order(),
        "{context}"
    );
    Some(sign)
}

fn sweep(seed: u64, cases: usize, limits: &Limits) {
    let mut random = Random(seed);
    let mut count = [0; 3];
    for _ in 0..cases {
        let (declarations, monomial) = problem(&mut random, limits);
        if let Some(sign) = check(&declarations, &monomial, 4_000) {
            count[sign as usize] += 1;
        }
    }
    // The sample is useful only if it covers all outcomes.
    assert!(count.iter().all(|&found| found > cases / 50), "{count:?}");
}

#[test]
fn small_mixed_products() {
    sweep(
        0x7e_0001,
        1_500,
        &Limits {
            types: 2,
            kinds: 3,
            factors: 4,
            rank: 2,
            width: 6,
        },
    );
}

#[test]
fn products_of_one_tensor() {
    sweep(
        0x7e_0002,
        1_000,
        &Limits {
            types: 1,
            kinds: 1,
            factors: 5,
            rank: 3,
            width: 8,
        },
    );
}

#[test]
fn products_with_larger_ranks() {
    sweep(
        0x7e_0003,
        600,
        &Limits {
            types: 1,
            kinds: 2,
            factors: 3,
            rank: 5,
            width: 8,
        },
    );
}

#[test]
fn products_of_scalars_and_vectors() {
    sweep(
        0x7e_0004,
        1_000,
        &Limits {
            types: 2,
            kinds: 3,
            factors: 6,
            rank: 1,
            width: 6,
        },
    );
}
