use canonicalisation::Sign;
use canonicalisation::tensor::{Document, Factor, parse_document};
use canonicalisation::vector::Contraction;
use std::collections::BTreeSet;

fn contraction(metric: char, grade: char, word: &[usize]) -> Document {
    let labels = word.iter().map(|j| format!("0 {j} ")).collect::<String>();
    parse_document(&format!(
        "tensor-v1 types 1 {metric} {} kinds 1 commuting {grade} 1 0 0 names 0 factors {} {labels}",
        word.len() / 2,
        word.len()
    ))
    .unwrap()
}

fn odd(p: &[usize]) -> bool {
    let mut bit = false;
    for (i, &x) in p.iter().enumerate() {
        for &y in &p[..i] {
            bit ^= y > x;
        }
    }
    bit
}

type Element = (Vec<usize>, Vec<usize>, bool);

fn closure(x: &Contraction) -> BTreeSet<Element> {
    let id: Element = (x.image().collect(), x.image().collect(), false);
    let mut set = BTreeSet::from([id.clone()]);
    let mut todo = vec![id];
    while let Some((p, q, b)) = todo.pop() {
        for g in x.stabiliser_generators() {
            let (mut f, mut h) = (p.clone(), q.clone());
            for i in 0..g.count {
                f.swap(g.occurrences[i].0, g.occurrences[i].1);
                h.swap(g.labels[i].0, g.labels[i].1);
            }
            let next = (f, h, b ^ g.negative);
            if set.insert(next.clone()) {
                todo.push(next);
            }
        }
    }
    set
}

#[test]
fn every_three_pair_lift_and_full_stabiliser() {
    let w = [3, 0, 2, 5, 4, 1];
    let v = [5, 4, 3, 2, 1, 0];
    for metric in ['+', '-', '0'] {
        for grade in ['+', '-'] {
            let x = Contraction::from_document(&contraction(metric, grade, &w)).unwrap();
            let y = Contraction::from_document(&contraction(metric, grade, &v)).unwrap();
            assert_eq!(x.transporter(), w);
            assert_eq!(x.transporter_negative(), grade == '-' && odd(&w));
            assert_eq!(x.group_order().occurrences, 6);
            assert_eq!(x.stabiliser_order().pairs, 3);
            let mut lifts = BTreeSet::new();
            for a in 0..3 {
                for b in 0..3 {
                    if a == b {
                        continue;
                    }
                    let pairs = [a, b, 3 - a - b];
                    for mask in 0..8 {
                        let flips = [mask & 1 != 0, mask & 2 != 0, mask & 4 != 0];
                        if metric == '0' && mask != 0 {
                            assert!(x.transport_to(&y, &pairs, &flips).is_none());
                            continue;
                        }
                        let t = x.transport_to(&y, &pairs, &flips).unwrap();
                        let u = x.transport_to(&x, &pairs, &flips).unwrap();
                        for i in 0..6 {
                            assert_eq!(v[t.occurrences[i]], t.labels[w[i]]);
                            assert_eq!(w[u.occurrences[i]], u.labels[w[i]]);
                            assert_eq!(
                                t.labels[i],
                                2 * pairs[i / 2] + ((i % 2) ^ usize::from(flips[i / 2]))
                            );
                        }
                        for g in [&t, &u] {
                            assert_eq!(
                                g.negative,
                                (grade == '-' && odd(&g.occurrences))
                                    ^ (metric == '-' && odd(&g.labels))
                            );
                        }
                        assert!(lifts.insert((u.occurrences, u.labels, u.negative)));
                    }
                }
            }
            assert_eq!(lifts.len(), if metric == '0' { 6 } else { 48 });
            assert_eq!(lifts, closure(&x));
            assert_eq!(x.sign() == Sign::Zero, lifts.iter().any(|g| g.2));
            assert!(x.transport_to(&y, &[0, 0, 1], &[false; 3]).is_none());
            assert!(x.transport_to(&y, &[0, 1, 3], &[false; 3]).is_none());
            assert!(x.transport_to(&y, &[0, 1, 2], &[false; 2]).is_none());
        }
    }
}

#[test]
fn typed_api_guards_and_empty_case() {
    let empty = Contraction::from_document(&contraction('-', '+', &[])).unwrap();
    assert_eq!(empty.sign(), Sign::Positive);
    assert_eq!(empty.stabiliser_generators().count(), 0);
    let mut doc = contraction('-', '+', &[0, 1]);
    let x = Contraction::from_document(&doc).unwrap();
    assert!(x.transport_to(&empty, &[0], &[false]).is_none());
    doc.monomial.factors[0] = Factor {
        kind: 1,
        labels: vec![0],
    };
    assert!(Contraction::from_document(&doc).is_err());
    doc.monomial.factors[0] = Factor {
        kind: 0,
        labels: vec![],
    };
    assert!(Contraction::from_document(&doc).is_err());
    doc.monomial.pairs[0] = usize::MAX;
    assert!(Contraction::from_document(&doc).is_err());
}
