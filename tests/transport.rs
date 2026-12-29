use canonicalisation::coset::canonicalise;
use canonicalisation::transport::TransportError;
use canonicalisation::{Generator, Sign};

fn element(p: [usize; 3], q: [usize; 3], negative: bool) -> Generator {
    Generator {
        positions: p.to_vec(),
        labels: q.to_vec(),
        negative,
    }
}

// Directly compose the two tables, independently of the point embedding.
fn then(a: &Generator, b: &Generator) -> Generator {
    Generator {
        positions: b.positions.iter().map(|&i| a.positions[i]).collect(),
        labels: a.labels.iter().map(|&i| b.labels[i]).collect(),
        negative: a.negative ^ b.negative,
    }
}

fn apply(a: &Generator, x: &[usize]) -> Vec<usize> {
    a.positions.iter().map(|&i| a.labels[x[i]]).collect()
}

const ID: [usize; 3] = [0, 1, 2];
const ROT: [usize; 3] = [1, 2, 0];
const SWAP: [usize; 3] = [1, 0, 2];

fn closure(generators: &[Generator]) -> Vec<Generator> {
    let mut group = vec![element(ID, ID, false)];
    let mut cursor = 0;
    while cursor < group.len() {
        for s in generators {
            let g = then(&group[cursor], s);
            if !group.contains(&g) {
                group.push(g);
            }
        }
        cursor += 1;
    }
    group
}

#[test]
fn compare_every_signed_map_with_literal_transporter_sets() {
    let swap = element(SWAP, ID, true);
    let relabel = element(ID, ROT, false);
    let diagonal = element(ROT, ROT, false);
    let odd = element(ID, ID, true);
    let ambient = closure(&[
        swap.clone(),
        relabel.clone(),
        diagonal.clone(),
        element(ID, SWAP, false),
        odd.clone(),
    ]);
    assert_eq!(ambient.len(), 72);
    let words: Vec<_> = (0..27).map(|i| [i / 9, i / 3 % 3, i % 3]).collect();
    for generators in [
        vec![],
        vec![swap.clone(), diagonal.clone()],
        vec![diagonal.clone(), odd],
        vec![swap, relabel],
        vec![diagonal, element(ID, SWAP, true), element(SWAP, ID, false)],
    ] {
        let group = closure(&generators);
        // Present exactly the same group in a different order with a redundant move.
        let mut other = generators.clone();
        other.reverse();
        other.push(group.last().unwrap().clone());
        let build = |gs: &[Generator]| {
            words
                .iter()
                .map(|w| canonicalise(w, 3, gs, 200).unwrap())
                .collect::<Vec<_>>()
        };
        let xs = build(&generators);
        let ys = build(&other);
        for (x, a) in words.iter().zip(&xs) {
            for (y, b) in words.iter().zip(&ys) {
                let expected: Vec<_> = group.iter().filter(|g| apply(g, x) == y).collect();
                let Some(arrows) = a.transporters_to(b).unwrap() else {
                    assert!(expected.is_empty());
                    continue;
                };
                assert!(expected.contains(&arrows.witness()));
                assert_eq!(arrows.order_decimal(), expected.len().to_string());
                assert_eq!(
                    arrows.target_stabiliser().order_decimal(),
                    arrows.order_decimal()
                );
                let signs = match (
                    expected.iter().any(|g| g.negative),
                    expected.iter().any(|g| !g.negative),
                ) {
                    (true, true) => Sign::Zero,
                    (true, false) => Sign::Negative,
                    (false, true) => Sign::Positive,
                    _ => unreachable!(),
                };
                assert_eq!(arrows.sign(), signs);
                assert_eq!(arrows.odd_stabiliser().is_some(), signs == Sign::Zero);
                if let Some(h) = arrows.odd_stabiliser() {
                    let second = then(h, arrows.witness());
                    assert!(expected.contains(&&second));
                    assert_ne!(second.negative, arrows.witness().negative);
                }
                for g in &ambient {
                    assert_eq!(arrows.contains(g).unwrap(), expected.contains(&g));
                }
            }
        }
    }
}

#[test]
fn witnesses_compose_even_with_nontrivial_stabilisers() {
    let gs = [
        element(ROT, ROT, false),
        element(ID, SWAP, true),
        element(ID, ID, true),
    ];
    let xs = [[0, 1, 0], [1, 0, 1], [1, 1, 2]].map(|x| canonicalise(&x, 3, &gs, 100).unwrap());
    let [a, b, c] = &xs;
    let ab = a.transporters_to(b).unwrap().unwrap();
    let bc = b.transporters_to(c).unwrap().unwrap();
    let ac = a.transporters_to(c).unwrap().unwrap();
    assert_eq!(then(ab.witness(), bc.witness()), *ac.witness());
    let aa = a.transporters_to(a).unwrap().unwrap();
    assert_eq!(aa.order_decimal(), "2");
    assert_eq!(aa.witness(), &element(ID, ID, false));
}

#[test]
fn reject_incompatible_actions_and_invalid_tables() {
    let odd = element(ID, ID, true);
    let x = canonicalise(&[0, 0, 0], 3, &[], 1).unwrap();
    let y = canonicalise(&[0, 0, 0], 3, std::slice::from_ref(&odd), 10).unwrap();
    let z = canonicalise(&[0, 0], 4, &[], 1).unwrap();
    assert!(matches!(
        x.transporters_to(&y),
        Err(TransportError::DifferentGroups)
    ));
    assert!(matches!(
        y.transporters_to(&x),
        Err(TransportError::DifferentGroups)
    ));
    assert!(matches!(
        x.transporters_to(&z),
        Err(TransportError::DifferentDomains)
    ));
    let arrows = x.transporters_to(&x).unwrap().unwrap();
    assert!(!arrows.contains(&odd).unwrap());
    for bad in [element([0, 0, 1], ID, false), element(ID, [3, 0, 1], false)] {
        assert!(matches!(
            arrows.contains(&bad),
            Err(TransportError::InvalidCandidate(_))
        ));
    }
    let empty = canonicalise(&[], 0, &[], 1).unwrap();
    assert_eq!(
        empty
            .transporters_to(&empty)
            .unwrap()
            .unwrap()
            .order_decimal(),
        "1"
    );
}
