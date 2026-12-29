//! Composition has to reproduce the unmarked orbit, the entire stabiliser,
//! and every orbit of cuts, even for signed relabellings.
use std::collections::{BTreeMap, BTreeSet};

use canonicalisation::wick::{Contractions, assemble};
use canonicalisation::network::{
    Exchange, NetworkError, Port, SlotGenerator, Wire,
    boundary::BoundarySign,
    glue::glue,
    open::{Boundary, OpenError, OpenKind, OpenNetwork, PortType},
};
use canonicalisation::{Sign, quartic};

const BUDGET: usize = 100_000;

fn symmetric(arity: usize, negative: bool) -> OpenKind {
    OpenKind {
        name: "v".to_string(),
        slots: vec![PortType::self_dual("V"); arity],
        exchange: Exchange::Exchangeable { negative: false },
        slot_generators: (1..arity)
            .map(|i| {
                let mut pushforward: Vec<_> = (0..arity).collect();
                pushforward.swap(i - 1, i);
                SlotGenerator {
                    pushforward,
                    negative,
                }
            })
            .collect(),
    }
}

fn history(assembly: &Contractions) {
    for (number, stage) in assembly.stages().iter().enumerate() {
        let classes = stage.classes();
        let words = || classes.iter().map(|e| e.piece().network().word());
        assert!(words().is_sorted());
        assert_eq!(words().collect::<BTreeSet<_>>().len(), classes.len());
        let Some(split) = stage.split() else {
            assert!(classes.iter().all(|e| e.cuts().is_empty()));
            continue;
        };
        assert!(split.left < number && split.right < number);
        let l = assembly.stages()[split.left].classes();
        let r = assembly.stages()[split.right].classes();
        for entry in classes {
            let mut marks = 0;
            let mut labelled = 0;
            for cut in entry.cuts() {
                let left = &l[cut.left];
                let right = &r[cut.right];
                let mark = glue(left.piece(), right.piece(), &cut.pairs, BUDGET).unwrap();
                assert_eq!(mark.piece().symmetry().order(), cut.stabiliser);
                assert_eq!(mark.orbit_len(), &cut.matchings);
                let unmarked = mark.piece().network().apply(&cut.transport).unwrap();
                assert_eq!(unmarked.word(), entry.piece().network().word());
                for g in mark.piece().symmetry().generators() {
                    let image = cut
                        .transport
                        .inverse()
                        .then(&g)
                        .unwrap()
                        .then(&cut.transport)
                        .unwrap();
                    assert!(entry.piece().symmetry().contains(&image));
                }
                assert_eq!(
                    entry.piece().symmetry().order(),
                    &cut.stabiliser * &cut.placements
                );
                marks += cut.placements.to_u128().unwrap();
                labelled += cut.labelled.to_u128().unwrap();
            }
            assert_eq!(stage.placements().to_u128(), Some(marks));
            assert_eq!(entry.labelled().to_u128(), Some(labelled));
        }
    }
}

// Exhaust subsets using the flag action supplied by the independent graph
// engine. Two different cut records must never visit the same marking.
fn cut_orbit(start: usize, generators: &[Vec<usize>], visited: &mut BTreeSet<usize>) -> usize {
    let count = visited.len();
    assert!(visited.insert(start));
    let mut work = vec![start];
    while let Some(set) = work.pop() {
        for p in generators {
            let image = p
                .chunks_exact(4)
                .enumerate()
                .fold(0, |v, (i, flags)| v | (((set >> i) & 1) << (flags[0] / 4)));
            if visited.insert(image) {
                work.push(image);
            }
        }
    }
    visited.len() - count
}

#[test]
fn build_quartic_atlas_from_cuts() {
    for n in 0..=4 {
        let assembly = assemble(&[symmetric(4, false)], &vec!["v"; n], 0, BUDGET).unwrap();
        let root = assembly.root();
        let mut diagrams = BTreeSet::new();
        let mut total = 0;
        quartic::visit(n, |g| {
            total += g.orbit_size();
            assert!(diagrams.insert(g.key()));
        })
        .unwrap();
        assert_eq!(root.labelled().to_u128(), Some(total));
        for entry in root.classes() {
            let mates = entry.piece().network().word();
            let (g, transport) = quartic::canonicalise(mates).unwrap();
            assert!(diagrams.remove(&g.key()));
            assert_eq!(
                entry.piece().symmetry().order().to_u128(),
                Some(g.flag_order())
            );
            assert_eq!(entry.labelled().to_u128(), Some(g.orbit_size()));
            assert!(!entry.vanishes());
            let mut marked = BTreeSet::new();
            for cut in entry.cuts() {
                let mask = cut
                    .transport
                    .occurrences()
                    .images()
                    .iter()
                    .take(n / 2)
                    .fold(0usize, |set, &v| set | (1 << (transport[4 * v] / 4)));
                let size = cut_orbit(mask, &g.flag_generators(), &mut marked);
                assert_eq!(cut.placements.to_u128(), Some(size as u128));
            }
            if n > 1 {
                let all = (0..1usize << n)
                    .filter(|m| m.count_ones() as usize == n / 2)
                    .collect::<BTreeSet<_>>();
                assert_eq!(marked, all);
            }
        }
        assert!(diagrams.is_empty());
        history(&assembly);
    }
}

#[test]
fn preserve_parity_before_and_after_the_cut() {
    let mut alternating = symmetric(2, true);
    let output = assemble(&[alternating.clone()], &["v", "v"], 0, BUDGET).unwrap();
    let leaf = &output.stages()[0];
    assert!(
        leaf.classes().iter().any(|e| !e.vanishes()
            && matches!(e.piece().symmetry().sign(), BoundarySign::Alternating(_)))
    );
    assert_eq!(
        output
            .root()
            .classes()
            .iter()
            .filter(|e| e.vanishes())
            .count(),
        1
    );
    history(&output);
    // Odd exchange of equal factors destroys the remaining trace.
    alternating.exchange = Exchange::Exchangeable { negative: true };
    let output = assemble(&[alternating], &["v", "v"], 0, BUDGET).unwrap();
    assert!(output.root().classes().iter().all(|e| e.vanishes()));
    history(&output);
}

#[test]
fn invisible_flips_and_nullary_factors() {
    let mut odd = symmetric(0, false);
    odd.slot_generators = vec![SlotGenerator {
        pushforward: vec![],
        negative: true,
    }];
    let output = assemble(&[odd], &["v"; 6], 0, BUDGET).unwrap();
    let entry = &output.root().classes()[0];
    assert!(entry.vanishes());
    assert_eq!(entry.piece().symmetry().order().to_u128(), Some(2 * 720));
    assert_eq!(entry.labelled().to_u128(), Some(1));
    assert_eq!(entry.cuts()[0].placements.to_u128(), Some(20));
    assert_eq!(entry.cuts()[0].stabiliser.to_u128(), Some(2 * 6 * 6));
    history(&output);
}

// Compare every unlabelled output with direct pairing of named slots and
// an exhaustive word BFS. This oracle has no cuts and uses no coset search.
fn direct(kinds: &[OpenKind], names: &[&str]) {
    type Slot = (PortType, Port);
    fn pair(
        mut available: Vec<Slot>,
        links: &mut Vec<Wire>,
        free: &mut Vec<Slot>,
        visit: &mut impl FnMut(&[Wire], &[Slot]),
    ) {
        let Some((ty, p)) = available.pop() else {
            visit(links, free);
            return;
        };
        for j in 0..available.len() {
            if available[j].0 == ty.dual() {
                let mut rest = available.clone();
                let (_, q) = rest.swap_remove(j);
                links.push(Wire::Internal(p, q));
                pair(rest, links, free, visit);
                links.pop();
            }
        }
        free.push((ty, p));
        pair(available, links, free, visit);
        free.pop();
    }
    let mut slots = Vec::new();
    for (i, &name) in names.iter().enumerate() {
        let kind = kinds.iter().find(|k| k.name == name).unwrap();
        for (j, ty) in kind.slots.iter().enumerate() {
            slots.push((ty.clone(), Port::new(i, j)));
        }
    }
    let n = slots.len();
    let mut expected = BTreeMap::new();
    pair(slots, &mut vec![], &mut vec![], &mut |links, free| {
        let mut wires = links.to_vec();
        let mut sorted = free.to_vec();
        sorted.sort_by(|x, y| x.0.cmp(&y.0));
        for (label, (_, port)) in sorted.into_iter().enumerate() {
            wires.push(Wire::External { port, label });
        }
        let network = OpenNetwork::new(kinds.to_vec(), names, free.len(), &wires).unwrap();
        let unpinned = network
            .compile(Boundary::Free)
            .canonicalise(BUDGET)
            .unwrap();
        let pinned = network
            .compile(Boundary::Pinned)
            .canonicalise(BUDGET)
            .unwrap();
        let key = (free.len(), unpinned.word().to_vec());
        let odd = unpinned.sign() == Sign::Zero;
        let zero = pinned.sign() == Sign::Zero;
        let row = expected.entry(key).or_insert((0u128, odd, zero));
        assert_eq!((row.1, row.2), (odd, zero));
        row.0 += 1;
    });
    for legs in 0..=n + 1 {
        let a = assemble(kinds, names, legs, BUDGET).unwrap();
        history(&a);
        for c in a.root().classes() {
            let input = c.piece().network();
            let key = (legs, input.compile(Boundary::Free).word);
            let odd = !matches!(c.piece().symmetry().sign(), BoundarySign::Trivial);
            assert_eq!(
                expected.remove(&key),
                Some((c.labelled().to_u128().unwrap(), odd, c.vanishes()))
            );
        }
    }
    assert!(expected.is_empty());
}

#[test]
fn typed_oracle_including_directed_and_signed_wires() {
    // Interleaving distinct and exchangeable factors exercises the change
    // of numbering when a gluing combines two layouts.
    let mut a = symmetric(2, true);
    a.slots.fill(PortType::lower("V"));
    let b = OpenKind {
        name: "b".into(),
        slots: vec![PortType::upper("V"), PortType::self_dual("W")],
        exchange: Exchange::Distinct,
        slot_generators: vec![],
    };
    direct(&[a, b], &["v", "b", "b", "v"]);
    let mut c = symmetric(2, false);
    c.slots = vec![PortType::upper("V"), PortType::lower("V")];
    c.slot_generators.clear();
    c.exchange = Exchange::Exchangeable { negative: true };
    direct(&[c], &["v"; 3]);
    // Cyclic local symmetry, with no arbitrary permutations of the slots.
    let cyclic = OpenKind {
        slot_generators: vec![SlotGenerator {
            pushforward: vec![1, 2, 3, 0],
            negative: true,
        }],
        ..symmetric(4, false)
    };
    direct(&[cyclic], &["v"; 2]);
}

#[test]
fn validation_and_search_limits() {
    let bad = OpenKind {
        slots: vec![PortType::lower("V"), PortType::upper("V")],
        ..symmetric(2, false)
    };
    assert!(matches!(
        assemble(&[bad], &[], 0, BUDGET),
        Err(OpenError::SlotTypeMismatch { .. })
    ));
    assert!(matches!(
        assemble(&[], &["a"], 1, BUDGET),
        Err(OpenError::Network(NetworkError::UnknownKind {
            factor: 0,
            ..
        }))
    ));
    assert!(matches!(
        assemble(&[symmetric(2, false)], &["v"; 2], 0, 0),
        Err(OpenError::Search(_))
    ));
    assert!(
        assemble(&[], &[], usize::MAX, BUDGET)
            .unwrap()
            .root()
            .classes()
            .is_empty()
    );
}
