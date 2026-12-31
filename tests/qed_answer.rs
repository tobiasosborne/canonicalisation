//! An independent flag encoding and exhaustive small vertex actions for
//! directed, optionally marked QED. No numerical graph order is shared.

use canonicalisation::Sign;
use canonicalisation::answer::{
    Convention, OrderEvidence, QedAnswer, QedCanon, QedMarkError, SparseAnswer, Subject, Support,
    check_qed, check_qed_mark,
};
use canonicalisation::qed::{CertificateError, Cycles, Edge, Filter, Graph, Process, canonicalise};
use canonicalisation::sparse::{self, Flag};
use std::collections::BTreeSet;

fn graph(incoming: &[usize], next: &[usize], photon: &[usize]) -> Graph {
    Graph {
        incoming: incoming.to_vec(),
        next: next.to_vec(),
        photon: photon.to_vec(),
    }
}

fn fermion(from: usize, to: usize) -> Edge {
    Edge::Fermion { from, to }
}

fn photon(left: usize, right: usize) -> Edge {
    Edge::Photon { left, right }
}

fn crossed() -> Graph {
    graph(&[], &[1, 2, 3, 0], &[2, 3, 0, 1])
}

#[test]
fn evidence_and_input_coordinates_survive_a_change_of_root() {
    let g = graph(&[], &[2, 3, 1, 0], &[2, 3, 0, 1]);
    let solved = QedAnswer::solve(&g).unwrap();
    let raw = solved.canonical();
    let view = solved.canon();
    assert_eq!(view.convention(), Convention::Qed);
    assert!(std::ptr::eq(view.representative(), &raw.graph));
    assert!(std::ptr::eq(view.transporter(), raw.image.as_slice()));
    assert!(std::ptr::eq(view.class(), &raw.class));
    assert_eq!(view.evidence().checked_against(), None);
    assert_eq!(view.evidence().reachability(), Support::Produced);
    assert_eq!(view.evidence().order(), OrderEvidence::Produced);
    let checked = solved.check().unwrap();
    assert_eq!(checked.evidence().checked_against(), Some(Subject::Qed(&g)));
    assert!(checked.evidence().complete_replay());
    assert_eq!(checked.evidence().order(), OrderEvidence::Exact);
    assert_eq!(checked.evidence().coefficient(), Support::Checked);
    assert_eq!(checked.transporter(), [0, 2, 1, 3]);
    assert!(checked.class().negative);
    assert_eq!(checked.coefficient().scalar(), Some(Sign::Positive));
    assert_eq!(checked.stabiliser_order().to_u128(), Some(2));
    assert_eq!(raw.symmetries().nth(1).unwrap(), [2, 3, 0, 1]);
    let group = checked.stabiliser();
    assert_eq!(group.elements().nth(1).unwrap(), [1, 0, 3, 2]);
    assert!(group.contains(&[1, 0, 3, 2]));
    assert!(!group.contains(&[2, 3, 0, 1]));
    assert!(checked.contains_transport(&[2, 0, 3, 1]));
    assert!(!checked.contains_transport(&[0, 1, 2, 3]));
    for p in [&[0, 1, 2][..], &[0, 1, 2, 2], &[0, 1, 2, usize::MAX]] {
        assert!(!group.contains(p));
        assert!(!checked.contains_transport(p));
    }

    let borrowed = check_qed(&g, raw).unwrap();
    assert!(std::ptr::eq(borrowed.canonical(), raw));
    assert!(borrowed.canon().evidence().complete_replay());
    assert_eq!(solved.canon().evidence().canonicality(), Support::Produced);
    assert!(check_qed(&raw.graph, raw).is_err());
}

#[test]
fn untrusted_orbit_and_class_must_be_verified_before_expansion() {
    let g = crossed();
    let claim = canonicalise(&g).unwrap();
    let mut bad = claim.clone();
    bad.orbit.truncate(1);
    bad.order = 1; // a valid subgroup, with a consistent but incomplete count
    assert!(matches!(
        check_qed(&g, &bad),
        Err(CertificateError::Symmetry { .. })
    ));
    bad = claim.clone();
    bad.order = 0;
    assert!(check_qed(&g, &bad).is_err());
    bad = claim.clone();
    bad.orbit[2] = usize::MAX;
    assert!(check_qed(&g, &bad).is_err());
    bad = claim.clone();
    bad.image.rotate_left(1); // reaches the least graph, violates the tie rule
    assert!(matches!(
        check_qed(&g, &bad),
        Err(CertificateError::EarlierRoot { .. })
    ));
    bad.image[0] = usize::MAX;
    assert!(matches!(
        check_qed(&g, &bad),
        Err(CertificateError::Transport)
    ));
    bad = claim.clone();
    bad.graph.photon.clear();
    assert!(check_qed(&g, &bad).is_err());
    bad = claim.clone();
    bad.class.negative = false;
    assert!(matches!(check_qed(&g, &bad), Err(CertificateError::Class)));
    bad = claim.clone();
    bad.class.cycles = vec![2, 2];
    assert!(check_qed(&g, &bad).is_err());
    let disconnected = graph(&[], &[0, 1], &[2, 3]);
    assert!(QedAnswer::solve(&disconnected).is_err());
    assert!(matches!(
        check_qed(&disconnected, &claim),
        Err(CertificateError::Input(_))
    ));
}

#[test]
fn signs_pinned_legs_and_bad_marks() {
    // The same pair of endpoints supports three different internal propagators.
    let g = graph(&[], &[1, 0], &[1, 0]);
    let a = QedAnswer::solve(&g).unwrap();
    let view = a.check().unwrap();
    let forward = view.mark(&[fermion(0, 1)]).unwrap();
    let backward = view.mark(&[fermion(1, 0)]).unwrap();
    let neutral = view.mark(&[photon(0, 1)]).unwrap();
    assert_eq!(forward.transporter_to(&backward), Some(vec![1, 0]));
    assert_eq!(forward.multiplicity(), 2);
    assert_eq!(neutral.multiplicity(), 1);
    assert_eq!(forward.transporter_to(&neutral), None);
    assert!(!neutral.canon().evidence().complete_replay());
    assert_eq!(neutral.canon().evidence().checked_against(), None);
    assert_eq!(
        view.mark(&[photon(0, 1); 2]).unwrap_err(),
        QedMarkError::Duplicate
    );

    // Reversing this pinned triangle changes the graph class.
    let left = graph(&[], &[1, 2, 0], &[3, 4, 5]);
    let right = graph(&[], &[2, 0, 1], &[3, 4, 5]);
    let a = QedAnswer::solve(&left).unwrap();
    let b = QedAnswer::solve(&right).unwrap();
    assert_ne!(a.canon().representative(), b.canon().representative());
    assert_eq!(
        a.canon()
            .mark(&[])
            .unwrap()
            .transporter_to(&b.canon().mark(&[]).unwrap()),
        None
    );
    for edge in [fermion(1, 0), photon(0, 3), fermion(usize::MAX, 0)] {
        assert_eq!(
            a.canon().mark(&[edge]).unwrap_err(),
            QedMarkError::NotInternal(edge)
        );
    }

    let direct = graph(&[0, 1], &[2, 3], &[1, 0]);
    let exchange = graph(&[0, 1], &[3, 2], &[1, 0]);
    for (g, negative) in [(&direct, false), (&exchange, true)] {
        let a = QedAnswer::solve(g).unwrap();
        let c = a.check().unwrap();
        assert_eq!(c.class().negative, negative);
        assert_eq!(c.coefficient().scalar(), Some(Sign::Positive));
        assert_eq!(c.stabiliser().order(), 1);
        assert!(!c.stabiliser().contains(&[1, 0]));
        for edge in [fermion(0, g.next[0]), photon(1, 0), photon(0, 0)] {
            assert!(c.mark(&[edge]).is_err());
        }
    }
}

// One flag per ordered port. Internal colours 0..3 become 3..6 when
// marked. Every external port has its own colour, even across species.
fn flags(g: &Graph, marks: &[Edge]) -> sparse::Graph {
    let n = g.vertices();
    let mut ports: Vec<_> = (0..3 * n)
        .map(|i| Flag {
            owner: i / 3,
            colour: i % 3,
            mate: None,
        })
        .collect();
    for (i, &v) in g.incoming.iter().enumerate() {
        ports[3 * v].colour = 6 + 3 * i;
    }
    for (v, &w) in g.next.iter().enumerate() {
        if w < n {
            ports[3 * v + 1].mate = Some(3 * w);
            ports[3 * w].mate = Some(3 * v + 1);
        } else {
            ports[3 * v + 1].colour = 7 + 3 * (w - n);
        }
    }
    for (v, &w) in g.photon.iter().enumerate() {
        if w < n {
            ports[3 * v + 2].mate = Some(3 * w + 2);
        } else {
            ports[3 * v + 2].colour = 8 + 3 * (w - n);
        }
    }
    for &edge in marks {
        let (i, j) = match edge {
            Edge::Fermion { from, to } => (3 * from + 1, 3 * to),
            Edge::Photon { left, right } => (3 * left + 2, 3 * right + 2),
        };
        assert_eq!(ports[i].mate, Some(j));
        ports[i].colour += 3;
        ports[j].colour += 3;
    }
    sparse::Graph::from_flags(&vec![0; n], 1, &ports).unwrap()
}

fn lift(map: &[usize]) -> Vec<usize> {
    let mut all = map.to_vec();
    for &w in map {
        all.extend((0..3).map(|i| map.len() + 3 * w + i));
    }
    all
}

// Compare both directions in input coordinates. A mere order comparison
// would miss conjugation errors on noncanonical numberings.
fn compare_groups<R>(input: &sparse::Graph, view: &QedCanon<'_, R>) {
    let solved = SparseAnswer::solve(input);
    let flag = solved.check().unwrap();
    let fibre = flag.transports().unwrap();
    assert_eq!(flag.stabiliser_order(), view.stabiliser_order());
    let elements: BTreeSet<_> = view.stabiliser().elements().map(|p| lift(&p)).collect();
    assert_eq!(elements.len(), view.stabiliser().order());
    for g in &elements {
        let map: Vec<_> = g.iter().map(|&v| flag.transporter()[v]).collect();
        assert!(fibre.contains(&map).unwrap());
    }
    for g in flag.stabiliser_generators() {
        assert!(elements.contains(g));
    }
}

fn permutations(map: &mut [usize], i: usize, visit: &mut impl FnMut(&[usize])) {
    if i == map.len() {
        return visit(map);
    }
    for j in i..map.len() {
        map.swap(i, j);
        permutations(map, i + 1, visit);
        map.swap(i, j);
    }
}

fn check_marks(g: &Graph, sets: impl Iterator<Item = Vec<Edge>>) {
    let answer = QedAnswer::solve(g).unwrap();
    let view = answer.check().unwrap();
    let plain = flags(g, &[]);
    compare_groups(&plain, &view);
    let mut all: Vec<_> = (0..g.vertices()).collect();
    for edges in sets {
        let marked = view.mark(&edges).unwrap();
        let m = marked.canon();
        let key = m.representative();
        let source = flags(g, &edges);
        let target = flags(key.graph, &key.edges);
        compare_groups(&source, &m);
        assert_eq!(source.relabel(&lift(m.transporter())).unwrap(), target);
        let mut orbit = BTreeSet::new();
        let mut fixers = BTreeSet::new();
        let mut hits = 0;
        permutations(&mut all, 0, &mut |p| {
            let extended = lift(p);
            let image = source.relabel(&extended).unwrap();
            assert_eq!(m.contains_transport(p), image == target);
            assert_eq!(m.stabiliser().contains(p), image == source);
            hits += usize::from(image == target);
            if image == source {
                fixers.insert(p.to_vec());
            }
            if plain.relabel(&extended).unwrap() == plain {
                orbit.insert(image);
            }
        });
        assert_eq!(fixers, m.stabiliser().elements().collect());
        assert_eq!(hits, m.stabiliser().order());
        assert_eq!(orbit.len(), marked.multiplicity());
        assert_eq!(hits * orbit.len(), view.stabiliser().order());
    }
}

#[test]
fn all_subsets_and_all_maps_agree_with_coloured_flags() {
    // All four-vertex vacuum classes in a different vertex order, plus
    // pinned labels, a tadpole, parallel edges and two pinned sink orders.
    let mut cases = vec![
        graph(&[1], &[0, 2], &[1, 0]),
        graph(&[], &[1, 2, 0], &[3, 4, 5]),
        graph(&[1, 0], &[2, 3], &[1, 0]),
        graph(&[0, 1], &[2, 3], &[1, 0]),
        graph(&[], &[1, 0], &[1, 0]),
    ];
    Process::new(0, 0, 3)
        .visit(Filter::ALL, |d| {
            cases.push(d.graph.relabel(&[2, 0, 1, 3]).unwrap())
        })
        .unwrap();
    for g in &cases {
        let edges: Vec<_> = g.edges().collect();
        let sets = (0..1 << edges.len()).map(|mask: usize| {
            (0..edges.len())
                .rev()
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| edges[i])
                .collect()
        });
        check_marks(g, sets);
    }
    // A noncommuting group of order six, including a loop interchange.
    let ladder = graph(&[], &[1, 2, 0, 5, 3, 4], &[3, 4, 5, 0, 1, 2])
        .relabel(&[4, 0, 1, 3, 5, 2])
        .unwrap();
    assert_eq!(canonicalise(&ladder).unwrap().order, 6);
    check_marks(&ladder, ladder.edges().map(|edge| vec![edge]));
}

#[test]
fn two_numberings_share_a_marked_key_only_for_equivalent_placements() {
    let g = crossed();
    let other = g.relabel(&[2, 0, 1, 3]).unwrap();
    let a = QedAnswer::solve(&g).unwrap();
    let b = QedAnswer::solve(&other).unwrap();
    let opposite = [fermion(0, 1), fermion(2, 3)];
    let adjacent = [fermion(0, 1), fermion(1, 2)];
    let rotated = [fermion(3, 2), fermion(0, 1)];
    let x = a.canon().mark(&opposite).unwrap();
    let y = b.canon().mark(&rotated).unwrap();
    let z = a.canon().mark(&adjacent).unwrap();
    assert_eq!(x.multiplicity(), 2);
    assert_eq!(x.canon().stabiliser().order(), 2);
    assert_eq!(z.multiplicity(), 4);
    assert_eq!(x.canon().representative(), y.canon().representative());
    assert_eq!(x.canon().representative().edges, opposite);
    assert_eq!(x.transporter_to(&z), None);
    let map = x.transporter_to(&y).unwrap();
    assert_eq!(
        flags(&g, &opposite).relabel(&lift(&map)).unwrap(),
        flags(&other, &rotated)
    );
    assert_eq!(x.canon().class().negative, y.canon().class().negative);
    assert_eq!(x.canon().coefficient().scalar(), Some(Sign::Positive));
}

#[test]
fn four_pinned_photons_on_one_fermion_cycle() {
    // With photon zero as origin, pair the 2k unlabelled positions of
    // the directed cycle. This gives (n-1)! / (2^k k!) diagrams.
    let proper_even = Filter {
        cycles: Cycles::Even,
        one_pi: true,
    };
    for (loops, expected) in [(2, 60), (3, 630)] {
        let p = Process::new(0, 4, loops);
        let k = loops - 1;
        let n = 2 * k + 4;
        let census = p.census(proper_even).unwrap().with_closed_loops(1);
        assert_eq!(census.total().to_u128(), Some(expected));
        assert_eq!(
            census.labelled().negative.to_u128(),
            Some(expected * (2..=n as u128).product::<u128>())
        );
        assert!(census.labelled().positive.is_zero());
        let mut keys = BTreeSet::new();
        p.visit(proper_even, |d| {
            if d.cycles.len() != 1 {
                return;
            }
            let answer = QedAnswer::solve(d.graph).unwrap();
            let c = answer.check().unwrap();
            assert_eq!(c.class().cycles, [n]);
            assert!(c.class().negative);
            assert_eq!(c.coefficient().scalar(), Some(Sign::Positive));
            assert_eq!(c.stabiliser().order(), 1);
            let mut placements = BTreeSet::new();
            for e in d.graph.edges().filter(|e| matches!(e, Edge::Photon { .. })) {
                let marked = c.mark(&[e]).unwrap();
                assert_eq!(marked.multiplicity(), 1);
                assert!(placements.insert(marked.canon().representative().edges.clone()));
            }
            assert_eq!(placements.len(), k);
            assert!(keys.insert(c.representative().clone()));
        })
        .unwrap();
        assert_eq!(keys.len() as u128, expected);
        let quenched = Filter {
            cycles: Cycles::None,
            one_pi: true,
        };
        assert!(p.census(quenched).unwrap().total().is_zero());
    }
}

#[test]
fn replay_binds_both_inputs_and_keeps_wick_sign_separate() {
    use canonicalisation::answer::QedMarkCheckError as Error;

    let g = crossed();
    let edges = [photon(1, 3)];
    let solved = QedAnswer::solve(&g).unwrap();
    let produced = solved.check().unwrap().mark(&edges).unwrap();
    assert_eq!(produced.canon().evidence().checked_against(), None);
    let claim = produced.claim();
    assert_eq!(claim.canonical.order, 4);
    assert_eq!(claim.edges, [photon(0, 2)]);
    assert_eq!(claim.image, [1, 2, 3, 0]);
    assert_eq!(claim.roots, [0, 2]);
    assert_eq!(claim.multiplicity, 2);
    let checked = check_qed_mark(&g, &edges, &claim).unwrap();
    assert_eq!(checked.claim(), claim);
    let view = checked.canon();
    assert_eq!(
        view.evidence().checked_against(),
        Some(Subject::QedMarked(&g, &edges))
    );
    assert!(view.evidence().complete_replay());
    assert_eq!(view.evidence().order(), OrderEvidence::Exact);
    assert_eq!(view.evidence().coefficient(), Support::Checked);
    assert_eq!(view.stabiliser().order(), 2);
    // Same root image as the identity, but the arrows are reversed.
    assert!(!view.stabiliser().contains(&[0, 3, 2, 1]));
    assert!(view.class().negative);
    assert_eq!(view.coefficient().scalar(), Some(Sign::Positive));
    // Both choices to the least set are genuine. The certificate specifies
    // the first one, and neither can change the relative sign.
    for image in [[1, 2, 3, 0], [3, 0, 1, 2]] {
        assert!(view.contains_transport(&image));
        assert_eq!(
            g.relabel(&image).unwrap().classify().unwrap(),
            *view.class()
        );
        for sign in [Sign::Negative, Sign::Zero] {
            let mut bad = claim.clone();
            bad.image = image.to_vec();
            bad.coefficient = sign;
            assert_eq!(
                check_qed_mark(&g, &edges, &bad).err(),
                Some(Error::Coefficient)
            );
        }
        let mut bad = claim.clone();
        bad.image = image.to_vec();
        bad.canonical.class.negative = false;
        assert_eq!(
            check_qed_mark(&g, &edges, &bad).err(),
            Some(Error::Graph(CertificateError::Class))
        );
    }
    for image in [
        vec![0, 1, 2, 3], // graph transport outside the marked coset
        vec![3, 0, 1, 2], // later tie
        vec![1, 2, 3, usize::MAX],
        vec![1, 2, 3, 3],
        vec![],
    ] {
        let mut bad = claim.clone();
        bad.image = image;
        assert_eq!(
            check_qed_mark(&g, &edges, &bad).err(),
            Some(Error::Transport)
        );
    }
    for roots in [
        vec![0],
        vec![0, 1],
        vec![2, 0],
        vec![0, 0],
        vec![usize::MAX],
    ] {
        let mut bad = claim.clone();
        bad.roots = roots;
        assert_eq!(check_qed_mark(&g, &edges, &bad).err(), Some(Error::Roots));
    }
    for multiplicity in [0, 1, usize::MAX] {
        let mut bad = claim.clone();
        bad.multiplicity = multiplicity;
        assert_eq!(
            check_qed_mark(&g, &edges, &bad).err(),
            Some(Error::Multiplicity)
        );
    }
    let mut bad = claim.clone();
    bad.edges = edges.to_vec();
    bad.image = vec![0, 1, 2, 3]; // attained but not least
    assert_eq!(
        check_qed_mark(&g, &edges, &bad).err(),
        Some(Error::Representative)
    );
    bad.edges = vec![photon(0, 1)]; // unattained lower bound
    assert_eq!(
        check_qed_mark(&g, &edges, &bad).err(),
        Some(Error::Representative)
    );
    for edge in [photon(3, 1), fermion(1, 0), photon(0, 1), fermion(0, 2)] {
        assert_eq!(
            check_qed_mark(&g, &[edge], &claim).err(),
            Some(Error::Mark(QedMarkError::NotInternal(edge)))
        );
    }
    assert_eq!(
        check_qed_mark(&g, &[photon(1, 3); 2], &claim).err(),
        Some(Error::Mark(QedMarkError::Duplicate))
    );
    assert_eq!(
        check_qed_mark(&g, &[photon(0, 2)], &claim).err(),
        Some(Error::Transport)
    );
    assert_eq!(
        check_qed_mark(&g, &[], &claim).err(),
        Some(Error::Representative)
    );
    let other = graph(&[], &[1, 0, 3, 2], &[2, 3, 0, 1]);
    assert_eq!(
        check_qed_mark(&other, &edges, &claim).err(),
        Some(Error::Graph(CertificateError::Transport))
    );
    for (pinned, leg) in [
        (graph(&[0], &[1, 2], &[1, 0]), fermion(1, 2)),
        (graph(&[], &[0], &[1]), photon(0, 1)),
    ] {
        let empty = QedAnswer::solve(&pinned)
            .unwrap()
            .canon()
            .mark(&[])
            .unwrap()
            .claim();
        assert!(check_qed_mark(&pinned, &[], &empty).is_ok());
        assert_eq!(
            check_qed_mark(&pinned, &[leg], &empty).err(),
            Some(Error::Mark(QedMarkError::NotInternal(leg)))
        );
    }
}

// Enumerate labelled tables without using the QED generator, traversal,
// relabelling or classification. With one circle and f open components,
// connectivity needs at least f internal photons, hence f <= n / 2.
fn small_single_cycle_inputs() -> Vec<Graph> {
    let mut inputs = Vec::new();
    for n in 1..=4 {
        let mut photons = BTreeSet::new();
        permutations(&mut (0..n).collect::<Vec<_>>(), 0, &mut |p| {
            for k in 0..=n / 2 {
                let mut mates = vec![0; n];
                for pair in p[..2 * k].chunks_exact(2) {
                    mates[pair[0]] = pair[1];
                    mates[pair[1]] = pair[0];
                }
                for (i, &v) in p[2 * k..].iter().enumerate() {
                    mates[v] = n + i;
                }
                photons.insert(mates);
            }
        });
        for f in 0..=n / 2 {
            permutations(&mut (0..n + f).collect::<Vec<_>>(), 0, &mut |p| {
                let (starts, next) = p.split_at(f);
                if starts.iter().any(|&v| v >= n) {
                    return;
                }
                let mut seen = vec![false; n];
                let mut cycles = 0;
                for &start in starts {
                    let mut v = start;
                    while v < n && !seen[v] {
                        seen[v] = true;
                        v = next[v];
                    }
                }
                for start in 0..n {
                    if !seen[start] {
                        cycles += 1;
                        let mut v = start;
                        while !seen[v] {
                            seen[v] = true;
                            v = next[v];
                        }
                    }
                }
                if cycles != 1 {
                    return;
                }
                for mates in &photons {
                    let mut reached = vec![false; n];
                    reached[0] = true;
                    for _ in 1..n {
                        for v in 0..n {
                            for w in [next[v], mates[v]] {
                                if w < n && (reached[v] || reached[w]) {
                                    reached[v] = true;
                                    reached[w] = true;
                                }
                            }
                        }
                    }
                    if reached.iter().all(|&b| b) {
                        inputs.push(graph(starts, next, mates));
                    }
                }
            });
        }
    }
    inputs
}

type Link = [usize; 3];

fn links(g: &Graph) -> Vec<Link> {
    let mut links = Vec::new();
    let n = g.next.len();
    for (i, &v) in g.incoming.iter().enumerate() {
        links.push([2, n + i, v]);
    }
    for v in 0..n {
        links.push([0, v, g.next[v]]);
        if v < g.photon[v] {
            links.push([1, v, g.photon[v]]);
        }
    }
    links.sort_unstable();
    links
}

fn rename(links: &[Link], p: &[usize]) -> Vec<Link> {
    let point = |v| p.get(v).copied().unwrap_or(v);
    let mut moved = Vec::new();
    for &[kind, a, b] in links {
        let (x, y) = (point(a), point(b));
        moved.push(if kind == 1 && x > y {
            [1, y, x]
        } else {
            [kind, x, y]
        });
    }
    moved.sort_unstable();
    moved
}

fn as_edges(set: &[Link]) -> Vec<Edge> {
    set.iter()
        .map(|&[k, a, b]| if k == 0 { fermion(a, b) } else { photon(a, b) })
        .collect()
}

#[test]
fn brute_force_every_small_single_cycle_and_zero_one_or_two_marks() {
    let mut cases = small_single_cycle_inputs();
    let singles = cases.len();
    cases.extend([
        graph(&[], &[1, 0, 3, 2], &[2, 3, 0, 1]), // two circles
        graph(&[], &[0, 1], &[1, 0]),
        graph(&[1], &[2, 0], &[1, 0]), // open line
        graph(&[1, 0], &[2, 3], &[1, 0]),
    ]);
    let mut pairs = BTreeSet::new();
    let mut count = 0;
    for g in &cases {
        let n = g.next.len();
        let plain = links(g);
        let mut maps = vec![];
        permutations(&mut (0..n).collect::<Vec<_>>(), 0, &mut |p| {
            maps.push((p.to_vec(), rename(&plain, p)));
        });
        let internal: Vec<_> = plain
            .iter()
            .copied()
            .filter(|&[_, x, y]| x < n && y < n)
            .collect();
        let mut sets = vec![vec![]];
        for (i, &edge) in internal.iter().enumerate() {
            sets.push(vec![edge]);
            for &earlier in &internal[..i] {
                sets.push(vec![earlier, edge]);
            }
        }
        let answer = QedAnswer::solve(g).unwrap();
        let c = answer.canonical();
        let target = links(&c.graph);
        let root = c.image.iter().position(|&i| i == 0).unwrap();
        for set in sets {
            count += 1;
            let edges = as_edges(&set);
            let claim = answer.canon().mark(&edges).unwrap().claim();
            let checked = check_qed_mark(g, &edges, &claim).unwrap();
            let view = checked.canon();
            let mut placements = BTreeSet::new();
            let mut fixers = BTreeSet::new();
            let mut candidates = BTreeSet::new();
            let mut all = BTreeSet::new();
            for (p, graph) in &maps {
                let moved = rename(&set, p);
                if *graph == plain {
                    placements.insert(moved.clone());
                    if moved == set {
                        fixers.insert(p.clone());
                    }
                }
                if *graph == target {
                    // p = t a, so p(t⁻¹(0)) breaks ties by a(0).
                    candidates.insert((moved.clone(), p[root], p));
                }
                all.insert((graph, moved));
            }
            let (best, _, first) = candidates.first().unwrap();
            assert_eq!(claim.edges, as_edges(best));
            assert_eq!(claim.image, **first);
            assert_eq!(fixers, view.stabiliser().elements().collect());
            let images = answer
                .canon()
                .stabiliser()
                .elements()
                .map(|p| rename(&set, &p));
            assert_eq!(placements, images.collect());
            assert_eq!(claim.multiplicity, placements.len());
            assert_eq!(claim.roots.len(), fixers.len());
            let mut roots: Vec<_> = fixers.iter().map(|p| c.image[p[root]]).collect();
            roots.sort_unstable();
            assert_eq!(claim.roots, roots);
            let (graph, moved) = all.pop_first().unwrap();
            pairs.insert(((n, graph.clone(), moved), (c.graph.clone(), claim.edges)));
        }
    }
    // Either projection is injective on the distinct pairs of keys.
    assert_eq!(
        pairs.len(),
        pairs.iter().map(|(x, _)| x).collect::<BTreeSet<_>>().len()
    );
    assert_eq!(
        pairs.len(),
        pairs.iter().map(|(_, y)| y).collect::<BTreeSet<_>>().len()
    );
    assert_eq!((singles, count, pairs.len()), (924, 11_196, 538));
}
