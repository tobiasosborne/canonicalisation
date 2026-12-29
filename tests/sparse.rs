//! Independent small graph oracles, and closed families with known symmetries.

use canonicalisation::order::Order;
use canonicalisation::sparse::{Error, Graph};
use std::collections::{BTreeMap, HashSet};

fn permutations(p: &mut [usize], i: usize, visit: &mut impl FnMut(&[usize])) {
    if i == p.len() {
        visit(p);
    }
    for j in i..p.len() {
        p.swap(i, j);
        permutations(p, i + 1, visit);
        p.swap(i, j);
    }
}

fn check(g: &Graph, seed: u64) -> Graph {
    let lab = g.canonicalise();
    let canonical = g.relabel(&lab.image).unwrap();
    assert!(canonical.colours().is_sorted());
    assert!(lab.check_witnesses(g, &canonical));
    let mut p: Vec<_> = (0..g.len()).collect();
    let mut s = seed;
    for i in 1..p.len() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        p.swap(i, s as usize % (i + 1));
    }
    let h = g.relabel(&p).unwrap();
    let moved = h.canonicalise();
    assert_eq!(moved.order, lab.order);
    assert_eq!(h.relabel(&moved.image).unwrap(), canonical);
    assert!(moved.check_witnesses(&h, &canonical));
    canonical
}

fn brute(g: &Graph) -> Graph {
    let lab = g.canonicalise();
    let mut group = HashSet::new();
    let mut todo = vec![(0..g.len()).collect::<Vec<_>>()];
    while let Some(p) = todo.pop() {
        if group.insert(p.clone()) {
            for q in &lab.generators {
                todo.push(p.iter().map(|&v| q[v]).collect());
            }
        }
    }
    assert_eq!(lab.order.to_u128(), Some(group.len() as u128));
    // Compare adjacency as a set of unordered pairs, with no solver calls.
    let mut orbit_min = None;
    let input: HashSet<_> = g.edges().collect();
    permutations(&mut (0..g.len()).collect::<Vec<_>>(), 0, &mut |p| {
        let edges: Vec<_> = input
            .iter()
            .map(|&(u, v)| (p[u].min(p[v]), p[u].max(p[v])))
            .collect();
        let mut colours = vec![0; g.len()];
        for (u, &v) in p.iter().enumerate() {
            colours[v] = g.colours()[u];
        }
        let auto = colours == g.colours() && edges.iter().all(|e| input.contains(e));
        assert_eq!(group.contains(p), auto, "graph {g:?} map {p:?}");
        if colours.is_sorted() {
            let h = Graph::new(colours, &edges).unwrap();
            if orbit_min.as_ref().is_none_or(|old| &h < old) {
                orbit_min = Some(h);
            }
        }
    });
    orbit_min.unwrap()
}

#[test]
fn all_graphs_through_five_and_coloured_samples() {
    let mut table = BTreeMap::new();
    for n in 0..=6 {
        let possible: Vec<_> = (0..n).flat_map(|i| (0..i).map(move |j| (i, j))).collect();
        let count = 1usize << possible.len();
        for mask in (0..count).step_by(if n == 6 { 509 } else { 1 }) {
            let edges: Vec<_> = possible
                .iter()
                .enumerate()
                .filter(|(i, _)| mask >> i & 1 != 0)
                .map(|(_, &e)| e)
                .collect();
            let colours = (0..n)
                .map(|i| if n == 6 { (mask >> i) & 1 } else { 0 })
                .collect();
            let g = Graph::new(colours, &edges).unwrap();
            let canonical = check(&g, mask as u64 + 1);
            let least = brute(&g);
            assert_eq!(
                table.entry(least).or_insert_with(|| canonical.clone()),
                &canonical
            );
        }
    }
}

#[test]
fn rejects_bad_edges_maps_and_subgroups() {
    assert_eq!(Graph::new(vec![1], &[(0, 1)]), Err(Error::Endpoint(1)));
    assert_eq!(Graph::new(vec![0], &[(0, 0)]), Err(Error::Loop(0)));
    assert_eq!(
        Graph::new(vec![1, 0], &[(0, 1), (1, 0)]),
        Err(Error::Repeated(0, 1))
    );
    let g = Graph::new(vec![0; 4], &[(0, 1), (1, 2), (2, 3), (3, 0)]).unwrap();
    let lab = g.canonicalise();
    let rep = g.relabel(&lab.image).unwrap();
    for p in [vec![], vec![0, 1, 1, 3], vec![0, 1, 2, 4]] {
        assert!(!g.is_automorphism(&p));
        assert_eq!(g.relabel(&p), Err(Error::Permutation));
    }
    let mut bad = lab.clone();
    bad.generators.push(vec![1, 0, 2, 3]);
    assert!(!bad.check_witnesses(&g, &rep));
    bad = lab.clone();
    bad.generators.clear();
    assert!(!bad.check_witnesses(&g, &rep));
    bad = lab.clone();
    bad.order *= 2;
    assert!(!bad.check_witnesses(&g, &rep));
    bad = lab;
    bad.image[1] = bad.image[0];
    assert!(!bad.check_witnesses(&g, &rep));
}

#[test]
fn symmetric_families_use_block_generators() {
    let star = Graph::new(
        vec![0; 1001],
        &(1..=1000).map(|i| (0, i)).collect::<Vec<_>>(),
    )
    .unwrap();
    let lab = star.canonicalise();
    assert_eq!(lab.order, (1..=1000).product::<Order>());
    assert_eq!(lab.generators.len(), 2);
    assert!(lab.generators.iter().all(|p| star.is_automorphism(p)));
    let pairs = Graph::new(
        vec![0; 2000],
        &(0..1000).map(|i| (2 * i, 2 * i + 1)).collect::<Vec<_>>(),
    )
    .unwrap();
    let lab = pairs.canonicalise();
    assert_eq!(lab.order, (1..=1000).map(|i| 2 * i).product::<Order>());
    assert_eq!(lab.generators.len(), 3);
    assert!(lab.generators.iter().all(|p| pairs.is_automorphism(p)));
}

// Build without consulting the recovery code. Even subsets of three
// neighbours are the four interior vertices of a cubic gadget.
fn cfi(base: &[(usize, usize)], twists: usize, coloured: bool) -> Graph {
    let gates = 2 * base.len() / 3;
    let mut edges = Vec::new();
    let mut next = vec![0; gates];
    let mut colours = vec![0; gates * 10];
    for (i, &(x, y)) in base.iter().enumerate() {
        let mut port = |g: usize| {
            let j = next[g];
            next[g] += 1;
            let v = 10 * g + 4 + 2 * j;
            for (k, bits) in [0, 3, 5, 6].into_iter().enumerate() {
                edges.push((10 * g + k, v + ((bits >> j) & 1)));
            }
            if coloured {
                colours[v] = i + 1;
                colours[v + 1] = i + 1;
            }
            v
        };
        let a = port(x);
        let b = port(y);
        for r in 0..2 {
            edges.push((a + r, b + (r ^ ((twists >> i) & 1))));
        }
    }
    Graph::new(colours, &edges).unwrap()
}

#[test]
fn nontrivial_cubic_quotients_and_parity() {
    let tetra = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    for coloured in [false, true] {
        let mut reps = [None, None];
        for twist in [0usize, 1, 2, 3, 15, 37, 42, 63] {
            let g = cfi(&tetra, twist, coloured);
            let canonical = check(&g, twist as u64 + 321);
            assert_eq!(
                g.canonicalise().order.to_u128(),
                Some(if coloured { 8 } else { 192 })
            );
            let class = (twist.count_ones() % 2) as usize;
            assert_eq!(
                reps[class].get_or_insert_with(|| canonical.clone()),
                &canonical
            );
        }
        assert_ne!(reps[0], reps[1]);
    }
    for twist in [0, 1, 2, 3] {
        let g = cfi(&[(0, 1), (0, 1), (0, 1)], twist, false);
        check(&g, 17);
        assert_eq!(
            g.canonicalise().order.to_u128(),
            Some(count_automorphisms(&g) as u128)
        );
    }
}

#[test]
fn incidence_graph_and_broken_design() {
    let mut edges: Vec<_> = (0..7)
        .flat_map(|i| [0, 1, 3].map(|d| (i, 7 + (i + d) % 7)))
        .collect();
    let colours = (0..14).map(|i| i / 7).collect::<Vec<_>>();
    let fano = Graph::new(colours.clone(), &edges).unwrap();
    check(&fano, 21);
    assert_eq!(fano.canonicalise().order.to_u128(), Some(168));
    edges[0].1 = 9;
    edges[6].1 = 7;
    let broken = Graph::new(colours, &edges).unwrap();
    check(&broken, 21);
    assert_ne!(broken.canonicalise().order, fano.canonicalise().order);
}

#[test]
fn regular_graphs_beyond_the_special_reductions() {
    // Rook and Shrikhande have the same size, degree, and numbers of
    // common neighbours for both adjacent and nonadjacent pairs.
    let make = |rook| {
        let mut edges = Vec::new();
        for u in 0..16 {
            for v in 0..u {
                let i = (4 + u / 4 - v / 4) % 4;
                let j = (4 + u % 4 - v % 4) % 4;
                let adjacent = if rook {
                    i == 0 || j == 0
                } else {
                    matches!((i, j), (0, 1 | 3) | (1 | 3, 0) | (1, 1) | (3, 3))
                };
                if adjacent {
                    edges.push((v, u));
                }
            }
        }
        Graph::new(vec![0; 16], &edges).unwrap()
    };
    let (a, b) = (make(true), make(false));
    for (g, expected) in [(&a, 1152), (&b, 192)] {
        assert_eq!(count_automorphisms(g), expected);
        assert_eq!(g.canonicalise().order.to_u128(), Some(expected as u128));
    }
    assert_ne!(check(&a, 27), check(&b, 71));
    // Distinct component types remain separate even with identical
    // refinement parameters. Exactly two of these three copies permute.
    let edges: Vec<_> = a
        .edges()
        .chain(b.edges().map(|(i, j)| (i + 16, j + 16)))
        .chain(a.edges().map(|(i, j)| (i + 32, j + 32)))
        .collect();
    let sum = Graph::new(vec![0; 48], &edges).unwrap();
    check(&sum, 129);
    assert_eq!(
        sum.canonicalise().order.to_u128(),
        Some(2 * 1152 * 1152 * 192)
    );

    // All ways to add a simple bipartite matching across the two
    // consecutive halves of a ten-cycle. No individualising colours.
    let mut seed = 0;
    permutations(&mut [5, 6, 7, 8, 9], 0, &mut |p| {
        if p[0] == 9 || p[4] == 5 {
            return;
        }
        let edges: Vec<_> = (0..10)
            .map(|i| (i, (i + 1) % 10))
            .chain(p.iter().copied().enumerate())
            .collect();
        let g = Graph::new(vec![0; 10], &edges).unwrap();
        seed += 1;
        check(&g, seed);
        assert_eq!(
            g.canonicalise().order.to_u128(),
            Some(count_automorphisms(&g) as u128)
        );
    });
    assert_eq!(seed, 78);
}

// Enumerate bijections directly, extending along a previously mapped edge
// when possible. This also covers graphs with overlapping tetrahedra where
// assuming a distinguished decomposition would give a wrong order.
fn count_automorphisms(g: &Graph) -> usize {
    fn extend(g: &Graph, p: &mut [usize], used: &mut [bool], left: usize) -> usize {
        if left == 0 {
            return 1;
        }
        let adj = g.adjacency();
        let v = (0..g.len())
            .filter(|&v| p[v] == usize::MAX)
            .max_by_key(|&v| adj[v].iter().filter(|&&w| p[w] != usize::MAX).count())
            .unwrap();
        let mut count = 0;
        for w in 0..g.len() {
            if !used[w]
                && g.colours()[v] == g.colours()[w]
                && adj[v].len() == adj[w].len()
                && adj[v]
                    .iter()
                    .all(|&x| p[x] == usize::MAX || adj[w].contains(&p[x]))
            {
                p[v] = w;
                used[w] = true;
                count += extend(g, p, used, left - 1);
                used[w] = false;
                p[v] = usize::MAX;
            }
        }
        count
    }
    extend(
        g,
        &mut vec![usize::MAX; g.len()],
        &mut vec![false; g.len()],
        g.len(),
    )
}

#[test]
fn dimacs_checks_and_answer_shape() {
    use canonicalisation::sparse::{parse_dimacs, write_labelling};
    let g = parse_dimacs("c coloured path\np edge 3 2\nn 1 4\ne 1 2\ne 3 2\n").unwrap();
    let mut bytes = Vec::new();
    write_labelling(&mut bytes, &g.canonicalise()).unwrap();
    assert_eq!(
        String::from_utf8(bytes).unwrap(),
        "sparse-graph-v1\norder 1\nimage 3 2 1 0\ngenerators 0\n"
    );
    for bad in [
        "",
        "p edge 2 1",
        "p edge 2 0\ne 1 2",
        "p edge 2 1\ne 0 2",
        "p edge 2 0\nn 2 1\nn 2 1",
        "p edge 2 0\nn 1 -2",
        "p edge 2 1\ne 1 1",
        "p edge 1 0\np edge 1 0",
        "p edge 2 0\nn 1 2 extra",
    ] {
        assert!(parse_dimacs(bad).is_err(), "{bad}");
    }
}
