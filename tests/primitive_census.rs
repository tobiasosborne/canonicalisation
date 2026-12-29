//! The census against exhaustive enumeration, the quartic multigraph atlas,
//! published counts and exact sums of symmetry factors.

use canonicalisation::primitive::census::{
    Error, MAX_VERTICES, Part, Tally, decompletions, label, separating_triple, small_cut, visit,
    visit_part,
};
use canonicalisation::{primitive, quartic};
use std::collections::{BTreeMap, BTreeSet};

type Edges = Vec<(usize, usize)>;

/// Connected, without cut vertex, without 2-edge cut, primitive, irreducible,
/// decompletions, for 5 to 17 vertices. The first column is OEIS A006820. The
/// others are Table 2 of Balduf, JHEP 11 (2023) 160.
const PUBLISHED: [[u64; 6]; 13] = [
    [1, 1, 1, 1, 1, 1],
    [1, 1, 1, 1, 1, 1],
    [2, 2, 2, 2, 1, 3],
    [6, 6, 6, 5, 4, 10],
    [16, 16, 16, 14, 11, 44],
    [59, 59, 58, 49, 41, 248],
    [265, 264, 262, 227, 190, 1688],
    [1544, 1542, 1532, 1354, 1182, 13094],
    [10778, 10768, 10726, 9722, 8687, 114016],
    [88168, 88126, 87915, 81305, 74204, 1081529],
    [805491, 805281, 804108, 755643, 700242, 11048898],
    [8037418, 8036251, 8028714, 7635677, 7160643, 120451435],
    [86221634, 86214189, 86159508, 82698184, 78270390, 1393614379],
];

/// Labelled completed primitive graphs on 5 to 17 vertices, computed from
/// the zero-dimensional field theory by `primitive_census_mass.py`.
const LABELLED: [u128; 13] = [
    1,
    15,
    465,
    18515,
    956340,
    61542180,
    4812563700,
    448512857100,
    49057441587000,
    6219424564353000,
    904483078451152200,
    149561682720248799000,
    27905529590818503624000,
];

struct Random(u64);

impl Random {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % n
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for i in (1..items.len()).rev() {
            items.swap(i, self.below(i + 1));
        }
    }
}

fn rename(edges: &[(usize, usize)], position: &[usize]) -> Edges {
    let mut image: Edges = edges
        .iter()
        .map(|&(a, b)| (position[a].min(position[b]), position[a].max(position[b])))
        .collect();
    image.sort_unstable();
    image
}

fn factorial(n: usize) -> u128 {
    (2..=n as u128).product()
}

fn census(n: usize) -> BTreeMap<Edges, u128> {
    let mut graphs = BTreeMap::new();
    visit(n, |edges, order| {
        assert!(edges.is_sorted());
        assert_eq!(graphs.insert(edges.to_vec(), order), None);
    })
    .unwrap();
    graphs
}

/// Every edge set with four edges at each of n labelled vertices.
fn all_labelled(n: usize, emit: &mut impl FnMut(&[(usize, usize)])) {
    fn extend(
        n: usize,
        pair: (usize, usize),
        degree: &mut Vec<usize>,
        edges: &mut Edges,
        emit: &mut impl FnMut(&[(usize, usize)]),
    ) {
        let (a, b) = pair;
        if a + 1 == n {
            if degree[a] == 4 {
                emit(edges);
            }
            return;
        }
        if b == n {
            if degree[a] == 4 {
                extend(n, (a + 1, a + 2), degree, edges, emit);
            }
            return;
        }
        extend(n, (a, b + 1), degree, edges, emit);
        if degree[a] < 4 && degree[b] < 4 {
            degree[a] += 1;
            degree[b] += 1;
            edges.push(pair);
            extend(n, (a, b + 1), degree, edges, emit);
            edges.pop();
            degree[a] -= 1;
            degree[b] -= 1;
        }
    }
    extend(n, (0, 1), &mut vec![0; n], &mut Vec::new(), emit);
}

/// The definition, over all subsets. Counts edges, including parallel ones.
fn thin(n: usize, edges: &[(usize, usize)], side: u32) -> bool {
    let size = side.count_ones() as usize;
    let crossing = edges
        .iter()
        .filter(|(a, b)| (side >> a ^ side >> b) & 1 != 0);
    size >= 2 && size + 2 <= n && crossing.count() <= 4
}

fn mask(side: &[usize]) -> u32 {
    side.iter().fold(0, |m, v| m | 1 << v)
}

fn connected_without(n: usize, edges: &[(usize, usize)], gone: u32) -> bool {
    let whole = ((1u64 << n) - 1) as u32 & !gone;
    let mut seen = whole & whole.wrapping_neg();
    loop {
        let before = seen;
        for (a, b) in edges {
            if (gone >> a | gone >> b) & 1 == 0 && (seen >> a | seen >> b) & 1 != 0 {
                seen |= 1 << a | 1 << b;
            }
        }
        if seen == before {
            return seen == whole;
        }
    }
}

// Compare the generated set with every labelled graph. Each canonical class
// must have the size that its group order predicts.
fn exhaustive(n: usize, connected: usize) {
    let mut classes: BTreeMap<Edges, (u128, u128)> = BTreeMap::new();
    all_labelled(n, &mut |edges| {
        let (position, order) = label(n, edges).unwrap();
        let class = classes
            .entry(rename(edges, &position))
            .or_insert((order, 0));
        assert_eq!(class.0, order);
        class.1 += 1;
    });
    assert_eq!(classes.len(), connected);
    classes.retain(|edges, &mut (order, size)| {
        assert_eq!(order * size, factorial(n));
        (0..1 << n).all(|side| !thin(n, edges, side))
    });
    let expected: BTreeMap<_, _> = classes.into_iter().map(|(k, v)| (k, v.0)).collect();
    assert_eq!(census(n), expected);
}

#[test]
fn matches_all_labelled_graphs() {
    for (n, connected) in [(5, 1), (6, 1), (7, 2), (8, 6)] {
        exhaustive(n, connected);
    }
}

#[test]
#[ignore = "labels a million graphs"]
fn matches_all_labelled_graphs_on_nine_vertices() {
    exhaustive(9, 16);
}

// The atlas enumerates all multigraphs with another program and marks the
// representative of each class in the same way.
fn matches_atlas(n: usize) {
    let mut expected = BTreeMap::new();
    quartic::visit(n, |graph| {
        if graph.components() != 1 {
            return;
        }
        let pairs = (0..n).flat_map(|i| (i..n).map(move |j| (i, j)));
        let mut edges = Vec::new();
        for (pair, copies) in pairs.zip(graph.triangle()) {
            edges.extend((0..copies).map(|_| pair));
        }
        if edges.iter().any(|(a, b)| a == b) || n < 3 {
            return;
        }
        if (0..1 << (n - 1)).all(|side| !thin(n, &edges, side)) {
            assert_eq!(small_cut(n, &edges), Ok(None));
            expected.insert(edges, graph.vertex_order());
        } else {
            let side = small_cut(n, &edges).unwrap().unwrap();
            assert!(thin(n, &edges, mask(&side)));
        }
    })
    .unwrap();
    assert_eq!(census(n), expected);
}

#[test]
fn matches_quartic_atlas() {
    for n in 3..=8 {
        matches_atlas(n);
    }
}

#[test]
#[ignore = "exhaustive cuts of 2.3 million multigraphs"]
fn matches_quartic_atlas_through_twelve_vertices() {
    for n in 9..=12 {
        matches_atlas(n);
    }
}

fn check_published(n: usize) {
    let t = Tally::new(n, Part::WHOLE, true).unwrap();
    let row = [
        t.connected,
        t.biconnected,
        t.four_edge_connected,
        t.graphs(),
        t.irreducible.unwrap(),
        t.decompletions.unwrap(),
    ];
    assert_eq!(row, PUBLISHED[n - 5]);
    assert_eq!(t.labelled(), LABELLED[n - 5]);
}

#[test]
fn matches_published_counts() {
    for n in 5..=12 {
        check_published(n);
    }
}

#[test]
#[ignore = "9.8 million graphs, use a release build"]
fn matches_published_counts_through_sixteen_vertices() {
    for n in 13..=16 {
        check_published(n);
    }
}

#[test]
fn exceptional_orders() {
    let graphs = census(3);
    let triangle = vec![(0, 1), (0, 1), (0, 2), (0, 2), (1, 2), (1, 2)];
    assert_eq!(graphs, BTreeMap::from([(triangle.clone(), 6)]));
    assert_eq!(label(3, &triangle), Ok((vec![0, 1, 2], 6)));
    assert_eq!(small_cut(3, &triangle), Ok(None));
    assert_eq!(decompletions(3, &triangle), Ok(vec![0]));
    assert_eq!(separating_triple(3, &triangle), Ok(None));
    let tally = Tally::new(3, Part::WHOLE, true).unwrap();
    assert_eq!((tally.graphs(), tally.labelled()), (1, 1));
    assert_eq!((tally.irreducible, tally.decompletions), (Some(1), Some(1)));
    assert!(census(4).is_empty());
}

#[test]
fn labels_do_not_depend_on_the_input() {
    let mut random = Random(1);
    for n in 5..=11 {
        for (edges, order) in census(n) {
            assert!(primitive::is_primitive(n, &edges));
            assert_eq!(label(n, &edges), Ok(((0..n).collect(), order)));
            let mut p: Vec<_> = (0..n).collect();
            random.shuffle(&mut p);
            let mut moved: Edges = edges.iter().map(|&(a, b)| (p[a], p[b])).collect();
            random.shuffle(&mut moved);
            for edge in &mut moved {
                if random.below(2) == 0 {
                    *edge = (edge.1, edge.0);
                }
            }
            let (position, found) = label(n, &moved).unwrap();
            assert_eq!(found, order);
            assert_eq!(rename(&moved, &position), edges);
            assert_eq!(position.iter().collect::<BTreeSet<_>>().len(), n);
            let orbits = decompletions(n, &moved).unwrap().len();
            assert_eq!(orbits, decompletions(n, &edges).unwrap().len());
        }
    }
}

fn circulant(n: usize, steps: [usize; 2]) -> Edges {
    let edges = steps
        .iter()
        .flat_map(|s| (0..n).map(move |i| (i, (i + s) % n)));
    edges.collect()
}

/// A cycle of independent pairs, each joined completely to the next.
fn necklace(length: usize) -> Edges {
    let n = 2 * length;
    let edges = (0..n).flat_map(|i| {
        let next = (i / 2 + 1) % length * 2;
        [(i, next), (i, next + 1)]
    });
    edges.collect()
}

/// Points and lines of the projective plane over three elements.
fn plane() -> Edges {
    let mut points = Vec::new();
    for x in 0..27usize {
        let p = [x / 9, x / 3 % 3, x % 3];
        if p.iter().find(|&&c| c != 0) == Some(&1) {
            points.push(p);
        }
    }
    let mut edges = Vec::new();
    for (i, p) in points.iter().enumerate() {
        for (j, l) in points.iter().enumerate() {
            if p.iter().zip(l).map(|(a, b)| a * b).sum::<usize>() % 3 == 0 {
                edges.push((i, 13 + j));
            }
        }
    }
    edges
}

#[test]
fn known_automorphism_groups() {
    let cube: Edges = (0..16)
        .flat_map(|v: usize| (0..4).map(move |i| (v, v ^ 1 << i)))
        .filter(|(a, b)| a < b)
        .collect();
    let cases = [
        // The squares of cycles, with a dihedral group for n > 6.
        (32, circulant(32, [1, 2]), 64),
        (5, circulant(5, [1, 2]), 120),
        (6, circulant(6, [1, 2]), 48),
        // K(4,4), the four-dimensional cube and a dihedral wreath product.
        (8, circulant(8, [1, 3]), 1152),
        (16, cube, 384),
        (20, necklace(10), 20 << 10),
        // Collineations and dualities, 5616 of each.
        (26, plane(), 11232),
    ];
    for (n, edges, expected) in cases {
        let (position, order) = label(n, &edges).unwrap();
        assert_eq!(order, expected);
        let canonical = rename(&edges, &position);
        assert_eq!(label(n, &canonical), Ok(((0..n).collect(), order)));
        assert_eq!(decompletions(n, &edges).unwrap(), [0]);
        assert_eq!(small_cut(n, &edges), Ok(None));
    }
}

/// Pair the 4n ends at random, avoiding loops.
fn random_graph(n: usize, random: &mut Random) -> Edges {
    loop {
        let mut ends: Vec<_> = (0..4 * n).map(|i| i / 4).collect();
        random.shuffle(&mut ends);
        let edges: Edges = ends.chunks(2).map(|p| (p[0], p[1])).collect();
        if edges.iter().all(|(a, b)| a != b) {
            return edges;
        }
    }
}

/// Join two graphs by exchanging the ends of one or two pairs of edges.
fn splice(n: usize, half: usize, swaps: usize, random: &mut Random) -> Edges {
    loop {
        let mut a = random_graph(half, random);
        let mut b = random_graph(n - half, random);
        for edge in &mut b {
            *edge = (edge.0 + half, edge.1 + half);
        }
        for (x, y) in a.iter_mut().zip(&mut b).take(swaps) {
            std::mem::swap(&mut x.1, &mut y.1);
        }
        a.extend(b);
        let distinct: BTreeSet<_> = a.iter().map(|&(a, b)| (a.min(b), a.max(b))).collect();
        if distinct.len() == a.len() {
            return a;
        }
    }
}

#[test]
fn cuts_match_the_definition() {
    let mut random = Random(7);
    let mut without = 0;
    for round in 0..600 {
        let n = 3 + round % 10;
        let edges = match round % 4 {
            0 | 1 => random_graph(n, &mut random),
            swaps if n >= 10 => splice(n, 5, swaps - 1, &mut random),
            _ => continue,
        };
        let expected = (0..1 << n).any(|side| thin(n, &edges, side));
        let found = small_cut(n, &edges).unwrap();
        assert_eq!(found.is_some(), expected, "{edges:?}");
        assert_eq!(primitive::is_primitive(n, &edges), !expected);
        if let Some(side) = found {
            assert!(thin(n, &edges, mask(&side)), "{edges:?}");
        } else {
            without += 1;
        }
    }
    assert!(without > 30, "{without}");
}

/// Two copies of K(3,4), with the vertices of degree three joined in pairs.
/// There is no triangle, and every edge between the copies crosses the cut.
#[test]
fn finds_cuts_without_triangles() {
    let mut edges = Vec::new();
    for i in 0..4 {
        edges.push((2 * i, 2 * i + 1));
        edges.extend((8..11).map(|hub| (2 * i, hub)));
        edges.extend((11..14).map(|hub| (2 * i + 1, hub)));
    }
    let mut random = Random(3);
    let mut p: Vec<_> = (0..14).collect();
    for _ in 0..100 {
        let moved = rename(&edges, &p);
        let side = small_cut(14, &moved).unwrap().unwrap();
        assert!(side.len() == 7 && thin(14, &moved, mask(&side)));
        random.shuffle(&mut p);
    }
}

/// Compare with all triples. Returns whether there is one.
fn check_triple(n: usize, edges: &[(usize, usize)]) -> bool {
    let brute = (0..1u32 << n)
        .filter(|gone| gone.count_ones() == 3)
        .any(|gone| !connected_without(n, edges, gone));
    let triple = separating_triple(n, edges).unwrap();
    assert_eq!(triple.is_some(), brute, "{edges:?}");
    if let Some(triple) = triple {
        assert!(!connected_without(n, edges, mask(&triple)));
    }
    brute
}

#[test]
fn triples_match_the_definition() {
    let mut random = Random(11);
    // Products are rare among primitive graphs, but small cuts are not among
    // spliced ones. Both kinds have every vertex in every position.
    let (mut products, mut spliced) = (0, 0);
    for n in 5..=10 {
        for edges in census(n).into_keys() {
            for _ in 0..3 {
                let mut p: Vec<_> = (0..n).collect();
                random.shuffle(&mut p);
                products += usize::from(check_triple(n, &rename(&edges, &p)));
            }
        }
    }
    for round in 0..300 {
        let edges = splice(10 + round % 3, 5, 1 + round % 2, &mut random);
        let n = 10 + round % 3;
        let mut p: Vec<_> = (0..n).collect();
        random.shuffle(&mut p);
        spliced += usize::from(check_triple(n, &rename(&edges, &p)));
    }
    assert!(products >= 36 && spliced > 100, "{products} {spliced}");
}

#[test]
fn parts_form_a_partition() {
    for n in [3, 5, 8, 9, 11] {
        let whole = census(n);
        let mut tally = Tally {
            vertices: n,
            irreducible: Some(0),
            decompletions: Some(0),
            ..Tally::default()
        };
        let mut union = BTreeMap::new();
        for index in 0..4 {
            let part = Part { index, count: 4 };
            visit_part(n, part, |edges, order| {
                assert_eq!(union.insert(edges.to_vec(), order), None);
            })
            .unwrap();
            tally.merge(&Tally::new(n, part, true).unwrap());
        }
        assert_eq!(union, whole);
        assert_eq!(tally, Tally::new(n, Part::WHOLE, true).unwrap());
    }
}

#[test]
fn rejects_other_input() {
    for n in [0, 2, MAX_VERTICES + 1] {
        assert_eq!(visit(n, |_, _| panic!()), Err(Error::Vertices(n)));
        assert_eq!(label(n, &[]), Err(Error::Vertices(n)));
    }
    let part = Part { index: 2, count: 2 };
    let error = Error::Part { index: 2, count: 2 };
    assert_eq!(visit_part(6, part, |_, _| panic!()), Err(error));
    let good = circulant(6, [1, 2]);
    let with = |i: usize, edge| {
        let mut edges = good.clone();
        edges[i] = edge;
        edges
    };
    assert_eq!(label(6, &with(3, (3, 6))), Err(Error::Endpoint(3)));
    assert_eq!(small_cut(6, &with(3, (3, 3))), Err(Error::Loop(3)));
    let missing = Error::Valence {
        vertex: 0,
        actual: 3,
    };
    assert_eq!(label(6, &good[1..]), Err(missing));
    // Two double edges meet in a necklace of two beads.
    let double = [
        (0, 1),
        (1, 0),
        (2, 3),
        (3, 2),
        (0, 2),
        (0, 3),
        (1, 2),
        (1, 3),
    ];
    assert_eq!(label(4, &double), Err(Error::Parallel(1)));
    assert_eq!(small_cut(4, &double), Ok(Some(vec![0, 1])));
    let mut two = circulant(5, [1, 2]);
    two.extend(circulant(5, [1, 2]).iter().map(|(a, b)| (a + 5, b + 5)));
    assert_eq!(label(10, &two), Err(Error::Disconnected));
    assert_eq!(small_cut(10, &two), Ok(Some((0..5).collect())));
}
