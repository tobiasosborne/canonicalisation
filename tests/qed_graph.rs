use std::collections::{BTreeMap, BTreeSet};

use canonicalisation::qed::{
    Canonical, CertificateError, Class, Edge, Filter, Graph, GraphError, Process, canonicalise,
};

fn graph(incoming: &[usize], next: &[usize], photon: &[usize]) -> Graph {
    Graph {
        incoming: incoming.to_vec(),
        next: next.to_vec(),
        photon: photon.to_vec(),
    }
}

/// Calls `visit` with every ordering of `items`.
fn permute(items: &mut [usize], at: usize, visit: &mut impl FnMut(&[usize])) {
    if at == items.len() {
        return visit(items);
    }
    for i in at..items.len() {
        items.swap(at, i);
        permute(items, at + 1, visit);
        items.swap(at, i);
    }
}

fn permutations(n: usize) -> Vec<Vec<usize>> {
    let mut result = Vec::new();
    permute(&mut (0..n).collect::<Vec<_>>(), 0, &mut |p| {
        result.push(p.to_vec())
    });
    result
}

/// Every symmetric table on `n` vertices with exactly `external` labelled legs.
fn photon_tables(n: usize, external: usize) -> Vec<Vec<usize>> {
    fn extend(
        table: &mut Vec<usize>,
        labels: &mut Vec<usize>,
        pairs: usize,
        result: &mut Vec<Vec<usize>>,
    ) {
        let n = table.len();
        let Some(v) = table.iter().position(|&w| w == usize::MAX) else {
            return result.push(table.clone());
        };
        for i in 0..labels.len() {
            let label = labels.remove(i);
            table[v] = n + label;
            extend(table, labels, pairs, result);
            labels.insert(i, label);
        }
        if pairs > 0 {
            for w in v + 1..n {
                if table[w] == usize::MAX {
                    (table[v], table[w]) = (w, v);
                    extend(table, labels, pairs - 1, result);
                    table[w] = usize::MAX;
                }
            }
        }
        table[v] = usize::MAX;
    }
    let mut result = Vec::new();
    if external <= n && (n - external) % 2 == 0 {
        extend(
            &mut vec![usize::MAX; n],
            &mut (0..external).collect(),
            (n - external) / 2,
            &mut result,
        );
    }
    result
}

/// A diagram as a sorted set of typed links, built without reference to the
/// crate's own relabelling. Negative numbers are external labels.
type Links = Vec<(char, i64, i64)>;

fn links(graph: &Graph, image: &[usize]) -> Links {
    let n = image.len();
    let end = |x: usize| {
        if x < n {
            image[x] as i64
        } else {
            n as i64 - x as i64 - 1
        }
    };
    let mut links = Vec::new();
    for (i, &v) in graph.incoming.iter().enumerate() {
        links.push(('i', i as i64, end(v)));
    }
    for v in 0..n {
        links.push(('f', end(v), end(graph.next[v])));
        let (a, b) = (end(v), end(graph.photon[v]));
        // An internal photon is seen from both of its ends.
        links.push(('p', a.min(b), a.max(b)));
    }
    links.sort_unstable();
    links.dedup();
    links
}

/// Transitive closure of the internal links.
fn connected(n: usize, links: &[(char, i64, i64)]) -> bool {
    let mut reach = vec![vec![false; n]; n];
    for &(kind, a, b) in links {
        if kind != 'i' && a >= 0 && b >= 0 {
            reach[a as usize][b as usize] = true;
            reach[b as usize][a as usize] = true;
        }
    }
    for k in 0..n {
        let through = reach[k].clone();
        for row in reach.iter_mut().filter(|row| row[k]) {
            for (known, &new) in row.iter_mut().zip(&through) {
                *known |= new;
            }
        }
    }
    (0..n).all(|i| (0..n).all(|j| i == j || reach[i][j]))
}

/// Cut every internal link in turn.
fn irreducible(n: usize, links: &Links) -> bool {
    (0..links.len())
        .filter(|&i| links[i].0 != 'i' && links[i].1 >= 0 && links[i].2 >= 0)
        .all(|i| {
            let mut rest = links.clone();
            rest.remove(i);
            connected(n, &rest)
        })
}

/// Reorder anticommuting fields into contracted pairs. The word starts with
/// `ψ_j ψ̄_j` for each pair of external labels, then has `ψ̄_v ψ_v` for each
/// vertex. Every propagator becomes a pair `ψ ψ̄`.
fn wick_negative(graph: &Graph) -> bool {
    let (n, f) = (graph.next.len(), graph.incoming.len());
    let field = |target: usize| {
        if target < n {
            2 * (f + target) + 1
        } else {
            2 * (target - n)
        }
    };
    let mut word = Vec::new();
    for (i, &target) in graph.incoming.iter().enumerate() {
        word.extend([field(target), 2 * i + 1]);
    }
    for (v, &target) in graph.next.iter().enumerate() {
        word.extend([field(target), 2 * (f + v)]);
    }
    let mut odd = false;
    for i in 0..word.len() {
        for j in 0..i {
            odd ^= word[j] > word[i];
        }
    }
    odd
}

#[test]
fn agrees_with_every_renumbering_of_small_diagrams() {
    // (vertices, fermion lines, external photons)
    let mut sizes = vec![(5, 0, 1)];
    for n in 1..=4 {
        for f in 0..=2 {
            sizes.extend((0..=n).map(|p| (n, f, p)));
        }
    }
    for (n, f, p) in sizes {
        let mut inputs = 0;
        let all = permutations(n);
        let mut forward: BTreeMap<Links, Graph> = BTreeMap::new();
        let mut representatives = BTreeSet::new();
        let photons = photon_tables(n, p);
        permute(&mut (0..n + f).collect::<Vec<_>>(), 0, &mut |targets| {
            if targets[..f].iter().any(|&v| v >= n) {
                return;
            }
            for photon in &photons {
                inputs += 1;
                let graph = graph(&targets[..f], &targets[f..], photon);
                let input = links(&graph, &all[0]);
                if !connected(n, &input) {
                    assert!(matches!(
                        canonicalise(&graph),
                        Err(GraphError::Disconnected { .. })
                    ));
                    continue;
                }
                let result = canonicalise(&graph).unwrap();
                result.verify(&graph).unwrap();

                let images: Vec<Links> = all.iter().map(|p| links(&graph, p)).collect();
                let order = images.iter().filter(|&x| *x == input).count();
                assert_eq!(result.order, order, "{graph:?}");
                assert!(f + p == 0 || order == 1);
                assert_eq!(links(&graph, &result.image), links(&result.graph, &all[0]));

                // Classes of the oracle and canonical diagrams are in bijection.
                let least = images.into_iter().min().unwrap();
                match forward.get(&least) {
                    Some(known) => assert_eq!(known, &result.graph),
                    None => {
                        assert!(representatives.insert(result.graph.clone()));
                        forward.insert(least, result.graph.clone());
                    }
                }

                assert_eq!(result.class.negative, wick_negative(&graph), "{graph:?}");
                assert_eq!(result.class.one_pi, irreducible(n, &input), "{graph:?}");
                assert_eq!(graph.classify().unwrap(), result.class);

                // The least input vertex among the optimal roots becomes zero.
                let root = (0..n).find(|&v| result.orbit.contains(&result.image[v]));
                assert_eq!(result.image[root.unwrap()], 0);
            }
        });

        // Choose the first vertices, then the other fermion targets, then the
        // labelled photon legs and a matching of the remaining vertices.
        let factorial = |k: usize| (1..=k).product::<usize>();
        let expected = match (n.checked_sub(f), n.checked_sub(p)) {
            (Some(rest), Some(paired)) if paired % 2 == 0 => {
                let matchings = factorial(n) / factorial(paired / 2) / (1 << (paired / 2));
                factorial(n) / factorial(rest) * factorial(n) * matchings
            }
            _ => 0,
        };
        assert_eq!(inputs, expected);

        // The constructive generator finds each of these diagrams once.
        let internal = n.checked_sub(p).filter(|k| k % 2 == 0).map(|k| k / 2);
        if let Some(loops) = internal.and_then(|k| (k + 1).checked_sub(f)) {
            Process::new(f, p, loops)
                .visit(Filter::ALL, |diagram| {
                    let Canonical {
                        graph,
                        class,
                        order,
                        ..
                    } = canonicalise(diagram.graph).unwrap();
                    assert!(representatives.remove(&graph), "{graph:?}");
                    assert_eq!(diagram.order, order);
                    assert_eq!(diagram.negative, class.negative);
                    assert_eq!(diagram.one_pi, class.one_pi);
                })
                .unwrap();
        }
        assert!(representatives.is_empty(), "{representatives:?}");
    }
}

/// Every partition of `n` in nonincreasing order.
fn partitions(n: usize, most: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    (1..=n.min(most))
        .flat_map(|first| {
            partitions(n - first, first).into_iter().map(move |mut p| {
                p.insert(0, first);
                p
            })
        })
        .collect()
}

/// Closed fermion loops on consecutive vertices starting at `at`.
fn close_loops(next: &mut Vec<usize>, lengths: &[usize]) {
    for &length in lengths {
        let start = next.len();
        next.extend(start + 1..start + length);
        next.push(start);
    }
}

#[test]
fn reproduces_the_numbers_of_vertex_diagrams() {
    // The magnetic moment of the electron receives 1, 7, 72 and 891 diagrams
    // at one to four loops (arXiv:1704.06996). They are irreducible, and by
    // Furry's theorem no fermion loop has an odd number of vertices.
    let mut counts = Vec::new();
    for n in [3, 5, 7, 9] {
        let photons = photon_tables(n, 1);
        let mut found = BTreeSet::new();
        for open in 1..=n {
            for cycles in partitions(n - open, n) {
                let mut next: Vec<usize> = (1..open).collect();
                next.push(n);
                close_loops(&mut next, &cycles);
                for photon in &photons {
                    let graph = graph(&[0], &next, photon);
                    let Ok(result) = canonicalise(&graph) else {
                        continue;
                    };
                    let class = &result.class;
                    assert_eq!(class.loops, (n - 1) / 2);
                    if class.one_pi && class.cycles.iter().all(|length| length % 2 == 0) {
                        found.insert(result.graph);
                    }
                }
            }
        }
        counts.push(found.len());
    }
    assert_eq!(counts, [1, 7, 72, 891]);
}

#[test]
fn symmetry_factors_sum_to_the_connected_generating_function() {
    // All pairings give 1 + x + 3x² + 15x³ + ... and its logarithm has the
    // coefficients 1, 5/2, 37/3, 353/4. With signs each fermion determinant
    // has equal entries, so everything beyond a single vertex cancels.
    for (pairs, numerator) in [(1, 1), (2, 5), (3, 37), (4, 353)] {
        let n = 2 * pairs;
        let mut orders = BTreeMap::new();
        for cycles in partitions(n, n) {
            let mut next = Vec::new();
            close_loops(&mut next, &cycles);
            for photon in photon_tables(n, 0) {
                if let Ok(result) = canonicalise(&graph(&[], &next, &photon)) {
                    orders.insert(result.graph, (result.order, result.class.negative));
                }
            }
        }
        let common = 40_320 * pairs;
        let (mut total, mut signed) = (0, 0_i64);
        for (order, negative) in orders.into_values() {
            assert_eq!(common % order, 0);
            total += common / order;
            signed += (common / order) as i64 * if negative { -1 } else { 1 };
        }
        assert_eq!(total * pairs, numerator * common);
        assert_eq!(signed, 0);
    }
}

/// A linear congruential generator with an explicit seed.
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % bound as u64) as usize
    }

    fn permutation(&mut self, n: usize) -> Vec<usize> {
        let mut result: Vec<usize> = (0..n).collect();
        for i in (1..n).rev() {
            let j = self.below(i + 1);
            result.swap(i, j);
        }
        result
    }

    /// Uniform tables that satisfy the port conditions.
    fn graph(&mut self, n: usize, fermions: usize, photons: usize) -> Graph {
        let targets = loop {
            let targets = self.permutation(n + fermions);
            if targets[..fermions].iter().all(|&v| v < n) {
                break targets;
            }
        };
        let vertices = self.permutation(n);
        let (external, internal) = vertices.split_at(photons);
        let mut photon = vec![0; n];
        for (label, &v) in external.iter().enumerate() {
            photon[v] = n + label;
        }
        for pair in internal.chunks_exact(2) {
            (photon[pair[0]], photon[pair[1]]) = (pair[1], pair[0]);
        }
        graph(&targets[..fermions], &targets[fermions..], &photon)
    }
}

#[test]
fn renumbering_changes_only_the_witness() {
    let mut random = Random(0x5EED);
    let mut connected_inputs = 0;
    for trial in 0..400 {
        let n = 2 + random.below(40);
        let fermions = if trial % 2 == 0 {
            0
        } else {
            random.below(4).min(n)
        };
        let photons = n % 2 + 2 * if trial % 4 == 0 { 0 } else { random.below(2) };
        let graph = random.graph(n, fermions, photons.min(n));
        let Ok(result) = canonicalise(&graph) else {
            continue;
        };
        connected_inputs += 1;
        result.verify(&graph).unwrap();
        assert_eq!(result.class.negative, wick_negative(&graph));
        let ids: Vec<usize> = (0..n).collect();
        assert_eq!(result.class.one_pi, irreducible(n, &links(&graph, &ids)));

        let image = random.permutation(n);
        let other = graph.relabel(&image).unwrap();
        let moved = canonicalise(&other).unwrap();
        moved.verify(&other).unwrap();
        assert_eq!(moved.graph, result.graph);
        assert_eq!(moved.class, result.class);
        assert_eq!(moved.orbit, result.orbit);
        let map = result.transporter(&moved).unwrap();
        assert_eq!(graph.relabel(&map).unwrap(), other);
        if result.order == 1 {
            assert_eq!(map, image);
        }

        let again = canonicalise(&result.graph).unwrap();
        assert_eq!(again.graph, result.graph);
        assert_eq!(again.image, ids);
    }
    assert!(connected_inputs > 300, "{connected_inputs}");
}

#[test]
fn symmetric_vacuum_diagrams() {
    for m in 1..=12 {
        // One loop of 2m vertices with photons along all diameters.
        let mut next = Vec::new();
        close_loops(&mut next, &[2 * m]);
        let photon: Vec<usize> = (0..2 * m).map(|v| (v + m) % (2 * m)).collect();
        let wheel = canonicalise(&graph(&[], &next, &photon)).unwrap();
        assert_eq!(wheel.order, 2 * m);
        assert_eq!(wheel.orbit, (0..2 * m).collect::<Vec<_>>());

        // Two loops of m vertices, joined by photons that preserve or reverse
        // the relative orientation. Swapping the loops doubles the rotations.
        let mut next = Vec::new();
        close_loops(&mut next, &[m, m]);
        let parallel: Vec<usize> = (0..2 * m).map(|v| (v + m) % (2 * m)).collect();
        let mut reversed = vec![0; 2 * m];
        for v in 0..m {
            let w = m + (m - v) % m;
            (reversed[v], reversed[w]) = (w, v);
        }
        let ladders = [parallel, reversed].map(|p| canonicalise(&graph(&[], &next, &p)).unwrap());
        for ladder in &ladders {
            assert_eq!(ladder.order, 2 * m);
            assert!(!ladder.class.negative);
            assert_eq!(ladder.class.one_pi, m > 1);
            assert_eq!(ladder.symmetries().count(), 2 * m);
        }
        // They coincide up to two photons. Afterwards the arrows matter.
        assert_eq!(ladders[0].graph == ladders[1].graph, m <= 2);

        // The listed symmetries are distinct, fix the diagram and close.
        let all: BTreeSet<Vec<usize>> = wheel.symmetries().collect();
        assert_eq!(all.len(), wheel.order);
        for a in &all {
            assert_eq!(wheel.graph.relabel(a).unwrap(), wheel.graph);
            for b in &all {
                let product: Vec<usize> = a.iter().map(|&v| b[v]).collect();
                assert!(all.contains(&product));
            }
        }
    }
}

#[test]
fn familiar_diagrams() {
    let class = |g: &Graph| canonicalise(g).unwrap().class;

    // Electron self-energy, one loop.
    let energy = class(&graph(&[0], &[1, 2], &[1, 0]));
    assert_eq!(
        energy,
        Class {
            outgoing: vec![0],
            paths: vec![2],
            cycles: vec![],
            loops: 1,
            one_pi: true,
            negative: false,
        }
    );

    // Vacuum polarisation has one fermion loop.
    let polarisation = class(&graph(&[], &[1, 0], &[2, 3]));
    assert_eq!((polarisation.loops, polarisation.cycles), (1, vec![2]));
    assert!(polarisation.negative && polarisation.one_pi);

    // Two electrons exchange one photon. Swapping the final states costs a sign.
    let direct = graph(&[0, 1], &[2, 3], &[1, 0]);
    let exchange = graph(&[0, 1], &[3, 2], &[1, 0]);
    assert!(!class(&direct).negative && class(&exchange).negative);
    assert_eq!(class(&exchange).outgoing, [1, 0]);
    assert!(!class(&direct).one_pi);
    assert_eq!(
        direct.bridges().unwrap(),
        [Edge::Photon { left: 0, right: 1 }]
    );

    // A tadpole on an electron line hangs on a photon.
    let tadpole = graph(&[1], &[0, 2], &[1, 0]);
    assert_eq!(
        tadpole.edges().collect::<Vec<_>>(),
        [
            Edge::Fermion { from: 0, to: 0 },
            Edge::Photon { left: 0, right: 1 }
        ]
    );
    assert_eq!(tadpole.bridges().unwrap().len(), 1);
    let result = canonicalise(&tadpole).unwrap();
    assert_eq!(result.image, [1, 0]);
    assert_eq!(result.graph, graph(&[0], &[2, 1], &[1, 0]));
    assert!(result.class.negative);

    // Two self-energies in a row are joined by one electron propagator.
    let chain = graph(&[0], &[1, 2, 3, 4], &[1, 0, 3, 2]);
    assert_eq!(chain.bridges().unwrap(), [Edge::Fermion { from: 1, to: 2 }]);

    // A single vertex has nothing to cut.
    let vertex = class(&graph(&[0], &[1], &[1]));
    assert_eq!((vertex.loops, vertex.one_pi), (0, true));
}

#[test]
fn long_lines_and_many_roots() {
    // Nested photons on one electron line, then on a closed loop. Neither
    // search recurses along the diagram.
    let n = 40_000;
    let mut next: Vec<usize> = (1..=n).collect();
    let photon: Vec<usize> = (0..n).rev().collect();
    let open = canonicalise(&graph(&[0], &next, &photon)).unwrap();
    assert_eq!((open.order, open.class.loops), (1, n / 2));
    assert!(open.class.one_pi);

    // Consecutive pairs leave a bridge between every two bubbles.
    let pairs: Vec<usize> = (0..n).map(|v| v ^ 1).collect();
    let chain = graph(&[0], &next, &pairs);
    assert_eq!(chain.bridges().unwrap().len(), n / 2 - 1);

    let n = 600;
    next = (1..n).collect();
    next.push(0);
    let photon: Vec<usize> = (0..n).rev().collect();
    let closed = canonicalise(&graph(&[], &next, &photon)).unwrap();
    assert_eq!(closed.order, 2);
}

#[test]
fn malformed_diagrams_are_rejected() {
    let cases = [
        (graph(&[], &[], &[]), GraphError::Empty),
        (
            graph(&[0], &[], &[]),
            GraphError::Incoming {
                label: 0,
                target: 0,
            },
        ),
        (
            graph(&[], &[0], &[]),
            GraphError::Length { next: 1, photon: 0 },
        ),
        (
            graph(&[1], &[0], &[1]),
            GraphError::Incoming {
                label: 0,
                target: 1,
            },
        ),
        (
            graph(&[], &[1], &[1]),
            GraphError::Next {
                vertex: 0,
                target: 1,
            },
        ),
        (
            graph(&[], &[1, 1], &[1, 0]),
            GraphError::Arrival { target: 1 },
        ),
        (
            graph(&[0], &[1, 0], &[1, 0]),
            GraphError::Arrival { target: 0 },
        ),
        (
            graph(&[0, 0], &[1, 2], &[1, 0]),
            GraphError::Arrival { target: 0 },
        ),
        (
            graph(&[], &[0], &[0]),
            GraphError::Photon {
                vertex: 0,
                target: 0,
            },
        ),
        (
            graph(&[], &[1, 2, 0], &[1, 2, 0]),
            GraphError::Photon {
                vertex: 0,
                target: 1,
            },
        ),
        (
            graph(&[], &[1, 0], &[3, 3]),
            GraphError::PhotonLabel {
                vertex: 1,
                label: 1,
            },
        ),
        (
            graph(&[], &[0], &[2]),
            GraphError::PhotonLabel {
                vertex: 0,
                label: 1,
            },
        ),
        (
            graph(&[], &[0], &[usize::MAX]),
            GraphError::PhotonLabel {
                vertex: 0,
                label: usize::MAX - 1,
            },
        ),
        (
            graph(&[], &[0, 1], &[2, 3]),
            GraphError::Disconnected { vertex: 1 },
        ),
    ];
    for (graph, error) in cases {
        assert_eq!(graph.check(), Err(error.clone()), "{graph:?}");
        assert_eq!(canonicalise(&graph), Err(error.clone()));
        assert_eq!(graph.classify(), Err(error.clone()));
        assert_eq!(graph.bridges(), Err(error.clone()));
        assert!(!error.to_string().is_empty());
    }
    let graph = graph(&[], &[1, 0], &[1, 0]);
    for image in [&[0][..], &[0, 0], &[0, 2], &[0, 1, 2]] {
        assert_eq!(graph.relabel(image), Err(GraphError::Image));
    }
}

#[test]
fn altered_certificates_are_rejected() {
    // A loop of four with crossed photons. All four rotations are symmetries.
    let input = graph(&[], &[1, 2, 3, 0], &[2, 3, 0, 1]);
    let good = canonicalise(&input).unwrap();
    good.verify(&input).unwrap();
    let altered = |change: &dyn Fn(&mut Canonical)| {
        let mut bad = good.clone();
        change(&mut bad);
        bad.verify(&input).unwrap_err()
    };
    use CertificateError::{Class as WrongClass, NotLeast, Symmetry, Transport};
    // A genuine automorphism is a valid transport but can send the wrong root to zero.
    assert_eq!(
        altered(&|c| c.image.rotate_left(1)),
        CertificateError::EarlierRoot { root: 0 }
    );
    let mut broken = good.clone();
    broken.image[0] = usize::MAX;
    assert_eq!(broken.transporter(&good), None);
    assert_eq!(good.transporter(&broken), None);
    assert_eq!(altered(&|c| c.image.swap(0, 1)), Transport);
    assert_eq!(altered(&|c| c.image[0] = 1), Transport);
    assert_eq!(altered(&|c| c.graph.photon = vec![1, 0, 3, 2]), Transport);
    assert_eq!(altered(&|c| c.order = 2), Symmetry { root: 0 });
    assert_eq!(altered(&|c| c.orbit = vec![0, 1, 3]), Symmetry { root: 2 });
    assert_eq!(altered(&|c| c.orbit.push(4)), Symmetry { root: 0 });
    assert_eq!(altered(&|c| c.orbit.swap(1, 2)), Symmetry { root: 1 });
    assert_eq!(altered(&|c| c.class.negative = false), WrongClass);
    assert_eq!(altered(&|c| c.class.one_pi = false), WrongClass);
    assert_eq!(altered(&|c| c.class.cycles = vec![2, 2]), WrongClass);

    // Valid transports to diagrams that are not the chosen representative.
    let input = graph(&[], &[0, 2, 1, 3], &[1, 0, 3, 2]);
    let good = canonicalise(&input).unwrap();
    for image in permutations(4) {
        let moved = input.relabel(&image).unwrap();
        let bad = Canonical {
            graph: moved.clone(),
            image,
            ..good.clone()
        };
        match bad.verify(&input) {
            Ok(()) => assert_eq!(bad, good),
            Err(CertificateError::EarlierRoot { .. }) => {
                assert_eq!(moved, good.graph);
                assert_ne!(bad.image, good.image);
            }
            Err(error) => {
                assert_ne!(moved, good.graph);
                assert!(matches!(error, NotLeast { .. }), "{error}");
            }
        }
    }

    // The representative of a diagram with legs is a single numbering.
    let input = graph(&[1], &[0, 2], &[1, 0]);
    let good = canonicalise(&input).unwrap();
    let bad = Canonical {
        graph: input.clone(),
        image: vec![0, 1],
        ..good.clone()
    };
    assert_eq!(bad.verify(&input), Err(NotLeast { root: 1 }));

    // Results for different diagrams cannot be exchanged.
    let other = graph(&[0], &[1, 2], &[1, 0]);
    assert_eq!(good.verify(&other), Err(Transport));
    assert_eq!(good.transporter(&canonicalise(&other).unwrap()), None);
    assert_eq!(
        good.verify(&graph(&[], &[], &[])),
        Err(CertificateError::Input(GraphError::Empty))
    );
}

#[test]
fn arrow_reversal_requires_a_transport_preserving_the_attachments() {
    let directed = |photon: &[usize]| {
        [[1, 2, 0], [2, 0, 1]].map(|next| canonicalise(&graph(&[], &next, photon)).unwrap())
    };
    // Three pinned photons forbid any nontrivial relabelling.
    let [a, b] = directed(&[3, 4, 5]);
    assert_eq!(a.transporter(&b), None);
    // The pinned vertex stays put and the ends of the chord can swap.
    let [a, b] = directed(&[3, 2, 1]);
    assert_eq!(a.transporter(&b), Some(vec![0, 2, 1]));
    assert_eq!(a.order, 1);
}
