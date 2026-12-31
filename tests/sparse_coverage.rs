//! Independent permutation and subgroup oracles for the covered convention.

use canonicalisation::answer::{self, Convention, OrderEvidence, Outcome, Subject, Support};
use canonicalisation::order::Order;
use canonicalisation::sparse::{Exhausted, Graph};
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

fn next(s: &mut u64) -> usize {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s as usize
}

// Enumerate pushforwards, comparing colours and an unordered edge set.
// The oracle minimum uses yet another order to identify isomorphism types.
fn exhaustive(g: &Graph, seed: &mut u64) -> (Graph, Graph) {
    let a = g.canonicalise_covered(10_000).unwrap();
    let lab = a.labelling();
    assert!(lab.check_witnesses(g, a.representative()));
    assert_eq!(lab.order, g.canonicalise().order);
    assert!(a.representative().colours().is_sorted());
    let mut group = HashSet::new();
    let mut permutation: Vec<_> = (0..g.len()).collect();
    let mut queue = vec![permutation.clone()];
    while let Some(p) = queue.pop() {
        if group.insert(p.clone()) {
            for q in &lab.generators {
                queue.push(p.iter().map(|&i| q[i]).collect());
            }
        }
    }
    assert_eq!(lab.order.to_u128(), Some(group.len() as u128));
    let input: HashSet<_> = g.edges().collect();
    let mut min: Option<Graph> = None;
    permutations(&mut permutation, 0, &mut |p| {
        let edges: Vec<_> = input
            .iter()
            .map(|&(i, j)| (p[i].min(p[j]), p[i].max(p[j])))
            .collect();
        let mut colours = vec![0; g.len()];
        for (i, &v) in p.iter().enumerate() {
            colours[v] = g.colours()[i];
        }
        let auto = colours == g.colours() && edges.iter().all(|e| input.contains(e));
        assert_eq!(group.contains(p), auto, "{g:?}, map {p:?}");
        if colours.is_sorted() {
            let h = Graph::new(colours, &edges).unwrap();
            if min.as_ref().is_none_or(|old| &h < old) {
                min = Some(h);
            }
        }
    });
    for i in 1..g.len() {
        permutation.swap(i, next(seed) % (i + 1));
    }
    let h = g.relabel(&permutation).unwrap();
    let moved = h.canonicalise_covered(10_000).unwrap();
    assert_eq!(moved.representative(), a.representative());
    assert_eq!(moved.labelling().order, lab.order);
    assert!(
        moved
            .labelling()
            .check_witnesses(&h, moved.representative())
    );
    (min.unwrap(), a.representative().clone())
}

#[test]
fn all_graphs_through_five_and_seeded_coloured_samples() {
    let mut seed = 0xee02_f69b_3d18_5a31;
    let mut classes = BTreeMap::new();
    for n in 0..=7 {
        let pairs: Vec<_> = (0..n).flat_map(|i| (0..i).map(move |j| (j, i))).collect();
        let count = if n <= 5 { 1 << pairs.len() } else { 12 };
        for index in 0..count {
            let mask = if n <= 5 { index } else { next(&mut seed) };
            let edges: Vec<_> = pairs
                .iter()
                .copied()
                .enumerate()
                .filter_map(|(j, e)| (mask >> j & 1 == 1).then_some(e))
                .collect();
            let colours = (0..n)
                .map(|_| {
                    if n <= 5 {
                        0
                    } else {
                        (next(&mut seed) % 3) * (usize::MAX / 2)
                    }
                })
                .collect();
            let g = Graph::new(colours, &edges).unwrap();
            let (minimum, representative) = exhaustive(&g, &mut seed);
            assert_eq!(
                classes
                    .entry(minimum)
                    .or_insert_with(|| representative.clone()),
                &representative
            );
        }
    }
}

#[test]
fn coverage_is_separate_from_witness_evidence() {
    let g = Graph::new(vec![0; 3], &[(0, 1), (0, 2)]).unwrap();
    assert!(matches!(
        answer::covered(&g, 1),
        Outcome::Inconclusive(answer::Exhausted::Nodes { limit: 1 })
    ));
    let Outcome::Answer(proof) = answer::covered(&g, 2) else {
        panic!("the fork takes two nodes")
    };
    assert_eq!(proof.canon().convention(), Convention::SparseCoverage);
    assert_eq!(proof.canon().evidence().order(), OrderEvidence::Produced);
    let view = proof.check_witnesses(&g).unwrap();
    assert_eq!(view.convention(), Convention::SparseCoverage);
    assert_eq!(view.evidence().checked_against(), Some(Subject::Sparse(&g)));
    assert_eq!(view.evidence().order(), OrderEvidence::LowerBound);
    assert_eq!(view.evidence().reachability(), Support::Checked);
    assert_eq!(view.evidence().fixers(), Support::Checked);
    assert_eq!(view.evidence().canonicality(), Support::Produced);
    assert_eq!(view.evidence().completeness(), Support::Produced);
    let moved = g.relabel(&[1, 0, 2]).unwrap();
    assert!(proof.check_witnesses(&moved).is_none());
}

#[test]
fn tiny_file_and_exact_budget_boundary() {
    let g = Graph::new(vec![0; 3], &[(0, 1), (0, 2)]).unwrap();
    let a = g.canonicalise_covered(2).unwrap();
    assert_eq!((a.nodes(), a.proof_nodes(), a.copies()), (2, 2, 1));
    let mut data = Vec::new();
    a.write(&mut data).unwrap();
    assert_eq!(
        String::from_utf8(data).unwrap(),
        "\
sparse-cover-v1
order 2
image 3 2 0 1
colours 0 0 0
row 1 2
row 1 2
row 2 0 1
trace 4 1 0 1 0
generators 1
gen 0 2 1
nodes 2
split 2 visit 1 copy 2 1 0
leaf
"
    );
    for nodes in 0..a.nodes() {
        assert_eq!(
            g.canonicalise_covered(nodes).unwrap_err(),
            Exhausted { nodes }
        );
    }
    let empty = Graph::new(vec![], &[]).unwrap();
    assert_eq!(
        empty.canonicalise_covered(0).unwrap_err(),
        Exhausted { nodes: 0 }
    );
    assert_eq!(
        empty.canonicalise_covered(1).unwrap().labelling().order,
        Order::one()
    );
}

#[test]
fn symmetry_reuses_whole_branches_and_counts_discarded_nodes() {
    let n = 48;
    let g = Graph::new(vec![7; n], &[]).unwrap();
    let a = g.canonicalise_covered(n).unwrap();
    assert_eq!(a.labelling().order, (1..=n).product::<Order>());
    assert_eq!(a.labelling().generators.len(), n - 1);
    assert_eq!(a.proof_nodes(), n);
    assert_eq!(a.copies(), n * (n - 1) / 2);
    let edges: Vec<_> = (0..n).map(|v| (v, (v + 1) % n)).collect();
    let cycle = Graph::new(vec![0; n], &edges).unwrap();
    let c = cycle.canonicalise_covered(10).unwrap();
    assert_eq!(c.labelling().order, Order::from((2 * n) as u64));
    assert_eq!(c.proof_nodes(), 3);
    assert!(c.nodes() > c.proof_nodes());
    assert_eq!(c.copies(), n);
    assert!(cycle.canonicalise_covered(c.nodes() - 1).is_err());
    assert!(cycle.canonicalise_covered(c.nodes()).is_ok());
}

#[test]
fn repeated_components_and_regular_graphs() {
    let pairs = Graph::new(
        vec![0; 24],
        &(0..12).map(|i| (2 * i, 2 * i + 1)).collect::<Vec<_>>(),
    )
    .unwrap();
    let a = pairs.canonicalise_covered(400).unwrap();
    assert_eq!(
        a.labelling().order,
        (1..=12).map(|i| 2 * i).product::<Order>()
    );
    let edges: Vec<_> = (0..16)
        .flat_map(|i| (0..i).map(move |j| (j, i)))
        .filter(|&(u, v)| u % 4 == v % 4 || u / 4 == v / 4)
        .collect();
    let rook = Graph::new(vec![0; 16], &edges).unwrap();
    let a = rook.canonicalise_covered(1_000).unwrap();
    assert_eq!(a.labelling().order.to_u128(), Some(1152));
    assert!(a.labelling().check_witnesses(&rook, a.representative()));
}
