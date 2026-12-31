//! Check every lifted slot, label, factor and sign against the *other*
//! action compiler and its permutation group, including hidden labels.

use canonicalisation::answer::{Exhausted, Outcome};
use canonicalisation::group::{Permutation, StabilizerChain};
use canonicalisation::sparse::Graph;
use canonicalisation::tensor::{
    Declarations, Factor, Grade, Metric, Monomial, Name, Space, SparseError, TensorKind, symmetry,
};
use canonicalisation::{Generator, Sign};

fn point_map(g: &Generator) -> Permutation {
    let n = g.positions.len();
    let mut p = vec![0; n];
    for (to, &from) in g.positions.iter().enumerate() {
        p[from] = to;
    }
    p.extend(g.labels.iter().map(|&x| n + x));
    let s = p.len();
    p.extend(if g.negative { [s + 1, s] } else { [s, s + 1] });
    Permutation::new(p).unwrap()
}

fn check(space: &Space, monomial: &Monomial) -> Sign {
    let compiled = space.compile(monomial).unwrap();
    let a = space.canonicalise_sparse(monomial).unwrap();
    let b = space.canonicalise(monomial, 100_000).unwrap();
    let dense = space.canonicalise(a.monomial(), 100_000).unwrap();
    let rerun = space.canonicalise_sparse(a.monomial()).unwrap();
    assert_eq!(a.layout(), &compiled.layout);
    assert_eq!(a.monomial(), rerun.monomial());
    assert_eq!(dense.monomial(), b.monomial());
    assert_eq!(a.group_order(), b.group_order());
    assert_eq!(a.stabiliser_order(), &b.stabiliser_order());
    assert_eq!(a.sign() == Sign::Zero, b.sign() == Sign::Zero);
    if b.sign() != Sign::Zero {
        assert_eq!(rerun.sign(), Sign::Positive);
        assert_eq!(a.sign() == Sign::Negative, b.sign() != dense.sign());
    }
    let n = compiled.word.len() + compiled.label_count + 2;
    let group = StabilizerChain::build(
        n,
        &compiled
            .generators
            .iter()
            .map(point_map)
            .collect::<Vec<_>>(),
    )
    .unwrap();
    let verify = |g: &Generator, expected: &[usize]| {
        assert!(group.contains(&point_map(g)));
        assert!(
            g.positions
                .iter()
                .map(|&s| g.labels[compiled.word[s]])
                .eq(expected.iter().copied())
        );
    };
    verify(&a.transport_generator(), a.word());
    verify(&a.transport_to(&rerun).unwrap(), a.word());
    let mut generators = Vec::new();
    for (i, &negative) in a.generator_signs().iter().enumerate() {
        let g = a.symmetry_generator(i).unwrap();
        assert_eq!(negative, g.negative);
        verify(&g, &compiled.word);
        generators.push(point_map(&g));
    }
    assert!(a.symmetry_generator(generators.len()).is_none());
    let subgroup = StabilizerChain::build(n, &generators).unwrap();
    assert_eq!(subgroup.order_decimal(), b.stabiliser_order().to_string());

    let Outcome::Answer(covered) = space
        .canonicalise_sparse_covered(monomial, 100_000)
        .unwrap()
    else {
        panic!("small incidence graph exhausted the budget");
    };
    assert_eq!(covered.layout(), &compiled.layout);
    verify(covered.transport(), covered.word());
    let generators: Vec<_> = covered
        .stabiliser()
        .iter()
        .map(|g| {
            verify(g, &compiled.word);
            assert!(subgroup.contains(&point_map(g)));
            point_map(g)
        })
        .collect();
    let checked = StabilizerChain::build(n, &generators).unwrap();
    assert_eq!(checked.order_decimal(), subgroup.order_decimal());
    assert_eq!(covered.stabiliser_order(), a.stabiliser_order());
    let via = space.canonicalise(covered.monomial(), 100_000).unwrap();
    assert_eq!(via.monomial(), b.monomial());
    assert_eq!(covered.sign() == Sign::Zero, b.sign() == Sign::Zero);
    if b.sign() != Sign::Zero {
        assert_eq!(covered.sign() == Sign::Negative, b.sign() != via.sign());
    }
    let Outcome::Answer(again) = space
        .canonicalise_sparse_covered(covered.monomial(), 100_000)
        .unwrap()
    else {
        panic!("covered output exhausted the budget");
    };
    assert_eq!(again.monomial(), covered.monomial());
    assert_ne!(again.sign(), Sign::Negative);
    if compiled.word.len() <= 8 {
        // Enumerate signed states from both ends of the proposed route.
        // The layout sign is external to this action.
        let bfs = |word| {
            canonicalisation::canonicalise(
                word,
                compiled.label_count,
                &compiled.generators,
                100_000,
            )
            .unwrap()
        };
        let x = bfs(&compiled.word);
        let y = bfs(covered.word());
        assert_eq!(x.word(), y.word());
        assert_eq!(x.sign() == Sign::Zero, covered.sign() == Sign::Zero);
        if x.sign() != Sign::Zero {
            assert_eq!(covered.transport().negative, x.sign() != y.sign());
        }
    }
    a.sign()
}

#[test]
fn graph_to_tensor_and_back() {
    for (n, edges, zero) in [
        (
            4,
            vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
            false,
        ),
        (
            6,
            (0..3).flat_map(|i| (3..6).map(move |j| (i, j))).collect(),
            true,
        ),
        (5, vec![(0, 2), (1, 2), (1, 3), (1, 4)], true),
    ] {
        let g = Graph::new(vec![5; n], &edges).unwrap();
        for alternating in [false, true] {
            let (_, d) = g.tensor(alternating);
            let space = Space::new(d.declarations).unwrap();
            let sign = check(&space, &d.monomial);
            assert_eq!(sign == Sign::Zero, alternating && zero);
            let a = space.canonicalise_sparse(&d.monomial).unwrap();
            assert_eq!(a.graph().len(), n);
            assert_eq!(&g.canonicalise().order, a.stabiliser_order());
            let mut moved = d.monomial.clone();
            moved
                .factors
                .iter_mut()
                .find(|f| f.labels.len() >= 2)
                .unwrap()
                .labels
                .swap(0, 1);
            moved.factors.reverse();
            let b = space.canonicalise_sparse(&moved).unwrap();
            assert_eq!(a.monomial(), b.monomial());
            assert_eq!(sign != b.sign(), alternating && !zero);
            let route = a.transport_to(&b).unwrap();
            let source = space.compile(&d.monomial).unwrap();
            let target = space.compile(&moved).unwrap();
            assert!(
                route
                    .positions
                    .iter()
                    .map(|&i| route.labels[source.word[i]])
                    .eq(target.word)
            );
        }
    }
}

fn kind(ty: usize, rank: usize, neg: bool, odd: bool) -> TensorKind {
    TensorKind::new(
        vec![ty; rank],
        if neg {
            symmetry::antisymmetric(rank)
        } else {
            symmetry::symmetric(rank)
        },
        if odd { Grade::Odd } else { Grade::Even },
    )
}

#[test]
fn flags_cover_multiple_edges_loops_names_grades_and_polarities() {
    for metric in [Metric::Symmetric, Metric::Antisymmetric, Metric::None] {
        for mask in 0..16 {
            let d = Declarations {
                types: vec![metric, Metric::Antisymmetric],
                kinds: vec![
                    kind(0, 3, mask & 1 != 0, mask & 2 != 0),
                    kind(1, 2, mask & 4 != 0, true),
                    kind(0, 1, false, true).ordered(),
                    kind(0, 0, false, true),
                ],
                names: vec![
                    Name {
                        index_type: 0,
                        component: true,
                    },
                    Name {
                        index_type: 0,
                        component: false,
                    },
                ],
            };
            let space = Space::new(d).unwrap();
            let row = |kind, labels| Factor { kind, labels };
            let mut factors = vec![
                row(1, vec![7, 6]),
                row(0, vec![4, 2, 0]),
                row(2, vec![1]),
                row(0, vec![3, 0, 5]),
                row(3, vec![]),
                row(2, vec![0]),
            ];
            if mask & 8 != 0 {
                factors[1].labels = vec![2, 3, 5];
                factors[3].labels = vec![4, 0, 0];
            }
            check(
                &space,
                &Monomial {
                    pairs: vec![2, 1],
                    factors,
                },
            );
        }
    }
}

#[test]
fn rank_two_loops_directed_edges_and_pure_sign() {
    for metric in [Metric::Symmetric, Metric::Antisymmetric, Metric::None] {
        for mask in 0..8 {
            let mut k = kind(0, 2, mask & 1 != 0, mask & 2 != 0);
            if mask & 4 != 0 {
                let mut m = k.moves[0].clone();
                m.negative = !m.negative;
                k.moves.push(m);
            }
            let d = Declarations {
                types: vec![metric],
                kinds: vec![k],
                names: vec![],
            };
            let space = Space::new(d).unwrap();
            for w in [[1, 0, 3, 2], [0, 2, 1, 3], [2, 1, 3, 0]] {
                let monomial = Monomial {
                    pairs: vec![2],
                    factors: w
                        .chunks(2)
                        .map(|row| Factor {
                            kind: 0,
                            labels: row.to_vec(),
                        })
                        .collect(),
                };
                check(&space, &monomial);
            }
        }
    }
}

#[test]
fn mixed_characters_and_nonexchangeable_positions() {
    let graph = Graph::new(
        vec![1, 0, 0, 1],
        &[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
    )
    .unwrap();
    for mask in 0..16 {
        let (_, mut d) = graph.tensor(false);
        d.declarations.kinds[0] = kind(0, 3, true, mask & 1 != 0);
        d.declarations.kinds[1] = kind(0, 3, false, mask & 2 != 0);
        d.declarations.kinds[0].ordered = mask & 4 != 0;
        if mask & 8 != 0 {
            d.declarations.types[0] = Metric::Antisymmetric;
        }
        let space = Space::new(d.declarations).unwrap();
        check(&space, &d.monomial);
    }
}

#[test]
fn improper_subgroups_and_bad_products_fail_closed() {
    let d = Declarations {
        types: vec![Metric::Symmetric],
        kinds: vec![TensorKind::new(
            vec![0; 4],
            symmetry::riemann(),
            Grade::Even,
        )],
        names: vec![],
    };
    let space = Space::new(d).unwrap();
    let mut m = Monomial {
        pairs: vec![2],
        factors: vec![Factor {
            kind: 0,
            labels: vec![0, 1, 2, 3],
        }],
    };
    assert!(matches!(
        space.canonicalise_sparse(&m),
        Err(SparseError::Restricted(0))
    ));
    assert!(matches!(
        space.canonicalise_sparse_covered(&m, 100),
        Err(SparseError::Restricted(0))
    ));
    m.factors[0].labels[0] = 1;
    assert!(matches!(
        space.canonicalise_sparse(&m),
        Err(SparseError::Tensor(_))
    ));
    assert!(matches!(
        space.canonicalise_sparse_covered(&m, 100),
        Err(SparseError::Tensor(_))
    ));
}

#[test]
fn coverage_keeps_hidden_odd_occurrences_and_distinguishes_exhaustion() {
    let space = Space::new(Declarations {
        kinds: vec![kind(0, 0, false, true)],
        ..Declarations::default()
    })
    .unwrap();
    let mut m = Monomial::default();
    assert_eq!(check(&space, &m), Sign::Positive);
    m.factors = vec![
        Factor {
            kind: 0,
            labels: vec![]
        };
        2
    ];
    assert_eq!(check(&space, &m), Sign::Zero);
    assert!(matches!(
        space.canonicalise_sparse_covered(&m, 1),
        Ok(Outcome::Inconclusive(Exhausted::Nodes { limit: 1 }))
    ));
    // Even without slots, the dense action includes every occurrence label.
    m.factors.resize(8193, m.factors[0].clone());
    assert!(matches!(
        space.canonicalise_sparse_covered(&m, 1),
        Err(SparseError::Tensor(
            canonicalisation::tensor::TensorError::TooLarge
        ))
    ));
}
