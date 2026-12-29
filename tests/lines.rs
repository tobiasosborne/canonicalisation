//! Different ways of computing the same coefficient spaces.
use canonicalisation::lines::{Certificate, Error, Node, Phase, Relation as Edge, System};
use canonicalisation::{Generator, Sign, coset, quartic};

const ZERO: Phase = Phase::ZERO;
const HALF: Phase = Phase::HALF;

fn turns(n: u64, d: u64) -> Phase {
    Phase::new(n, d).unwrap()
}

fn round_trip(sys: &System) -> canonicalisation::lines::Solution {
    let claim = sys.solve().unwrap();
    let copy = System::parse(&sys.encode(), sys.variables()).unwrap();
    let evidence = Certificate::parse(&claim.certificate().encode()).unwrap();
    assert_eq!(&copy, sys);
    assert_eq!(copy.replay(evidence).unwrap().as_ref(), Some(&claim));
    claim
}

#[test]
fn empty_parallel_isolated_and_reverse() {
    assert_eq!(round_trip(&System::new(0, vec![]).unwrap()).dimension(), 0);
    let s = System::new(
        7,
        vec![
            Edge::new(2, 0, turns(1, 3)),
            Edge::new(2, 1, HALF),
            Edge::new(0, 1, turns(1, 6)),
            Edge::new(1, 0, turns(5, 6)),
            Edge::new(3, 5, ZERO),
            Edge::new(3, 5, HALF),
            Edge::new(4, 4, ZERO),
        ],
    )
    .unwrap();
    let result = round_trip(&s);
    assert_eq!(result.roots(), &[0, 4, 6]);
    for (i, phase) in [ZERO, turns(1, 6), turns(2, 3)].into_iter().enumerate() {
        assert_eq!(result.coordinate(i), Ok(Some((0, phase))));
    }
    assert_eq!(result.coordinate(4), Ok(Some((1, ZERO))));
    assert_eq!(result.coordinate(5), Ok(None));
    assert_eq!(result.coordinate(6), Ok(Some((2, ZERO))));
    assert_eq!(result.coordinate(7), Err(Error::Index(7)));
    assert_eq!(result.obstructions().collect::<Vec<_>>(), vec![(3, 5)]);
    let mut other = result.certificate().clone();
    // A longer valid route, using the reverse of a parallel equation.
    other.nodes[1].depth = 2;
    other.nodes[1].witness = Some(1);
    assert!(s.verify(&other));
    other.nodes[1].depth = 1;
    other.nodes[1].witness = Some(3);
    assert!(s.verify(&other));
}

#[test]
fn exhaustive_sign_equations_match_all_ternary_assignments() {
    // All directed graphs on three named vertices, loops included.
    // 0, 1 and -1 are the values in F₃. Verify the solution set, not just its dimension.
    for mut graph in 0..3_usize.pow(9) {
        let mut edges = Vec::new();
        for j in 0..9 {
            match graph % 3 {
                1 => edges.push(Edge::new(j / 3, j % 3, ZERO)),
                2 => edges.push(Edge::new(j / 3, j % 3, HALF)),
                _ => (),
            }
            graph /= 3;
        }
        let sys = System::new(3, edges).unwrap();
        let solution = sys.solve().unwrap();
        assert!(sys.verify(solution.certificate()));
        let mut count = 0;
        for assignment in 0..27 {
            let at = |i: usize| (assignment / [1, 3, 9][i]) % 3;
            let with_sign = |i, p| if p == HALF { (3 - at(i)) % 3 } else { at(i) };
            let actual = sys
                .relations()
                .iter()
                .all(|e| at(e.to) == with_sign(e.from, e.phase));
            let claimed = (0..3).all(|i| match solution.coordinate(i).unwrap() {
                None => at(i) == 0,
                Some((j, p)) => at(i) == with_sign(solution.roots()[j], p),
            });
            assert_eq!(actual, claimed);
            count += usize::from(actual);
        }
        assert_eq!(count, 3_usize.pow(solution.dimension() as u32));
    }
}

#[test]
fn rejects_fake_cancellation_and_unrooted_paths() {
    let s = System::new(
        5,
        vec![
            Edge::new(0, 1, HALF),
            Edge::new(1, 2, HALF),
            Edge::new(2, 0, ZERO),
            Edge::new(3, 4, HALF),
            Edge::new(4, 4, HALF),
        ],
    )
    .unwrap();
    let proof = round_trip(&s).certificate().clone();
    for (i, change) in [
        (
            0,
            Node {
                phase: HALF,
                ..proof.nodes[0]
            },
        ),
        (
            0,
            Node {
                witness: Some(2),
                ..proof.nodes[0]
            },
        ),
        (
            0,
            Node {
                witness: Some(4),
                ..proof.nodes[0]
            },
        ),
        (
            0,
            Node {
                witness: Some(5),
                ..proof.nodes[0]
            },
        ),
        (
            1,
            Node {
                phase: ZERO,
                ..proof.nodes[1]
            },
        ),
        (
            1,
            Node {
                witness: Some(2),
                ..proof.nodes[1]
            },
        ),
        (
            1,
            Node {
                witness: None,
                ..proof.nodes[1]
            },
        ),
        (
            1,
            Node {
                root: usize::MAX,
                ..proof.nodes[1]
            },
        ),
        (
            1,
            Node {
                depth: usize::MAX,
                ..proof.nodes[1]
            },
        ),
        (
            3,
            Node {
                witness: None,
                ..proof.nodes[3]
            },
        ),
        (
            4,
            Node {
                witness: Some(4),
                ..proof.nodes[4]
            },
        ),
        (
            4,
            Node {
                root: 4,
                depth: 0,
                phase: ZERO,
                witness: Some(4),
            },
        ),
    ] {
        let mut bad = proof.clone();
        bad.nodes[i] = change;
        assert_eq!(s.replay(bad), Ok(None), "accepted node {i} {change:?}");
    }
    let mut short = proof;
    short.nodes.pop();
    assert!(!s.verify(&short));
}

#[test]
fn oversized_and_noncanonical_turns() {
    for s in [
        "lines-v1 2 1 0 1 2 4",
        "lines-v1 1 1 0 0 0 0",
        "lines-v1 1 1 0 0 2 1",
        "lines-v1 1 0 extra",
        "lines-v1 1 1",
        "lines-v1 1 1 0 1 0 1",
        "lines-v1 0 0 +",
        "lines-v1 +1 0",
    ] {
        assert!(System::parse(s, 4).is_err());
    }
    assert_eq!(System::parse("lines-v1 500 0", 499), Err(Error::Capacity));
    assert_eq!(
        System::new(usize::MAX, vec![]).unwrap().solve(),
        Err(Error::Capacity)
    );
    // An unrepresentable new potential is an error. On a chord it entails
    // inequality with the stored (representable) potential.
    let mut edges = vec![Edge::new(0, 1, turns(1, u64::MAX)), Edge::new(1, 2, HALF)];
    assert_eq!(
        System::new(3, edges.clone()).unwrap().solve(),
        Err(Error::Overflow)
    );
    edges.push(Edge::new(0, 2, ZERO));
    assert_eq!(round_trip(&System::new(3, edges).unwrap()).dimension(), 0);
}

#[test]
fn signed_representatives_use_the_input_stabiliser() {
    let g = |positions| Generator {
        positions,
        labels: vec![0, 1, 2],
        negative: true,
    };
    for word in [&[0, 1, 2], &[0, 0, 1], &[2, 1, 0]] {
        for moves in [
            vec![],
            vec![g(vec![1, 0, 2]), g(vec![0, 2, 1])],
            vec![g(vec![0, 1, 2])],
        ] {
            let c = coset::canonicalise(word, 3, &moves, 1000).unwrap();
            let solution = round_trip(&c.coefficient_system());
            let sign = match solution.coordinate(1).unwrap() {
                Some((0, ZERO)) => Sign::Positive,
                Some((0, HALF)) => Sign::Negative,
                None => Sign::Zero,
                other => panic!("unexpected coefficient {other:?}"),
            };
            assert_eq!(sign, c.sign());
        }
    }
}

#[test]
fn fourier_phase_forest_and_rational_atlas_agree() {
    for n in 0..=6 {
        quartic::visit(n, |t| {
            let space = round_trip(&t.curvature_system());
            assert_eq!(space.dimension(), t.curvature_basis().dimension());
            if n <= 4 {
                assert_eq!(
                    space.dimension(),
                    t.curvature_basis().monomial_basis().unwrap().masks().len()
                );
            }
        })
        .unwrap();
    }
}
