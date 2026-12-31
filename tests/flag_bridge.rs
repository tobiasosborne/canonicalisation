//! Compare groups as subgroups on the input. The three canonical orders
//! need not agree, even when every solver returns the same symmetries.

use canonicalisation::{
    Sign,
    answer::{
        Convention, Exhausted, OrderEvidence, Outcome, SparseAnswer, Subject, Support, covered,
    },
    glued::{Gluing, Piece},
    quartic,
    sparse::Graph,
};

fn compare<'a>(graph: Graph, order: u128, generators: impl Iterator<Item = &'a Vec<usize>>) {
    let fast = SparseAnswer::solve(&graph);
    let certificate = graph.canonicalise_covered(10_000).unwrap();
    assert_eq!(
        certificate.canon().evidence().order(),
        OrderEvidence::Produced
    );
    let a = fast.check().unwrap();
    let b = certificate.check_witnesses(&graph).unwrap();
    assert_eq!(a.convention(), Convention::Sparse);
    assert_eq!(b.convention(), Convention::SparseCoverage);
    let arrows = [a.transports().unwrap(), b.transports().unwrap()];
    for view in [&a, &b] {
        assert_eq!(
            view.evidence().checked_against(),
            Some(Subject::Sparse(&graph))
        );
        assert_eq!(view.evidence().order(), OrderEvidence::LowerBound);
        assert_eq!(view.evidence().canonicality(), Support::Produced);
        assert_eq!(view.stabiliser_order().to_string(), order.to_string());
    }

    // A quartic generator determines its vertex permutation uniquely.
    // Verify every such lift in each solver's actual transporter coset.
    for generator in generators {
        let n = generator.len() / 4;
        let permutation: Vec<_> = generator
            .chunks_exact(4)
            .map(|p| p[0] / 4)
            .chain(generator.iter().map(|&i| n + i))
            .collect();
        assert!(graph.is_automorphism(&permutation));
        for (view, coset) in [&a, &b].into_iter().zip(&arrows) {
            let candidate: Vec<_> = permutation.iter().map(|&i| view.transporter()[i]).collect();
            assert!(coset.contains(&candidate).unwrap());
        }
    }
}

fn compare_piece(piece: &Piece) {
    compare(piece.graph(), piece.order(), piece.generators().iter());
    let kernel = piece
        .generators()
        .iter()
        .filter(|g| piece.legs().iter().all(|&i| g[i] == i));
    compare(piece.pinned_graph(), piece.kernel_order(), kernel);
}

#[test]
fn pinning_follows_the_leg_number_through_slot_changes() {
    let a = Piece::new(&[None, None, Some(3), Some(2)]).unwrap();
    let b = Piece::new(&[Some(1), Some(0), None, None]).unwrap();
    let (a, b) = (a.pinned_graph(), b.pinned_graph());
    assert_eq!(a.colours(), [0, 3, 4, 2, 2]);
    assert_eq!(b.colours(), [0, 2, 2, 3, 4]);
    assert_eq!(a.relabel(&[0, 3, 4, 1, 2]).unwrap(), b);
    // Swapping the two free legs is a legal unpinned move only.
    assert_ne!(a.relabel(&[0, 4, 3, 1, 2]).unwrap(), b);
    assert_eq!(
        SparseAnswer::solve(&a).canon().representative(),
        SparseAnswer::solve(&b).canon().representative()
    );
    assert_eq!(
        a.canonicalise_covered(10).unwrap().representative(),
        b.canonicalise_covered(10).unwrap().representative()
    );
}

#[test]
fn all_small_quartic_topologies_in_two_graph_orders() {
    for n in 0..=4 {
        quartic::visit(n, |topology| {
            // Reverse both vertex and slot order to exercise conjugation.
            let mates: Vec<_> = topology
                .mates()
                .into_iter()
                .rev()
                .map(|x| 4 * n - 1 - x)
                .collect();
            let gluing = Gluing::cut(&mates, n / 2).unwrap();
            let answer = gluing.analyse().unwrap();
            let view = answer.canon();
            assert_eq!(view.convention(), Convention::Quartic);
            assert_eq!(view.representative(), topology.mates());
            let t = view.transporter();
            for (i, &mate) in mates.iter().enumerate() {
                assert_eq!(view.representative()[t[i]], t[mate]);
            }
            // Membership of t a checks that t a t⁻¹ is in the displayed
            // input group for every generator a in representative coordinates.
            let arrows = view.transports().unwrap();
            for a in topology.flag_generators() {
                let ta: Vec<_> = t.iter().map(|&v| a[v]).collect();
                assert!(arrows.contains(&ta).unwrap());
            }
            assert_eq!(
                view.stabiliser_order().to_string(),
                topology.flag_order().to_string()
            );
            let readings = view.coefficient();
            assert_eq!(
                readings.scalar_weight.denominator as u128,
                topology.flag_order()
            );
            assert_eq!(readings.masks, answer.masks());
            assert_eq!(readings.coordinates, answer.coordinates());
            compare(
                gluing.unmarked_graph(),
                topology.flag_order(),
                view.stabiliser_generators().iter(),
            );
            compare(
                gluing.marked_graph(),
                answer.marked_order(),
                answer.marked_generators().iter(),
            );
            compare_piece(gluing.left());
            compare_piece(gluing.right());
        })
        .unwrap();
    }
}

#[test]
fn cancellation_keeps_the_odd_transport_and_does_not_change_the_marked_result() {
    let gluing = Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 3]).unwrap();
    let answer = gluing.analyse().unwrap();
    let view = answer.canon();
    assert_eq!(view.coefficient().exchange, Sign::Zero);
    assert_eq!(answer.marked_exchange(), Sign::Positive);
    let arrows = view.transports().unwrap();
    assert!(arrows.contains(&[4, 5, 6, 7, 0, 1, 2, 3]).unwrap());
    assert!(!arrows.contains(&[1, 0, 2, 3, 4, 5, 6, 7]).unwrap());
    let marked = gluing.marked_graph();
    assert!(matches!(
        covered(&marked, 0),
        Outcome::Inconclusive(Exhausted::Nodes { limit: 0 })
    ));
    let Outcome::Answer(proof) = covered(&marked, 1000) else {
        panic!("exhausted")
    };
    assert!(proof.check_witnesses(&gluing.unmarked_graph()).is_none());
}

#[test]
fn flag_counts_larger_than_a_machine_word_survive_the_common_view() {
    let mates: Vec<_> = (0..48).map(|i| i ^ 1).collect();
    let answer = Gluing::cut(&mates, 6).unwrap().analyse().unwrap();
    let view = answer.canon();
    let order = 8_u128.pow(12) * (1..=12).product::<u128>();
    assert!(order > u128::from(u64::MAX));
    assert_eq!(view.stabiliser_order().to_string(), order.to_string());
    assert_eq!(view.coefficient().scalar_weight.denominator as u128, order);
}

#[test]
fn the_loop_flips_survive_in_the_marked_boundary_kernel() {
    let diagram = Gluing::cut(&[1, 0, 6, 7, 5, 4, 2, 3], 1).unwrap();
    for piece in [diagram.left(), diagram.right()] {
        assert_eq!(piece.order(), 4);
        assert_eq!(piece.kernel_order(), 2);
        assert_eq!(piece.image_order(), 2);
        compare_piece(piece);
    }
    let kernel = diagram.left().kernel_order() * diagram.right().kernel_order();
    assert_eq!(kernel, 4);
    let answer = diagram.analyse().unwrap();
    assert_eq!(answer.marked_order(), kernel * 2);
    assert_eq!(answer.canon().stabiliser_order().to_string(), "16");
    for cut in [0, 2] {
        let diagram = Gluing::cut(diagram.mates(), cut).unwrap();
        for piece in [diagram.left(), diagram.right()] {
            assert!(piece.legs().is_empty());
            assert_eq!(piece.graph(), piece.pinned_graph());
            assert_eq!(piece.order(), piece.kernel_order());
            assert_eq!(piece.image_order(), 1);
            compare_piece(piece);
        }
    }
}

#[test]
fn equal_boundary_orders_can_hide_different_leg_ranks() {
    // One edge joins a vertex with three legs to a loop vertex with
    // one leg. Reversing the vertices changes the distinguished rank.
    let a = Piece::new(&[Some(4), None, None, None, Some(0), None, Some(7), Some(6)]).unwrap();
    let b = Piece::new(&[Some(4), None, Some(3), Some(2), Some(0), None, None, None]).unwrap();
    let exchange = [1, 0, 6, 7, 8, 9, 2, 3, 4, 5];
    assert_eq!(a.graph().relabel(&exchange).unwrap(), b.graph());
    assert_ne!(
        a.pinned_graph().relabel(&exchange).unwrap(),
        b.pinned_graph()
    );
    for (piece, fixed) in [(&a, 3), (&b, 0)] {
        assert_eq!(piece.order(), 12);
        assert_eq!(piece.kernel_order(), 2);
        assert_eq!(piece.image_order(), 6);
        for i in 0..4 {
            assert_eq!(piece.boundary_generators().all(|p| p[i] == i), i == fixed);
        }
        let free = piece.graph().canonicalise_covered(100).unwrap();
        let pinned = piece.pinned_graph().canonicalise_covered(100).unwrap();
        assert!(free.check_witnesses(&piece.pinned_graph()).is_none());
        assert!(pinned.check_witnesses(&piece.graph()).is_none());
        compare_piece(piece);
    }
    let first = a.pinned_graph().canonicalise_covered(100).unwrap();
    let second = b.pinned_graph().canonicalise_covered(100).unwrap();
    assert_ne!(first.representative(), second.representative());
    assert!(first.check_witnesses(&b.pinned_graph()).is_none());
    assert!(second.check_witnesses(&a.pinned_graph()).is_none());
}
