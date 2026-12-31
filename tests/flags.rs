use canonicalisation::sparse::{Flag, FlagError, Graph, parse_dimacs};

fn at(owner: usize, colour: usize, mate: Option<usize>) -> Flag {
    Flag {
        owner,
        colour,
        mate,
    }
}

fn round_trip(graph: &Graph) {
    let mut bytes = Vec::new();
    graph.write_dimacs(&mut bytes).unwrap();
    assert_eq!(
        parse_dimacs(std::str::from_utf8(&bytes).unwrap()).as_ref(),
        Ok(graph)
    );
    let lab = graph.canonicalise();
    let rep = graph.relabel(&lab.image).unwrap();
    assert!(lab.check_witnesses(graph, &rep));
}

#[test]
fn vertex_and_flag_colours_have_separate_namespaces() {
    let mut slots = [at(0, 0, None), at(0, 0, None)];
    let graph = Graph::from_flags(&[0, 1, 1], 2, &slots).unwrap();
    assert_eq!(graph.colours(), [0, 1, 1, 2, 2]);
    // Two exchangeable free legs and two exchangeable nullary factors.
    assert_eq!(graph.canonicalise().order.to_string(), "4");
    round_trip(&graph);
    slots[1].colour = 1;
    let pinned = Graph::from_flags(&[0, 1, 1], 2, &slots).unwrap();
    assert_eq!(pinned.canonicalise().order.to_string(), "2");
    round_trip(&pinned);
    round_trip(&Graph::from_flags(&[], 0, &[]).unwrap());
}

#[test]
fn loops_polarities_and_repeated_contractions_retain_their_slots() {
    let mut slots = [
        at(0, 0, Some(2)),
        at(1, 0, Some(3)),
        at(0, 0, Some(0)),
        at(0, 0, Some(1)),
        at(0, 0, Some(5)),
        at(1, 0, Some(4)),
    ];
    let graph = Graph::from_flags(&[0, 0], 1, &slots).unwrap();
    assert_eq!(
        graph,
        Graph::new(
            vec![0, 0, 1, 1, 1, 1, 1, 1],
            &[
                (0, 2),
                (0, 4),
                (0, 5),
                (0, 6),
                (1, 3),
                (1, 7),
                (2, 4),
                (3, 5),
                (6, 7)
            ]
        )
        .unwrap()
    );
    assert_eq!(graph.canonicalise().order.to_string(), "4");
    round_trip(&graph);
    slots[0].colour = 1;
    let directed = Graph::from_flags(&[0, 0], 1, &slots).unwrap();
    assert_eq!(directed.canonicalise().order.to_string(), "2");
    assert!(!directed.is_automorphism(&[0, 1, 4, 3, 2, 5, 6, 7]));
    round_trip(&directed);
}

#[test]
fn invalid_flags_fail_before_search() {
    assert_eq!(
        Graph::from_flags(&[1], 1, &[]),
        Err(FlagError::VertexColour(0))
    );
    let graph = |flags: &[Flag]| Graph::from_flags(&[0], 1, flags);
    assert_eq!(
        graph(&[at(0, usize::MAX, None)]),
        Err(FlagError::FlagColour(0))
    );
    assert_eq!(graph(&[at(1, 0, None)]), Err(FlagError::Owner(0)));
    for bad in [0, 1, usize::MAX] {
        assert_eq!(graph(&[at(0, 0, Some(bad))]), Err(FlagError::Mate(0)));
    }
    assert_eq!(
        graph(&[at(0, 0, Some(1)), at(0, 0, None)]),
        Err(FlagError::Mate(0))
    );
}

#[test]
fn same_topology_and_colours_do_not_bind_a_proof_to_the_input_slots() {
    let graph = |mates: [usize; 8]| {
        let flags: Vec<_> = mates
            .into_iter()
            .enumerate()
            .map(|(i, j)| at(i / 4, 0, Some(j)))
            .collect();
        Graph::from_flags(&[0, 1], 2, &flags).unwrap()
    };
    let a = graph([4, 5, 6, 7, 0, 1, 2, 3]);
    let b = graph([5, 4, 6, 7, 1, 0, 2, 3]);
    assert_eq!(a.colours(), b.colours());
    let first = a.canonicalise_covered(100).unwrap();
    let second = b.canonicalise_covered(100).unwrap();
    assert_eq!(first.representative(), second.representative());
    assert_eq!(first.labelling().order, second.labelling().order);
    assert!(first.check_witnesses(&a).is_some());
    assert!(first.check_witnesses(&b).is_none());
    assert!(second.check_witnesses(&a).is_none());
}
