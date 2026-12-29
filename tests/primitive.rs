use canonicalisation::primitive::{
    Completion, Cut, Edge, Error, Move, Quotient, QuotientError, census, is_primitive, obstruction,
};

fn all(max: usize) -> Vec<Completion> {
    let mut list = Vec::new();
    for n in 3..=max {
        census::visit(n, |edges, _| list.push(Completion::new(n, edges).unwrap())).unwrap();
    }
    list
}

#[test]
fn raw_multigraph_and_legs() {
    let doubled = [(1, 0), (0, 2), (1, 2), (1, 0), (2, 1), (2, 0)];
    let bubble = Completion::new(3, &doubled).unwrap();
    assert_eq!(bubble.loops(), 1);
    assert_eq!(bubble.roots(), [vec![0, 1, 2]]);
    for v in 0..3 {
        let mut open = bubble.decomplete(v).unwrap();
        assert_eq!(open.edges, [(0, 1), (0, 1)]);
        assert_eq!(open.legs, [0, 0, 1, 1]);
        open.legs.reverse();
        assert_eq!(open.complete().unwrap(), bubble);
        open.legs[0] = 2;
        assert!(open.complete().is_err());
    }
    assert!(bubble.decomplete(3).is_none());
    let mut bad = bubble.decomplete(0).unwrap();
    bad.edges[0].0 = bad.vertices;
    assert!(bad.complete().is_err());
    assert!(matches!(obstruction(3, &[(0, 0); 6]), Err(Error::Loop(0))));
    assert!(matches!(
        obstruction(3, &[(0, 2); 6]),
        Err(Error::Degree(_))
    ));
    assert!(matches!(
        obstruction(3, &[(0, 3); 6]),
        Err(Error::Vertex(3))
    ));
    assert!(matches!(obstruction(3, &[]), Err(Error::EdgeCount)));
    assert!(obstruction(usize::MAX, &[]).is_err());
    for n in [0, 1, 2, 25] {
        assert!(!is_primitive(n, &doubled));
        assert!(!Cut { side: 3, width: 0 }.verify(n, &doubled));
    }
    // A disconnected quartic and a connected doubled four-cycle.
    let disjoint: Vec<_> = [(0, 1); 4].into_iter().chain([(2, 3); 4]).collect();
    let cut = obstruction(4, &disjoint).unwrap().unwrap();
    assert_eq!(cut.width, 0);
    assert!(cut.verify(4, &disjoint));
    let square = [(0, 1), (1, 2), (2, 3), (3, 0)].repeat(2);
    let cut = obstruction(4, &square).unwrap().unwrap();
    assert_eq!(cut.width, 4);
    assert!(cut.verify(4, &square));
    assert!(!Cut { width: 3, ..cut }.verify(4, &square));
    for mask in [1, 7, 16 + 3, u32::MAX] {
        assert!(!Cut { side: mask, ..cut }.verify(4, &square));
    }
}

#[test]
fn root_orbits_and_product() {
    let gs = all(7);
    let g = gs.iter().find(|g| !g.products().is_empty()).unwrap();
    assert_eq!(g.order(), 7);
    let mut sizes: Vec<_> = g.roots().iter().map(Vec::len).collect();
    sizes.sort();
    assert_eq!(sizes, [3, 4]);
    for root in 0..7 {
        let open = g.decomplete(root).unwrap();
        let recovered = open.complete().unwrap();
        let move_last = |v| {
            if v == root {
                6
            } else {
                v - usize::from(v > root)
            }
        };
        let expected: Vec<Edge> = g
            .edges()
            .iter()
            .map(|&(u, v)| (move_last(u), move_last(v)))
            .collect();
        assert_eq!(recovered, Completion::new(7, &expected).unwrap());
    }
    let (p, pair) = g.products().pop().unwrap();
    assert!(pair.iter().all(|f| f.order() == 5));
    assert_eq!(p.factors(g).unwrap(), pair);
    let q = Quotient::build(&gs).unwrap();
    let mut cert = q.products()[0].clone();
    assert!(cert.verify(&gs));
    assert_eq!(q.words()[cert.source], [1, 1]);
    cert.split.left = 0;
    assert!(!cert.verify(&gs));
    assert!(matches!(
        Quotient::build(std::slice::from_ref(g)),
        Err(QuotientError::Missing(0))
    ));
    let mut repeated = gs.clone();
    repeated.push(gs[0].clone());
    assert!(matches!(
        Quotient::build(&repeated),
        Err(QuotientError::Duplicate(0, _))
    ));
}

#[test]
fn nonisomorphic_identity_witnesses_and_forgeries() {
    let gs = all(9);
    let q = Quotient::build(&gs).unwrap();
    assert_eq!(q.links().len(), 10);
    for link in q.links() {
        assert!(link.verify(&gs));
        let g = &gs[link.source];
        let h = &gs[link.result.target];
        assert_ne!(g, h);
        let mut changed = link.clone();
        changed.result.image[0] = usize::MAX;
        assert!(!changed.verify(&gs));
        changed = link.clone();
        changed.result.target = link.source;
        assert!(!changed.verify(&gs));
        changed = link.clone();
        match &mut changed.operation {
            Move::Twist(t) => {
                let (_, a) = census::label(9, g.edges()).unwrap();
                let (_, b) = census::label(9, h.edges()).unwrap();
                assert_eq!(a * b, 32);
                // The raw twist is an involution, including the repairs.
                let twisted = link.operation.apply(g).unwrap();
                assert_eq!(link.operation.apply(&twisted).as_ref(), Some(g));
                t.cut[1] = t.cut[0];
            }
            Move::Fourier { faces, .. } => {
                faces.0.pop();
            }
            Move::Split(s) => {
                s.assigned ^= 8;
                assert!(Move::Split(s.clone()).apply(g).is_none());
                s.assigned ^= 8;
                s.faces.0[0][0] = usize::MAX;
            }
            _ => panic!("unexpected extended identity"),
        }
        assert!(!changed.verify(&gs));
    }
    let routes = q.forest(|_| true);
    for (i, row) in routes.iter().enumerate() {
        if let Some(k) = row.link {
            let l = &q.links()[k];
            let j = l.source ^ l.result.target ^ i;
            assert_eq!(routes[j].depth + 1, row.depth);
            assert_eq!(routes[j].representative, row.representative);
        } else {
            assert_eq!(i, row.representative)
        }
    }
}

#[test]
fn repaired_twists_and_extended_maps() {
    let gs = all(10);
    let q = Quotient::extended(&gs).unwrap();
    let mut repair = false;
    let mut extended = false;
    for link in q.links() {
        let g = &gs[link.source];
        assert!(link.verify(&gs));
        match &link.operation {
            Move::Twist(t) => {
                let h = link.operation.apply(g).unwrap();
                let internal = |graph: &Completion| {
                    graph
                        .edges()
                        .iter()
                        .copied()
                        .filter(|(u, v)| t.cut.contains(u) && t.cut.contains(v))
                        .collect::<Vec<_>>()
                };
                repair |= internal(&h) != internal(g);
                assert_eq!(link.operation.apply(&h).as_ref(), Some(g));
            }
            Move::ExtendedSplit(chain) => {
                let mut damaged = chain.clone();
                damaged[1].cut[3] = usize::MAX;
                assert!(Move::ExtendedSplit(damaged).apply(g).is_none());
                extended = true;
            }
            _ => (),
        }
    }
    assert!(repair && extended);
}
