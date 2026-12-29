//! Check the composition against the existing Wick, lines and quartic engines.

use canonicalisation::{
    Sign::{Negative, Positive, Zero},
    glued::{Analysis, Error, Gluing, Piece},
    group::{Permutation, StabilizerChain},
    network::{
        Exchange, SlotGenerator,
        glue::glue,
        open::{OpenKind, PortType},
    },
    quartic::{self, Fraction},
    wick::assemble,
};

fn order(n: usize, generators: impl IntoIterator<Item = Vec<usize>>) -> u128 {
    let moves: Vec<_> = generators
        .into_iter()
        .map(|g| Permutation::new(g).unwrap())
        .collect();
    StabilizerChain::build(n, &moves)
        .unwrap()
        .order_factors()
        .iter()
        .map(|&x| x as u128)
        .product()
}

fn boundary(piece: &Piece) {
    assert_eq!(
        piece.order(),
        order(piece.mates().len(), piece.generators().iter().cloned())
    );
    assert_eq!(
        piece.image_order(),
        order(piece.legs().len(), piece.boundary_generators())
    );
    let hidden = piece
        .generators()
        .iter()
        .filter(|g| piece.legs().iter().all(|&s| g[s] == s));
    assert_eq!(
        piece.kernel_order(),
        order(piece.mates().len(), hidden.cloned())
    );
    for g in piece.generators() {
        for (i, &mate) in piece.mates().iter().enumerate() {
            assert_eq!(piece.mates()[g[i]], mate.map(|m| g[m]));
        }
    }
}

fn check(g: &Gluing, a: &Analysis) {
    boundary(a.left());
    boundary(a.right());
    let p = a.transport();
    Permutation::new(p.to_vec()).unwrap();
    let n = g.mates().len();
    assert_eq!(
        a.topology().flag_order(),
        order(n, a.generators().iter().cloned())
    );
    assert_eq!(
        a.marked_order(),
        order(n, a.marked_generators().iter().cloned())
    );
    for (i, &j) in g.mates().iter().enumerate() {
        assert_eq!(a.representative()[p[i]], p[j]);
        for s in a.generators().iter().chain(a.marked_generators()) {
            assert_eq!(g.mates()[s[i]], s[j]);
        }
        let k = a.left().mates().len();
        assert!(a.marked_generators().iter().all(|s| (s[i] < k) == (i < k)));
    }
    let old = quartic::reduce(g.mates()).unwrap();
    let (masks, coordinates) = old.ordinary().unwrap();
    assert_eq!(a.masks(), masks);
    assert_eq!(a.coordinates(), coordinates);
    assert_eq!(
        old.topology.curvature_system().solve().unwrap().dimension(),
        a.masks().len()
    );
}

#[test]
fn four_parallel_edges() {
    let side = Piece::new(&[None; 4]).unwrap();
    let g = side.join(&side, &[0, 1, 2, 3]).unwrap();
    let a = g.analyse().unwrap();
    assert_eq!(g.mates(), &[4, 5, 6, 7, 0, 1, 2, 3]);
    assert_eq!(a.topology().flag_order(), 48);
    assert_eq!(
        (a.placements(), a.marked_order(), a.matchings()),
        (2, 24, 24)
    );
    assert_eq!(
        (side.order(), side.image_order(), side.kernel_order()),
        (24, 24, 1)
    );
    assert_eq!(
        (a.marked_alternating(), a.alternating(), a.marked_mixed()),
        (Positive, Positive, Zero)
    );
    assert_eq!((a.marked_exchange(), a.exchange()), (Positive, Zero));
    assert_eq!(a.masks(), &[1]);
    assert_eq!(
        a.coordinates(),
        &[Fraction {
            numerator: -2,
            denominator: 1
        }]
    );
    check(&g, &a);

    let odd = side.join(&side, &[1, 0, 2, 3]).unwrap().analyse().unwrap();
    assert_eq!(odd.alternating(), Negative);
    assert_eq!(odd.coordinates()[0].numerator, 2);
}

#[test]
fn every_small_wick_route() {
    let kind = OpenKind {
        name: "v".into(),
        slots: vec![PortType::self_dual("V"); 4],
        slot_generators: (1..4)
            .map(|k| {
                let mut pushforward = vec![0, 1, 2, 3];
                pushforward.swap(k - 1, k);
                SlotGenerator {
                    pushforward,
                    negative: false,
                }
            })
            .collect(),
        exchange: Exchange::Exchangeable { negative: false },
    };
    for n in 2..=4 {
        let assembly = assemble(std::slice::from_ref(&kind), &vec!["v"; n], 0, 100_000).unwrap();
        let split = assembly.root().split().unwrap();
        for entry in assembly.root().classes() {
            for cut in entry.cuts() {
                let left = assembly.stages()[split.left].classes()[cut.left].piece();
                let right = assembly.stages()[split.right].classes()[cut.right].piece();
                let route = glue(left, right, &cut.pairs, 100_000).unwrap();
                let mates = route.piece().network().word();
                let g = Gluing::cut(mates, n / 2).unwrap();
                assert_eq!(g.mates(), mates);
                let a = g.analyse().unwrap();
                assert_eq!(Some(a.marked_order()), cut.stabiliser.to_u128());
                assert_eq!(Some(a.placements()), cut.placements.to_u128());
                assert_eq!(Some(a.matchings()), cut.matchings.to_u128());
                assert_eq!(
                    Some(a.topology().flag_order()),
                    entry.piece().symmetry().order().to_u128()
                );
                for (side, old) in [(a.left(), left), (a.right(), right)] {
                    assert_eq!(
                        Some(side.image_order()),
                        old.symmetry().image_order().to_u128()
                    );
                    assert_eq!(
                        Some(side.kernel_order()),
                        old.symmetry().kernel_order().to_u128()
                    );
                }
                check(&g, &a);
            }
        }
    }
}

#[test]
fn empty_disconnected_and_renumbered() {
    let mut seed = 0x4269_616e_6368_6901_u64;
    for n in 0..=7 {
        for cut in 0..=n {
            let mut flags: Vec<_> = (0..4 * n).collect();
            for i in 1..flags.len() {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                flags.swap(i, (seed >> 32) as usize % (i + 1));
            }
            let mut mates = flags.clone();
            for pair in flags.chunks_exact(2) {
                mates[pair[0]] = pair[1];
                mates[pair[1]] = pair[0];
            }
            let g = Gluing::cut(&mates, cut).unwrap();
            assert_eq!(g.mates(), mates);
            check(&g, &g.analyse().unwrap());
        }
    }
    // Six isomorphic two-vertex components with their ends on opposite sides.
    let g = Gluing::new(&[None; 24], &[None; 24], &(0..24).rev().collect::<Vec<_>>()).unwrap();
    let a = g.analyse().unwrap();
    assert_eq!(a.marked_order(), 24u128.pow(6) * 720);
    assert_eq!(a.placements(), 64);
    assert_eq!(a.matchings(), a.marked_order());
    check(&g, &a);
}

#[test]
fn reject_invalid_inputs() {
    assert!(matches!(Piece::new(&[None; 49]), Err(Error::Length(49))));
    assert!(matches!(Piece::new(&[None; 52]), Err(Error::Degree(13))));
    assert!(Piece::new(&[Some(1), None, None, None]).is_err());
    assert!(Piece::new(&[Some(usize::MAX), None, None, None]).is_err());
    assert!(Gluing::cut(&[0, 1, 2, 3], 0).is_err());
    assert!(Gluing::cut(&[], usize::MAX).is_err());
    assert!(Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 4]).is_err());
    assert!(Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 2]).is_err());
    assert!(Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2]).is_err());
    assert!(Gluing::new(&[None; 4], &[None; 8], &[0, 1, 2, 3]).is_err());
    assert!(Gluing::new(&[None; 28], &[None; 28], &[]).is_err());
}
