use canonicalisation::qed::{
    Filter, Graph, Process, canonicalise,
    chords::{CircleError, Circles, Skeleton, skeleton},
};
use std::collections::BTreeSet;
use std::ops::ControlFlow;

fn rooted(photon: &[usize]) -> Graph {
    Graph {
        incoming: vec![],
        next: (1..photon.len()).chain([0]).collect(),
        photon: photon.to_vec(),
    }
}

#[test]
fn tadpole_parallel_arrows_and_orientations() {
    for (photons, chords, expected) in [
        (1, 0, vec![rooted(&[1])]),
        (2, 0, vec![rooted(&[2, 3])]),
        (1, 1, vec![rooted(&[3, 2, 1])]),
        (3, 0, vec![rooted(&[3, 4, 5]), rooted(&[3, 5, 4])]),
    ] {
        let mut actual = vec![];
        Circles::new(photons, chords)
            .unwrap()
            .visit(|g| actual.push(g.clone()));
        actual.sort();
        assert_eq!(actual, expected);
    }
}

#[test]
fn canonical_sets_match_the_general_single_cycle_slice() {
    for photons in 1..=4 {
        for chords in 0..=2 {
            let mut reference = BTreeSet::new();
            Process::new(0, photons, chords + 1)
                .visit(Filter::ALL, |d| {
                    if d.cycles.len() == 1 {
                        assert!(reference.insert(canonicalise(d.graph).unwrap().graph));
                    }
                })
                .unwrap();
            let sector = Circles::new(photons, chords).unwrap();
            let mut seen = BTreeSet::new();
            sector.visit(|g| {
                assert!(sector.accepts(g));
                assert!(seen.insert(g.clone()));
                let c = canonicalise(g).unwrap();
                assert_eq!(&c.graph, g);
                assert!(c.image.iter().copied().eq(0..g.vertices()));
                assert_eq!(c.order, 1);
                assert_eq!(c.class.cycles, [g.vertices()]);
                assert_eq!(c.class.loops, chords + 1);
                assert!(c.class.negative && c.class.one_pi);
                assert_eq!(skeleton(g).unwrap().is_some(), chords == 2);
            });
            assert_eq!(reference, seen, "photons={photons}, chords={chords}");
        }
    }
}

#[test]
fn exact_counts_and_two_chord_skeletons() {
    for (photons, chords, total, crossed, adjacent) in [
        (1, 2, 3, 1, 2),
        (2, 2, 15, 5, 10),
        (3, 2, 90, 30, 60),
        (4, 2, 630, 210, 420),
        (6, 2, 45360, 15120, 30240),
        (1, 3, 15, 0, 0),
        (2, 4, 945, 0, 0),
    ] {
        let mut counts = [0; 3];
        Circles::new(photons, chords).unwrap().visit(|g| {
            counts[0] += 1;
            match skeleton(g).unwrap() {
                Some(Skeleton::Alternating) => counts[1] += 1,
                Some(Skeleton::Adjacent) => counts[2] += 1,
                None => assert_ne!(chords, 2),
            }
        });
        assert_eq!(counts, [total, crossed, adjacent]);
    }
}

#[test]
fn changing_the_cut_and_scrambling_the_vertex_numbers_preserve_the_skeleton() {
    for (mates, kind) in [
        ([5, 3, 4, 1, 2], Skeleton::Alternating),
        ([5, 2, 1, 4, 3], Skeleton::Adjacent),
        ([5, 4, 3, 2, 1], Skeleton::Adjacent),
    ] {
        let g = rooted(&mates);
        for k in 0..5 {
            let image: Vec<_> = (0..5).map(|v| (2 * v + k) % 5).collect();
            let h = g.relabel(&image).unwrap();
            assert_eq!(skeleton(&h).unwrap(), Some(kind));
        }
    }
    assert_eq!(skeleton(&rooted(&[2, 3, 0, 1])).unwrap(), None); // vacuum
}

#[test]
fn reject_substitutions_before_renumbering() {
    let g = rooted(&[6, 3, 4, 1, 2, 7]);
    let sector = Circles::new(2, 2).unwrap();
    assert!(sector.accepts(&g));
    assert!(!Circles::new(4, 1).unwrap().accepts(&g)); // same vertex count
    assert!(!Circles::new(2, 1).unwrap().accepts(&g));
    let mut two = g.clone();
    two.next = vec![1, 0, 3, 4, 5, 2];
    assert_eq!(two.classify().unwrap().cycles, [2, 4]);
    assert!(!sector.accepts(&two));
    assert_eq!(skeleton(&two).unwrap(), None);
    let unrooted = g.relabel(&[1, 2, 3, 4, 5, 0]).unwrap();
    assert_eq!(canonicalise(&unrooted).unwrap().graph, g);
    assert!(!sector.accepts(&unrooted));
    for malformed in [
        rooted(&[6, 1, 4, 3, 2, 7]),
        rooted(&[6, 3, 4, 1, 2, 6]),
        rooted(&[6, 3, 4, 1, 2, usize::MAX]),
    ] {
        assert!(!sector.accepts(&malformed));
        assert!(skeleton(&malformed).is_err());
    }
}

#[test]
fn invalid_dimensions_and_early_break() {
    assert_eq!(Circles::new(0, 2), Err(CircleError::NoPhoton));
    for (photons, chords) in [(1, usize::MAX), (usize::MAX, 1), (isize::MAX as usize, 0)] {
        assert_eq!(Circles::new(photons, chords), Err(CircleError::Size));
    }
    let sector = Circles::new(100, 50).unwrap();
    let mut called = 0;
    let status = sector.try_visit(|g| {
        called += 1;
        assert!(sector.accepts(g));
        ControlFlow::Break(g.vertices())
    });
    assert_eq!(status, ControlFlow::Break(200));
    assert_eq!(called, 1);
}
