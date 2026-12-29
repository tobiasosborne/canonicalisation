use canonicalisation::Sign;
use canonicalisation::qed::{Cycles, Filter, Process, Sector, SizeError, canonicalise, to_network};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::ControlFlow;

fn count(f: usize, p: usize, l: usize, filter: Filter) -> u128 {
    Process::new(f, p, l)
        .census(filter)
        .unwrap()
        .total()
        .to_u128()
        .unwrap()
}

#[test]
fn publications_and_distinct_cuts() {
    // Bündgen et al., CPC 314 (2025), section 3.
    assert_eq!(count(1, 2, 4, Filter::ONE_PI), 10584);
    let even = Filter {
        cycles: Cycles::Even,
        ..Filter::ONE_PI
    };
    assert_eq!(count(1, 2, 4, even), 7608);
    assert_eq!(count(1, 2, 4, Filter::ALL), 63540);
    // Eur. Phys. J. H 49 (2024), section 3.2. Connected, no Furry cut.
    for (l, expected) in [2, 26, 330, 4546, 69154, 1162266].into_iter().enumerate() {
        assert_eq!(count(2, 0, l, Filter::ALL), expected);
    }
    assert_eq!(count(2, 0, 2, Filter::FURRY), 178);
    assert_eq!(count(2, 0, 2, Filter::ONE_PI), 52);
    // Even cycles must be tested after inserting the photon.
    for (l, expected) in [1, 1, 7, 72, 891, 12672, 202770].into_iter().enumerate() {
        assert_eq!(count(1, 1, l, even), expected);
    }
}

#[test]
fn streamed_sectors_signs_and_labelled_mass() {
    for (f, p, l) in [
        (0, 0, 2),
        (0, 0, 4),
        (0, 1, 1),
        (0, 4, 1),
        (0, 3, 3),
        (0, 2, 3),
        (1, 0, 0),
        (1, 1, 0),
        (1, 4, 0),
        (1, 3, 2),
        (1, 0, 4),
        (2, 1, 2),
        (3, 0, 1),
        (4, 0, 0),
    ] {
        let process = Process::new(f, p, l);
        let mut all = BTreeMap::new();
        process
            .visit(Filter::ALL, |d| {
                let c = canonicalise(d.graph).unwrap();
                assert_eq!(c.order, d.order);
                assert_eq!(c.class.negative, d.negative);
                assert_eq!(c.class.loops, l);
                assert_eq!(c.class.one_pi, d.one_pi);
                let mut cycles = d.cycles.to_vec();
                cycles.sort_unstable();
                assert_eq!(c.class.cycles, cycles);
                let key = Sector {
                    cycles,
                    one_pi: d.one_pi,
                    order: d.order,
                };
                assert!(all.insert(c.graph, (key, d.negative)).is_none());
            })
            .unwrap();
        for one_pi in [false, true] {
            for cycles in [Cycles::All, Cycles::Even, Cycles::None] {
                let filter = Filter { cycles, one_pi };
                let expected: BTreeSet<_> = all
                    .iter()
                    .filter(|(_, (k, _))| {
                        (!one_pi || k.one_pi)
                            && match cycles {
                                Cycles::All => true,
                                Cycles::Even => k.cycles.iter().all(|n| n % 2 == 0),
                                Cycles::None => k.cycles.is_empty(),
                            }
                    })
                    .map(|(g, _)| g.clone())
                    .collect();
                let mut seen = BTreeSet::new();
                let mut mass = [0u128; 2];
                let mut bins = BTreeMap::new();
                process
                    .visit(filter, |d| {
                        let g = canonicalise(d.graph).unwrap().graph;
                        let (key, negative) = &all[&g];
                        assert_eq!(*negative, d.negative);
                        assert!(seen.insert(g));
                        let sign = usize::from(d.negative);
                        bins.entry(key.clone()).or_insert([0u128; 2])[sign] += 1;
                        mass[sign] +=
                            (1..=d.graph.vertices() as u128).product::<u128>() / d.order as u128;
                    })
                    .unwrap();
                assert_eq!(seen, expected, "{process:?} {filter:?}");
                let census = process.census(filter).unwrap();
                assert_eq!(bins.len(), census.rows().len());
                for (key, counts) in census.rows() {
                    let [pos, neg] = bins[key];
                    assert_eq!(counts.positive.to_u128(), Some(pos));
                    assert_eq!(counts.negative.to_u128(), Some(neg));
                }
                let labelled = census.labelled();
                assert_eq!(labelled.positive.to_u128(), Some(mass[0]));
                assert_eq!(labelled.negative.to_u128(), Some(mass[1]));
            }
        }
    }
}

#[test]
fn boundary_labels_and_general_network_orbits() {
    for (f, p, l) in [(0, 0, 3), (0, 2, 2), (1, 2, 1), (2, 0, 1), (1, 1, 2)] {
        let mut keys = BTreeSet::new();
        Process::new(f, p, l)
            .visit(Filter::ALL, |d| {
                let n = d.graph.vertices();
                let factorial: usize = (1..=n).product();
                let action = to_network(d.graph).unwrap().compile();
                let result = action.canonicalise(factorial).unwrap();
                assert_eq!(result.signed_orbit_len() * d.order, factorial);
                assert_eq!(result.sign(), Sign::Positive);
                assert!(keys.insert(result.word().to_vec()));
                let reversed = d.graph.relabel(&(0..n).rev().collect::<Vec<_>>()).unwrap();
                let same = to_network(&reversed)
                    .unwrap()
                    .compile()
                    .canonicalise(factorial)
                    .unwrap();
                assert_eq!(result.word(), same.word());
            })
            .unwrap();
    }
}

#[test]
fn no_machine_word_limit_or_implicit_truncation() {
    for l in [32, 33, 65] {
        let p = Process::new(1, 0, l);
        let first = p
            .try_visit(Filter::ONE_PI, |d| {
                assert!(d.one_pi);
                assert_eq!(d.graph.classify().unwrap().one_pi, d.one_pi);
                ControlFlow::Break(d.graph.vertices())
            })
            .unwrap();
        assert_eq!(first, ControlFlow::Break(2 * l));
    }
    let p = Process::new(1, 40, 0);
    // Labelled tree photon orders, via exact gap insertion without iterating 40!.
    assert_eq!(
        p.census(Filter::ALL).unwrap().total().to_string(),
        "815915283247897734345611269596115894272000000000"
    );
    assert_eq!(
        p.try_visit(Filter::ONE_PI, |_| ControlFlow::Break(1))
            .unwrap(),
        ControlFlow::Continue(())
    );
    for p in [
        Process::new(1, 0, usize::MAX),
        Process::new(usize::MAX, 0, 1),
        Process::new(1, usize::MAX, 1),
    ] {
        assert_eq!(p.visit(Filter::ALL, |_| panic!()), Err(SizeError));
        assert_eq!(p.census(Filter::ALL), Err(SizeError));
    }
}
