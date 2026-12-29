use canonicalisation::quartic::{Error, Topology, canonicalise, visit};
use std::collections::HashSet;

fn triangle(g: &Topology) -> Vec<u8> {
    g.triangle().collect()
}

fn check_transport(source: &[usize], target: &[usize], p: &[usize]) {
    assert_eq!(source.len(), p.len());
    let mut sorted = p.to_vec();
    sorted.sort_unstable();
    assert!(sorted.into_iter().eq(0..source.len()));
    for (i, &j) in source.iter().enumerate() {
        assert_eq!(target[p[i]], p[j]);
        assert_eq!(p[i] / 4, p[i / 4 * 4] / 4);
    }
}

#[test]
fn rejects_bad_inputs() {
    assert_eq!(visit(13, |_| panic!()), Err(Error::Degree(13)));
    assert_eq!(canonicalise(&[0]).unwrap_err(), Error::Length(1));
    for input in [[1, 0, 3, 5], [1, 0, 2, 3], [1, 0, 3, 0]] {
        assert_eq!(canonicalise(&input).unwrap_err(), Error::Mate(2));
    }
}

#[test]
fn atlas_mass_and_transport() {
    for (n, expected) in [1, 1, 3, 7, 20, 56, 187, 654, 2705].into_iter().enumerate() {
        let mut keys = HashSet::new();
        let mut mass = 0;
        visit(n, |g| {
            assert!(keys.insert(triangle(g)));
            mass += g.orbit_size();
            let mates = g.mates();
            for p in g.flag_generators() {
                check_transport(&mates, &mates, &p);
            }
            let mut input = mates.clone();
            input.reverse();
            for j in &mut input {
                *j = mates.len() - 1 - *j;
            }
            let (h, t) = canonicalise(&input).unwrap();
            check_transport(&input, &mates, &t);
            assert_eq!(triangle(g), triangle(&h));
            assert_eq!(g.flag_order(), h.flag_order());
        })
        .unwrap();
        assert_eq!(keys.len(), expected);
        assert_eq!(mass, (1..4 * n as u128).step_by(2).product());
    }
}

#[test]
fn full_flag_kernel_and_exchanges() {
    for n in 0..=3 {
        visit(n, |g| {
            let gens = g.flag_generators();
            let mut todo = vec![(0..4 * n).collect::<Vec<_>>()];
            let mut seen = HashSet::new();
            while let Some(p) = todo.pop() {
                if seen.insert(p.clone()) {
                    for q in &gens {
                        todo.push(p.iter().map(|&i| q[i]).collect());
                    }
                }
            }
            assert_eq!(g.flag_order(), seen.len() as u128);
        })
        .unwrap();
    }
}
