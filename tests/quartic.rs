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
fn rejects_malformed_and_relabelled_atlas_rows() {
    assert_eq!(
        Topology::from_triangle(13, &[]).unwrap_err(),
        Error::Degree(13)
    );
    assert_eq!(
        Topology::from_triangle(2, &[1, 2]).unwrap_err(),
        Error::TriangleLength {
            expected: 3,
            actual: 2
        }
    );
    assert_eq!(
        Topology::from_triangle(1, &[255]).unwrap_err(),
        Error::Valence {
            vertex: 0,
            actual: 510
        }
    );
    // Isolated double loop followed by a quadruple edge. Components must
    // be in decreasing size order in a basis file.
    assert_eq!(
        Topology::from_triangle(3, &[2, 0, 0, 0, 4, 0]).unwrap_err(),
        Error::NoncanonicalTriangle
    );
}

#[test]
fn atlas_labelled_and_transport() {
    for (n, expected) in [1, 1, 3, 7, 20, 56, 187, 654, 2705].into_iter().enumerate() {
        let mut keys = HashSet::new();
        let mut labelled = 0;
        visit(n, |g| {
            let entries = triangle(g);
            let restored = Topology::from_triangle(n, &entries).unwrap();
            assert_eq!(restored.mates(), g.mates());
            assert_eq!(restored.flag_order(), g.flag_order());
            assert!(keys.insert(entries));
            labelled += g.orbit_size();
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
        assert_eq!(labelled, (1..4 * n as u128).step_by(2).product());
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

// Compute the image of an ordinary oriented monomial *without* using
// Fourier coordinates, XOR pairing labels or the producer's parity rule.
fn act(p: &[usize], mask: usize) -> (Vec<u8>, i32) {
    let mut result = vec![0; p.len() / 4];
    let mut sign = 1;
    for (i, slots) in p.chunks_exact(4).enumerate() {
        let mut flags = slots.to_vec();
        if mask & (1 << i) != 0 {
            flags[1..].rotate_left(1);
        }
        if flags[2] == slots[0] / 4 * 4 || flags[3] == slots[0] / 4 * 4 {
            flags.rotate_left(2);
        }
        if flags[0] % 4 != 0 {
            flags.swap(0, 1);
            sign = -sign;
        }
        let j = flags[1] % 4;
        if flags[2] % 4 != j % 3 + 1 {
            sign = -sign;
        }
        result[flags[0] / 4] = j as u8 - 1;
    }
    (result, sign)
}

#[test]
fn basis_is_split_and_respects_the_flag_quotient() {
    for (n, expected) in [1, 1, 3, 8, 26, 90, 409, 2246].into_iter().enumerate() {
        let mut dimension = 0;
        visit(n, |g| {
            let basis = g.curvature_basis();
            dimension += basis.dimension();
            let columns: Vec<_> = (0..1 << n)
                .map(|mask: usize| {
                    let digits = (0..n).map(|i| ((mask >> i) & 1) as u8).collect::<Vec<_>>();
                    basis.coordinates(&digits).unwrap()
                })
                .collect();
            for (j, e) in basis.elements().iter().enumerate() {
                let expansion = e.expand();
                let mut row = vec![0; basis.dimension()];
                for (x, numerator) in expansion.terms {
                    for (a, &b) in row.iter_mut().zip(&columns[x]) {
                        *a += numerator * b;
                    }
                }
                assert_eq!(row[j], expansion.denominator);
                row[j] = 0;
                assert!(row.iter().all(|&x| x == 0));
            }
            // All generator edges on the binary local basis. Full check to
            // degree five in debug mode, degree seven in release.
            if n <= 5 || !cfg!(debug_assertions) {
                for p in g.flag_generators() {
                    for (x, column) in columns.iter().enumerate() {
                        let (image, sign) = act(&p, x);
                        let v = basis.coordinates(&image).unwrap();
                        assert!(v.iter().zip(column).all(|(&a, &b)| a == sign * b));
                    }
                }
            }
        })
        .unwrap();
        assert_eq!(dimension, expected);
    }
}

fn relabel(input: &[usize], p: &[usize]) -> Vec<usize> {
    let mut output = vec![0; input.len()];
    for (i, &j) in input.iter().enumerate() {
        output[p[i]] = p[j];
    }
    output
}

#[test]
fn ordinary_curvature_contractions() {
    use canonicalisation::quartic::reduce;
    assert_eq!(reduce(&[]).unwrap().coordinates, vec![1]);
    assert_eq!(reduce(&[1, 0, 3, 2]).unwrap().coordinates, vec![0]);
    assert_eq!(reduce(&[2, 3, 0, 1]).unwrap().coordinates, vec![-1]);
    assert_eq!(reduce(&[3, 2, 1, 0]).unwrap().coordinates, vec![1]);
    let square = reduce(&[4, 5, 6, 7, 0, 1, 2, 3]).unwrap();
    assert_eq!(square.coordinates, vec![2]);
    assert_eq!(square.basis.coordinates(&[0, 1]), Some(vec![-1]));
    assert_eq!(square.basis.coordinates(&[0, 3]), None);
    assert_eq!(square.basis.coordinates(&[0]), None);
    assert!(reduce(&[0, 1, 2, 3]).is_err());
    // Arbitrary representatives. Dummies need no names in a mate word.
    let mut seed = 0x41b2_9164_u32;
    for n in 1..=12 {
        for _ in 0..6 {
            let mut p: Vec<usize> = (0..4 * n).collect();
            for i in 1..4 * n {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                p.swap(i, seed as usize % (i + 1));
            }
            let mates = relabel(&(0..4 * n).map(|i| i ^ 1).collect::<Vec<_>>(), &p);
            let r = reduce(&mates).unwrap();
            let coords = |p: &[usize]| {
                let s = reduce(&relabel(&mates, p)).unwrap();
                assert_eq!(triangle(&s.topology), triangle(&r.topology));
                s.coordinates
            };
            let mut t = (0..4 * n).collect::<Vec<_>>();
            t.swap(0, 1);
            assert!(
                coords(&t)
                    .iter()
                    .zip(&r.coordinates)
                    .all(|(&a, &b)| a == -b)
            );
            t.swap(0, 1);
            t[..4].rotate_left(2);
            assert_eq!(coords(&t), r.coordinates);
            t[..4].rotate_left(2);
            t[1..4].rotate_left(1);
            let v = coords(&t);
            t[1..4].rotate_left(1);
            let w = coords(&t);
            for (i, &a) in r.coordinates.iter().enumerate() {
                assert_eq!(a + v[i] + w[i], 0);
            }
            t[1..4].rotate_left(1);
            t.rotate_right(4);
            assert_eq!(coords(&t), r.coordinates);
        }
    }
}

#[test]
fn explicit_atlas_agrees_with_wick_and_class_sum() {
    use canonicalisation::quartic_counts::{Vertex, count_by_classes, counts};
    let limit = if cfg!(debug_assertions) { 7 } else { 9 };
    let scalar = counts(&Vertex::SCALAR, limit).unwrap();
    let riemann = counts(&Vertex::RIEMANN, limit).unwrap();
    let weyl = counts(&Vertex::WEYL, limit).unwrap();
    for n in 0..=limit {
        let mut totals = [0u128; 3];
        let mut connected = [0u128; 3];
        visit(n, |g| {
            let dimension = g.curvature_basis().dimension() as u128;
            assert_eq!(
                g.curvature_dimension() as u128,
                dimension,
                "{:?}",
                triangle(g)
            );
            let traced = g.mates().iter().enumerate().any(|(i, &j)| i / 4 == j / 4);
            let row = [1, dimension, if traced { 0 } else { dimension }];
            for (i, x) in row.into_iter().enumerate() {
                totals[i] += x;
                if g.components() == 1 {
                    connected[i] += x;
                }
            }
        })
        .unwrap();
        for (i, (v, c)) in [
            (Vertex::SCALAR, &scalar),
            (Vertex::RIEMANN, &riemann),
            (Vertex::WEYL, &weyl),
        ]
        .iter()
        .enumerate()
        {
            assert_eq!(c.all()[n].to_u128(), Some(totals[i]));
            assert_eq!(c.connected()[n].to_u128(), Some(connected[i]));
            assert_eq!(count_by_classes(v, n), c.all()[n]);
        }
    }
}

fn reconstruct_all(n: usize) {
    use canonicalisation::quartic::reduce;
    fn gcd(a: i128, b: i128) -> i128 {
        if b == 0 { a.abs() } else { gcd(b, a % b) }
    }

    visit(n, |g| {
        let f = g.curvature_basis();
        let b = f.monomial_basis().unwrap();
        assert!(b.masks().windows(2).all(|p| p[0] < p[1]));
        assert_eq!(b.masks().len(), f.dimension());
        let mut digits = vec![0; n];
        let pivot_columns = b
            .masks()
            .iter()
            .map(|&mask| {
                for (i, d) in digits.iter_mut().enumerate() {
                    *d = ((mask >> i) & 1) as u8;
                }
                let column = f.coordinates(&digits).unwrap();
                if n <= 6 {
                    let mates = g.monomial(mask).unwrap();
                    let raw = reduce(&mates).unwrap();
                    assert_eq!(column, raw.coordinates);
                }
                column
            })
            .collect::<Vec<_>>();
        assert_eq!(g.monomial(1 << n), None);
        assert!(b.coordinates(&vec![0; n + 1]).is_none());
        for mask in 0..1 << n {
            for (i, d) in digits.iter_mut().enumerate() {
                *d = ((mask >> i) & 1) as u8;
            }
            let goal = f.coordinates(&digits).unwrap();
            let coords = b.coordinates(&digits).unwrap();
            let common = coords
                .iter()
                .fold(1, |a, c| a / gcd(a, c.denominator) * c.denominator);
            let mut sum = vec![0i128; f.dimension()];
            for (i, c) in coords.iter().enumerate() {
                assert!(c.denominator > 0);
                assert_eq!(gcd(c.numerator, c.denominator), 1);
                if c.numerator == 0 {
                    continue;
                }
                assert!(b.masks()[i] <= mask);
                let a = c.numerator * (common / c.denominator);
                for (r, &v) in sum.iter_mut().zip(&pivot_columns[i]) {
                    *r += a * i128::from(v);
                }
            }
            assert!(
                sum.iter()
                    .zip(goal)
                    .all(|(&x, y)| x == common * i128::from(y))
            );
        }
    })
    .unwrap();
}
#[test]
#[ignore = "all 6,444,544 binary columns in degree nine"]
fn ordinary_degree_nine() {
    reconstruct_all(9);
}

#[test]
fn ordinary_basis_pivots_and_reconstruction() {
    use canonicalisation::quartic::{MonomialError, reduce};
    for n in 0..=if cfg!(debug_assertions) { 6 } else { 8 } {
        reconstruct_all(n);
    }
    let square = reduce(&[4, 7, 5, 6, 0, 2, 3, 1]).unwrap();
    let (b, c) = square.monomials().unwrap();
    assert_eq!(b.masks(), &[0]);
    assert_eq!((c[0].numerator, c[0].denominator), (-1, 2));
    assert_eq!(b.coordinates(&[0, 2]).unwrap(), c);
    assert!(b.coordinates(&[0, 3]).is_none());
    let larger = reduce(&(0..40).map(|i| i ^ 1).collect::<Vec<_>>()).unwrap();
    assert_eq!(larger.monomials().unwrap_err(), MonomialError::Degree(10));
}
