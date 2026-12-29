//! Independent centre calculation using all commutators of basis arrows.
//! No restriction to loops, conjugacy classes, or regular classes is used
//! in the matrix calculation.

use canonicalisation::pointed::{Basis, Error, Group, Module, Phase};

const Z: Phase = Phase::ZERO;
const M: Phase = Phase::HALF;
const P: i64 = 37;

fn table(n: usize, op: impl Fn(usize, usize) -> usize) -> Group {
    Group::new((0..n).map(|a| (0..n).map(|b| op(a, b)).collect()).collect()).unwrap()
}

// 2 has exact order 36 modulo 37. All turns in these examples have order dividing 36.
fn unit(p: Phase) -> i64 {
    let (a, b) = p.fraction();
    assert_eq!(36 % b, 0);
    (0..36 / b * a).fold(1, |x, _| 2 * x % P)
}

fn rank(mut rows: Vec<Vec<i64>>, n: usize) -> usize {
    let mut r = 0;
    for j in 0..n {
        let Some(k) = (r..rows.len()).find(|&k| rows[k][j] % P != 0) else {
            continue;
        };
        rows.swap(k, r);
        let pivot = rows[r].clone();
        for row in &mut rows[r + 1..] {
            let b = row[j];
            if b != 0 {
                for (entry, &a) in row.iter_mut().zip(&pivot) {
                    *entry = (*entry * pivot[j] - a * b) % P;
                }
            }
        }
        r += 1;
    }
    r
}

fn oracle(m: &Module) -> usize {
    let a = m.action();
    let g = a.group().order();
    let n = g * a.objects();
    let index = |v: Basis| v.source * g + v.degree;
    let arrow = |i| Basis {
        source: i / g,
        degree: i % g,
    };
    // Rows of the equations z eᵢ − eᵢ z = 0 in the full groupoid algebra.
    let mut rows = vec![vec![0; n]; n * n];
    let arrows = (0..n).map(arrow).collect::<Vec<_>>();
    for (i, &a) in arrows.iter().enumerate() {
        for (j, &b) in arrows.iter().enumerate() {
            for (p, q, sign) in [(b, a, 1), (a, b, -1)] {
                match m.compose(p, q) {
                    Ok((c, t)) => rows[i * n + index(c)][j] += sign * unit(t),
                    Err(Error::NotComposable) => (),
                    other => panic!("unexpected product {other:?}"),
                }
            }
        }
    }
    let view = m.inertia().unwrap();
    let centre = view.centre().unwrap();
    let replay = view.replay(centre.certificate().clone()).unwrap().unwrap();
    assert_eq!(replay, centre);
    assert_eq!(m.centre().unwrap(), centre);
    let mut seen = vec![false; n];
    for column in centre.basis() {
        assert_eq!(column[0].1, Z);
        for &(v, _) in column {
            assert!(!seen[index(v)]);
            seen[index(v)] = true;
        }
        for row in &rows {
            let s: i64 = column.iter().map(|&(v, t)| row[index(v)] * unit(t)).sum();
            assert_eq!(s % P, 0);
        }
    }
    for w in centre.obstructions() {
        let Basis { source, degree } = w.loop_arrow;
        assert_eq!(m.commutator(source, degree, w.degree), Ok(w.phase));
        assert_ne!(w.phase, Z);
        assert!(!seen[index(w.loop_arrow)]);
    }
    let dim = n - rank(rows, n);
    assert_eq!(dim, centre.dimension());
    dim
}

#[test]
fn all_klein_multiplications() {
    let group = table(4, |i, j| i ^ j);
    let mut counts = [0; 5];
    let base = group.projective(vec![Z; 16]).unwrap();
    for mask in 0..512 {
        let mut table = vec![Z; 16];
        for i in 0..9 {
            if mask & (1 << i) != 0 {
                table[4 * (i / 3 + 1) + (i % 3 + 1)] = M;
            }
        }
        if let Ok(module) = group.projective(table) {
            let dim = oracle(&module);
            counts[dim] += 1;
            assert_eq!(base.relative_centre(&module), module.centre());
            assert_eq!(module.relative_centre(&module), base.centre());
            assert_eq!(module.centre().unwrap().obstructions().len(), 4 - dim);
        }
    }
    assert_eq!(counts, [0, 8, 0, 0, 8]);
}

#[test]
fn thirds_and_a_nontrivial_twist() {
    let g = table(9, |a, b| (a % 3 + b % 3) % 3 + 3 * ((a / 3 + b / 3) % 3));
    let m = g
        .projective(
            (0..81)
                .map(|i| Phase::new((i / 9 % 3) * (i % 9 / 3), 3).unwrap())
                .collect(),
        )
        .unwrap();
    assert_eq!(oracle(&m), 1);
    let view = m.inertia().unwrap();
    let mut proof = view.centre().unwrap().certificate().clone();
    proof.nodes[1].witness = None;
    assert_eq!(view.replay(proof), Ok(None));
}

#[test]
fn s3_conjugacy_and_a_mixed_action_with_a_gauge() {
    let g = table(6, |a, b| {
        (a % 3 + if a >= 3 { 3 - b % 3 } else { b % 3 }) % 3 + 3 * ((a / 3) ^ (b / 3))
    });
    let point = g.projective(vec![Z; 36]).unwrap();
    assert_eq!(oracle(&point), 3);
    let sizes: Vec<_> = point
        .centre()
        .unwrap()
        .basis()
        .iter()
        .map(Vec::len)
        .collect();
    assert_eq!(sizes, vec![1, 2, 3]);
    // One fixed object, one orbit with three isotropy arrows per object.
    let a = g
        .action(vec![
            vec![0; 6],
            vec![1, 1, 1, 2, 2, 2],
            vec![2, 2, 2, 1, 1, 1],
        ])
        .unwrap();
    let m = a.module(&g.untwisted().unwrap(), vec![Z; 108]).unwrap();
    assert_eq!(oracle(&m), 6);
    let gauge: Vec<_> = (0..18)
        .map(|k| {
            if k % 6 == 0 {
                Z
            } else {
                Phase::new(k * k, 9).unwrap()
            }
        })
        .collect();
    let changed = m.regauge(&gauge).unwrap();
    assert_eq!(oracle(&changed), 6);
    let left = m.centre().unwrap();
    let right = changed.centre().unwrap();
    let b = |v: Basis| gauge[6 * v.source + v.degree];
    assert_ne!(left.basis(), right.basis());
    for (old, new) in left.basis().iter().zip(right.basis()) {
        assert_eq!(old.len(), new.len());
        let root = b(old[0].0);
        for (&(v, t), &(w, s)) in old.iter().zip(new) {
            assert_eq!(v, w);
            assert_eq!(
                t.checked_add(root).unwrap().checked_add(b(v).inverse()),
                Ok(s)
            );
        }
    }
    assert_eq!(point.relative_centre(&m), Err(Error::Incompatible));
}

#[test]
fn a_common_ambient_anomaly_cancels_in_the_difference() {
    let g = table(2, |a, b| a ^ b);
    let mut w = vec![Z; 8];
    w[7] = M;
    let omega = g.associator(w.clone()).unwrap();
    let a = g.regular();
    let m = a.module(&omega, w).unwrap();
    let base = a.module(&g.untwisted().unwrap(), vec![Z; 8]).unwrap();
    let n = m.regauge(&[Z, M, Z, Phase::new(1, 3).unwrap()]).unwrap();
    assert_eq!(m.centre(), Err(Error::Incompatible));
    assert_eq!(m.relative_inertia(&base), Err(Error::Incompatible));
    assert_eq!(m.relative_centre(&n).unwrap().dimension(), oracle(&base));
    assert_eq!(m.relative_centre(&m), base.centre());
}
