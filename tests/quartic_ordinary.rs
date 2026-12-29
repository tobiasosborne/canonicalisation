//! Contractions independent modulo two, compared with the defining
//! relations, with every expansion and with the rational elimination.
use canonicalisation::quartic::{Fraction, Topology, reduce, visit};

/// Slot permutations of one vertex that generate the monomial symmetries of
/// a curvature tensor, with their signs.
const LOCAL: [([usize; 4], i64); 2] = [([1, 0, 2, 3], -1), ([2, 3, 0, 1], 1)];

const P: i64 = 2_147_483_629;

fn power(mut a: i64, mut e: i64) -> i64 {
    let mut out = 1;
    while e > 0 {
        if e & 1 == 1 {
            out = out * a % P;
        }
        a = a * a % P;
        e >>= 1;
    }
    out
}

/// Rank modulo a large prime, by dense elimination without pivoting tricks.
fn rank(mut rows: Vec<Vec<i64>>) -> usize {
    let width = rows.first().map_or(0, Vec::len);
    let mut k = 0;
    for x in 0..width {
        let Some(j) = (k..rows.len()).find(|&j| rows[j][x] != 0) else {
            continue;
        };
        rows.swap(k, j);
        let scale = power(rows[k][x], P - 2);
        let pivot = rows[k].iter().map(|&a| a * scale % P).collect::<Vec<_>>();
        for row in &mut rows[k + 1..] {
            let v = row[x];
            if v != 0 {
                for (a, &b) in row.iter_mut().zip(&pivot) {
                    *a = (*a + (P - v) * b) % P;
                }
            }
        }
        k += 1;
    }
    k
}

/// Apply a slot permutation to a mate word.
fn relabel(mates: &[usize], p: &[usize]) -> Vec<usize> {
    let mut out = vec![0; mates.len()];
    for (i, &j) in mates.iter().enumerate() {
        out[p[i]] = p[j];
    }
    out
}

fn at_vertex(size: usize, v: usize, local: [usize; 4]) -> Vec<usize> {
    let mut p = (0..size).collect::<Vec<_>>();
    for (i, j) in local.into_iter().enumerate() {
        p[4 * v + i] = 4 * v + j;
    }
    p
}

/// All mate words reachable from one of them, as an index.
fn orbit(start: Vec<usize>) -> std::collections::HashMap<Vec<usize>, usize> {
    let size = start.len();
    let n = size / 4;
    let mut moves = Vec::new();
    for v in 0..n {
        moves.push(at_vertex(size, v, [1, 0, 2, 3]));
        moves.push(at_vertex(size, v, [1, 2, 3, 0]));
        if v > 0 {
            let mut p = (0..size).collect::<Vec<_>>();
            for i in 0..4 {
                p.swap(4 * v - 4 + i, 4 * v + i);
            }
            moves.push(p);
        }
    }
    let mut index = std::collections::HashMap::from([(start.clone(), 0)]);
    let mut todo = vec![start];
    while let Some(x) = todo.pop() {
        for p in &moves {
            let y = relabel(&x, p);
            let next = index.len();
            if !index.contains_key(&y) {
                index.insert(y.clone(), next);
                todo.push(y);
            }
        }
    }
    index
}

/// Impose only the literal relations on literal mate words. No pairing
/// labels, frequencies or graph automorphisms occur in this oracle.
fn check_against_relations(g: &Topology, masks: &[usize]) {
    let n = g.degree();
    let size = 4 * n;
    let index = orbit(g.mates());
    let mut parent = (0..index.len()).map(|i| (i, 1i64)).collect::<Vec<_>>();
    let mut zero = vec![false; index.len()];
    fn find(parent: &mut [(usize, i64)], i: usize) -> (usize, i64) {
        let (j, s) = parent[i];
        if i == j {
            return (i, 1);
        }
        let (r, t) = find(parent, j);
        parent[i] = (r, s * t);
        (r, s * t)
    }
    // Relations with two terms, by signed union and find.
    for (x, &i) in &index {
        let mut images = Vec::new();
        for v in 0..n {
            for (local, sign) in LOCAL {
                images.push((relabel(x, &at_vertex(size, v, local)), sign));
            }
            if v > 0 {
                let mut p = (0..size).collect::<Vec<_>>();
                for s in 0..4 {
                    p.swap(4 * v - 4 + s, 4 * v + s);
                }
                images.push((relabel(x, &p), 1));
            }
        }
        for (y, sign) in images {
            let (a, s) = find(&mut parent, i);
            let (b, t) = find(&mut parent, index[&y]);
            if a != b {
                parent[a] = (b, s * t * sign);
                zero[b] |= zero[a];
            } else if s != t * sign {
                zero[a] = true;
            }
        }
    }
    let roots = (0..index.len())
        .filter(|&i| parent[i].0 == i && !zero[i])
        .collect::<Vec<_>>();
    let mut column = |x: &[usize], row: &mut [i64]| {
        let (r, s) = find(&mut parent, index[x]);
        if let Ok(k) = roots.binary_search(&r) {
            row[k] = (row[k] + s + P) % P;
        }
    };
    // The cyclic identity on the last three slots of every vertex.
    let mut rows = std::collections::BTreeSet::new();
    for x in index.keys() {
        for v in 0..n {
            let turn = at_vertex(size, v, [0, 3, 1, 2]);
            let y = relabel(x, &turn);
            let mut row = vec![0; roots.len()];
            for word in [x.as_slice(), &y, &relabel(&y, &turn)] {
                column(word, &mut row);
            }
            if row.iter().any(|&a| a != 0) {
                rows.insert(row);
            }
        }
    }
    let mut rows = rows.into_iter().collect::<Vec<_>>();
    let relations = rank(rows.clone());
    assert_eq!(roots.len() - relations, masks.len(), "{:?}", g.mates());
    for &mask in masks {
        let mut row = vec![0; roots.len()];
        column(&g.monomial(mask).unwrap(), &mut row);
        rows.push(row);
    }
    // Adding the chosen words fills the whole space.
    assert_eq!(rank(rows), roots.len(), "{:?}", g.mates());
}

#[test]
fn literal_relations() {
    let limit = if cfg!(debug_assertions) { 2 } else { 3 };
    for n in 0..=limit {
        visit(n, |g| {
            check_against_relations(g, &g.curvature_basis().ordinary_masks());
        })
        .unwrap();
    }
}

fn digits(n: usize, mask: usize) -> Vec<u8> {
    (0..n).map(|i| ((mask >> i) & 1) as u8).collect()
}

fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

/// Expand coefficients on the selected contractions with a common denominator.
fn expands(columns: &[Vec<i32>], coefficients: &[Fraction], goal: &[i32]) -> bool {
    let common = coefficients
        .iter()
        .fold(1, |a, c| a / gcd(a, c.denominator) * c.denominator);
    goal.iter().enumerate().all(|(i, &x)| {
        let sum = coefficients
            .iter()
            .zip(columns)
            .map(|(c, column)| c.numerator * (common / c.denominator) * i128::from(column[i]))
            .sum::<i128>();
        sum == common * i128::from(x)
    })
}

#[test]
fn every_word_expands_with_odd_denominators() {
    let limit = if cfg!(debug_assertions) { 5 } else { 7 };
    for n in 0..=limit {
        visit(n, |g| {
            let f = g.curvature_basis();
            let b = f.ordinary_basis();
            assert_eq!(b.masks(), f.ordinary_masks());
            assert_eq!(b.masks().len(), f.dimension());
            assert!(b.masks().windows(2).all(|p| p[0] < p[1]));
            assert!(b.coordinates(&vec![0; n + 1]).is_none());
            assert!(b.solve(&vec![0; f.dimension() + 1]).is_err());
            let columns = b
                .masks()
                .iter()
                .map(|&mask| f.coordinates(&digits(n, mask)).unwrap())
                .collect::<Vec<_>>();
            for mask in 0..1 << n {
                let word = digits(n, mask);
                let c = b.coordinates(&word).unwrap().unwrap();
                assert!(c.iter().all(|c| c.denominator > 0
                    && c.denominator % 2 == 1
                    && gcd(c.numerator, c.denominator) == 1));
                assert!(expands(&columns, &c, &f.coordinates(&word).unwrap()));
                // Modulo two only earlier masks occur. This is the first
                // choice in the lexicographic order.
                for (c, &m) in c.iter().zip(b.masks()) {
                    assert!(m <= mask || c.numerator % 2 == 0);
                }
            }
        })
        .unwrap();
    }
}

#[test]
fn square_and_crossed_contractions() {
    let square = reduce(&[4, 5, 6, 7, 0, 1, 2, 3]).unwrap();
    let (masks, c) = square.ordinary().unwrap();
    assert_eq!(masks, [1]);
    assert_eq!((c[0].numerator, c[0].denominator), (-2, 1));
    let zero = reduce(&[1, 0, 3, 2]).unwrap();
    let (masks, c) = zero.ordinary().unwrap();
    assert_eq!(masks, [1]);
    assert_eq!(c[0].numerator, 0);
    let unit = reduce(&[]).unwrap();
    let (masks, c) = unit.ordinary().unwrap();
    assert_eq!(masks, [0]);
    assert_eq!((c[0].numerator, c[0].denominator), (1, 1));
}

/// A larger prime sees the same rank, so nothing is special about two except
/// the choice of columns.
#[test]
fn chosen_columns_have_full_rank_at_another_prime() {
    let limit = if cfg!(debug_assertions) { 6 } else { 8 };
    for n in 0..=limit {
        visit(n, |g| {
            let f = g.curvature_basis();
            let rows = f
                .ordinary_masks()
                .into_iter()
                .map(|mask| {
                    let column = f.coordinates(&digits(n, mask)).unwrap();
                    column.into_iter().map(|a| (i64::from(a) + P) % P).collect()
                })
                .collect::<Vec<_>>();
            assert_eq!(rank(rows), f.dimension());
        })
        .unwrap();
    }
}
