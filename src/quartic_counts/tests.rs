use std::collections::BTreeMap;

use super::*;

const IRREDUCIBLE: [[u32; 5]; 5] = [
    [1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0],
    [0, 0, 0, 1, 0],
    [0, 0, 0, 0, 1],
];

fn values(list: &[Natural]) -> Vec<u128> {
    list.iter().map(|n| n.to_u128().unwrap()).collect()
}

/// Lists every matching of `slots` slots as a table of partners.
fn all_matchings(slots: usize) -> Vec<Vec<usize>> {
    fn extend(partial: &mut Vec<usize>, output: &mut Vec<Vec<usize>>) {
        let Some(first) = partial.iter().position(|&mate| mate == usize::MAX) else {
            output.push(partial.clone());
            return;
        };
        for second in first + 1..partial.len() {
            if partial[second] == usize::MAX {
                partial[first] = second;
                partial[second] = first;
                extend(partial, output);
                partial[first] = usize::MAX;
                partial[second] = usize::MAX;
            }
        }
    }
    let mut output = Vec::new();
    extend(&mut vec![usize::MAX; slots], &mut output);
    output
}

/// Counts orbits by flooding along generators, as (all, loop-free, connected).
fn orbits(n: usize, slot_symmetry: bool) -> [u128; 3] {
    let mut generators: Vec<Vec<usize>> = Vec::new();
    if slot_symmetry {
        for slot in (0..4 * n).filter(|slot| slot % 4 != 3) {
            let mut swap: Vec<usize> = (0..4 * n).collect();
            swap.swap(slot, slot + 1);
            generators.push(swap);
        }
    }
    for v in 1..n {
        let mut swap: Vec<usize> = (0..4 * n).collect();
        for slot in 0..4 {
            swap.swap(4 * v + slot, 4 * v + slot - 4);
        }
        generators.push(swap);
    }

    let matchings = all_matchings(4 * n);
    let index: BTreeMap<&[usize], usize> = matchings
        .iter()
        .enumerate()
        .map(|(index, matching)| (matching.as_slice(), index))
        .collect();
    let mut seen = vec![false; matchings.len()];
    let mut totals = [0; 3];
    for (root, matching) in matchings.iter().enumerate() {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        let mut stack = vec![root];
        while let Some(current) = stack.pop() {
            for g in &generators {
                let mut image = vec![0; 4 * n];
                for (slot, &mate) in matchings[current].iter().enumerate() {
                    image[g[slot]] = g[mate];
                }
                let next = index[image.as_slice()];
                if !std::mem::replace(&mut seen[next], true) {
                    stack.push(next);
                }
            }
        }

        totals[0] += 1;
        let loops = (0..4 * n).any(|slot| slot / 4 == matching[slot] / 4);
        totals[1] += u128::from(!loops);
        let mut reached = vec![false; n];
        let mut stack = vec![0];
        while let Some(v) = stack.pop() {
            if !std::mem::replace(&mut reached[v], true) {
                stack.extend((4 * v..4 * v + 4).map(|slot| matching[slot] / 4));
            }
        }
        totals[2] += u128::from(reached.iter().all(|&r| r));
    }
    totals
}

#[test]
fn scalar_counts_agree_with_orbit_enumeration() {
    let scalar = counts(&Vertex::SCALAR, 3).unwrap();
    let loop_free = counts(&Vertex::SCALAR.without_loops(), 3).unwrap();
    // The regular representation makes the slots of each vertex distinct.
    let regular = Vertex::from_multiplicities([1, 3, 2, 3, 1]);
    assert_eq!(regular.local_dimension(), 24);
    let distinct = counts(&regular, 3).unwrap();
    let distinct_loop_free = counts(&regular.without_loops(), 3).unwrap();
    for n in 1..=3 {
        let [all, without_loops, connected] = orbits(n, true);
        assert_eq!(values(scalar.all())[n], all);
        assert_eq!(values(scalar.connected())[n], connected);
        assert_eq!(values(loop_free.all())[n], without_loops);

        let [all, without_loops, connected] = orbits(n, false);
        assert_eq!(values(distinct.all())[n], all);
        assert_eq!(values(distinct.connected())[n], connected);
        assert_eq!(values(distinct_loop_free.all())[n], without_loops);
    }
}

#[test]
fn engine_agrees_with_class_sum_for_every_slot_symmetry() {
    let mixtures = [[1, 0, 1, 0, 0], [0, 2, 0, 1, 3]];
    for multiplicities in IRREDUCIBLE.into_iter().chain(mixtures) {
        let vertex = Vertex::from_multiplicities(multiplicities);
        for vertex in [vertex, vertex.without_loops()] {
            let result = counts(&vertex, 6).unwrap();
            for (n, count) in result.all().iter().enumerate() {
                assert_eq!(*count, count_by_classes(&vertex, n), "{vertex:?} at {n}");
            }
        }
    }
}

#[test]
fn small_tables() {
    let table = |vertex| {
        let result = counts(&vertex, 12).unwrap();
        (values(result.all()), values(result.connected()))
    };
    let (all, connected) = table(Vertex::SCALAR);
    assert_eq!(all[..10], [1, 1, 3, 7, 20, 56, 187, 654, 2705, 12587]);
    assert_eq!(all[10..], [67902, 417065, 2897432]);
    assert_eq!(connected[..9], [0, 1, 2, 4, 10, 28, 97, 359, 1635]);

    let (all, connected) = table(Vertex::RIEMANN);
    assert_eq!(all[..8], [1, 1, 3, 8, 26, 90, 409, 2246]);
    assert_eq!(all[10], 1677445);
    assert_eq!(all[12], 309771466);
    assert_eq!(connected[..8], [0, 1, 2, 5, 15, 54, 270, 1639]);

    let (all, connected) = table(Vertex::WEYL);
    assert_eq!(all[..8], [1, 0, 1, 2, 7, 19, 89, 437]);
    assert_eq!(connected[..8], [0, 0, 1, 2, 6, 17, 79, 406]);
}

/// The last terms published in OEIS A129429, A085549, A129418 and A129417.
#[test]
fn published_scalar_counts() {
    let with_loops = counts(&Vertex::SCALAR, 40).unwrap();
    assert_eq!(
        with_loops.all()[40].to_string(),
        "16465134374453300414162641628783193054898"
    );
    assert_eq!(
        with_loops.connected()[40].to_string(),
        "15780547371054218072461477873909512647353"
    );
    let loop_free = counts(&Vertex::SCALAR.without_loops(), 25).unwrap();
    assert_eq!(values(loop_free.all())[25], 11821525310570525197);
    assert_eq!(values(loop_free.connected())[25], 11768987500655142988);
}

#[test]
fn curvature_at_one_hundred() {
    let result = counts(&Vertex::RIEMANN, 100).unwrap();
    assert_eq!(
        result.all()[100].to_string(),
        "66003393970887330703734954203119128417281499363710801820693976970619358969260\
         1242724343646252338297630220730290138607003451646083507486830408191044395165008241073114122"
    );
    assert_eq!(
        result.connected()[100].to_string(),
        "65495582458681622302405218822440808958954432569229553693521294317055615033067\
         4646759824738125943789589930432808885831640089414724220581581082957698549105824645911040166"
    );
}

/// Takes seconds with optimisation and minutes without it.
#[test]
#[ignore = "run with cargo test --release -- --ignored"]
fn scalar_at_one_hundred() {
    let threads = NonZeroUsize::new(3).unwrap();
    let result = counts_with_threads(&Vertex::SCALAR, 100, threads).unwrap();
    assert_eq!(
        result.all()[100].to_string(),
        "21265691064458244663592056794554248753690173876023885792194128191166404412505545\
         938695579097462474974517586474446647281901037101813183815989"
    );
    assert_eq!(
        result.connected()[100].to_string(),
        "2093356332129265156443940369532069117877777215549429818130922577015121890793983\
         8496476096368983628726256043767583339672387709705989783924314"
    );
}

#[test]
fn degree_limits_and_threads() {
    let nothing = counts(&Vertex::SCALAR, 0).unwrap();
    assert_eq!(values(nothing.all()), [1]);
    assert_eq!(values(nothing.connected()), [0]);
    assert_eq!(
        counts(&Vertex::SCALAR, MAX_DEGREE + 1),
        Err(DegreeTooLarge {
            degree: MAX_DEGREE + 1
        })
    );
    let zero = counts(&Vertex::from_multiplicities([0; 5]), 3).unwrap();
    assert_eq!(values(zero.all()), [1, 0, 0, 0]);

    let threads = NonZeroUsize::new(4).unwrap();
    assert_eq!(
        counts(&Vertex::WEYL, 25).unwrap(),
        counts_with_threads(&Vertex::WEYL, 25, threads).unwrap()
    );
}

#[test]
fn code_bound_covers_the_counts() {
    // One vertex has the single code of two loops.
    assert_eq!(upper_bound(&Vertex::SCALAR, 1).to_u128(), Some(1));
    // The first slot closes in one way or opens the second vertex. Each case
    // has four completions.
    assert_eq!(upper_bound(&Vertex::SCALAR, 2).to_u128(), Some(8));
    for vertex in [Vertex::SCALAR, Vertex::RIEMANN] {
        for n in 0..=8 {
            assert!(count_by_classes(&vertex, n) <= upper_bound(&vertex, n));
        }
    }
}

#[test]
fn natural_arithmetic() {
    let mut factorial = Natural::one();
    for i in 1..=30 {
        factorial.mul_add_small(i, 0);
    }
    assert_eq!(factorial.to_string(), "265252859812191058636308480000000");
    assert_eq!(format!("{:>5}", Natural::from(12)), "   12");

    let square = factorial.product(&factorial);
    let mut quotient = square.clone();
    for i in 1..=30 {
        assert_eq!(quotient.div_rem_small(i), 0);
    }
    assert_eq!(quotient, factorial);
    assert_eq!(square.to_u128(), None);
    assert!(square > factorial);

    let difference = square.checked_sub(&factorial).unwrap();
    let mut sum = difference.clone();
    sum.add_assign(&factorial);
    assert_eq!(sum, square);
    assert_eq!(factorial.checked_sub(&square), None);
    assert!(square.checked_sub(&square).unwrap().is_zero());
    assert_eq!(Natural::from(u64::MAX).to_u128(), Some(u64::MAX.into()));
}
