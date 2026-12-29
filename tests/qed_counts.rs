use std::num::NonZeroUsize;

use canonicalisation::qed_counts::{
    Boundary, CountError, Counts, LoopRule, MAX_LEGS, MAX_LOOPS, Natural, Parity, counts,
    counts_by_closed_loops, counts_by_closed_loops_with_threads, counts_with_threads,
};

const RULES: [LoopRule; 2] = [LoopRule::All, LoopRule::Furry];

fn boundary(fermion_lines: usize, photons: usize) -> Boundary {
    Boundary {
        fermion_lines,
        photons,
    }
}

fn totals(parts: &[Parity]) -> Vec<Natural> {
    parts.iter().map(Parity::total).collect()
}

fn naturals(values: &[u64]) -> Vec<Natural> {
    values.iter().map(|&n| n.into()).collect()
}

fn times(value: &Natural, factor: usize) -> Natural {
    value * &(factor as u64).into()
}

/// Enumeration from the definition. Vertices are labelled, every contraction
/// is constructed and every edge is cut.
mod contractions {
    use super::{Boundary, LoopRule};

    /// Contractions of `vertices` labelled vertices.
    pub fn number(boundary: Boundary, vertices: usize) -> u64 {
        let ends = (vertices + boundary.fermion_lines) as u64;
        let photons = (vertices + boundary.photons) as u64;
        (1..=ends).product::<u64>() * (1..photons).step_by(2).product::<u64>()
    }

    /// Numbers of connected and of proper diagrams, by closed fermion loops.
    pub fn census(boundary: Boundary, vertices: usize, rule: LoopRule) -> [Vec<u64>; 2] {
        let mut counts = [vec![0; vertices + 1], vec![0; vertices + 1]];
        let photons = pairings((0..vertices + boundary.photons).collect());
        let ends = vertices + boundary.fermion_lines;
        let mut order: Vec<usize> = (0..ends).collect();
        permutations(&mut order, 0, &mut |next| {
            let loops = closed_loops(next, vertices);
            if rule == LoopRule::Furry && loops.iter().any(|len| len % 2 == 1) {
                return;
            }
            // Nodes are vertices, sources, sinks and external photons.
            let sink = |end: usize| {
                if end < vertices {
                    end
                } else {
                    end + ends - vertices
                }
            };
            let fermions = next.iter().enumerate().map(|(a, &b)| (a, sink(b)));
            for pairs in &photons {
                let leg = |end: usize| {
                    if end < vertices {
                        end
                    } else {
                        end + 2 * boundary.fermion_lines
                    }
                };
                let photons = pairs.iter().map(|&(a, b)| (leg(a), leg(b)));
                let edges: Vec<(usize, usize)> = fermions.clone().chain(photons).collect();
                let nodes = vertices + 2 * boundary.fermion_lines + boundary.photons;
                if !connected(nodes, &edges, None) {
                    continue;
                }
                counts[0][loops.len()] += 1;
                let bridge = (0..edges.len()).any(|cut| {
                    let (a, b) = edges[cut];
                    a < vertices && b < vertices && !connected(nodes, &edges, Some(cut))
                });
                if !bridge {
                    counts[1][loops.len()] += 1;
                }
            }
        });
        let names: u64 = (1..=vertices as u64).product();
        for value in counts.iter_mut().flatten() {
            assert_eq!(*value % names, 0, "a connected diagram has a symmetry");
            *value /= names;
        }
        counts
    }

    /// Lengths of the cycles that avoid the external ends.
    fn closed_loops(next: &[usize], vertices: usize) -> Vec<usize> {
        let mut seen = vec![false; next.len()];
        let mut follow = |start: usize| {
            let mut len = 0;
            let mut end = start;
            while !std::mem::replace(&mut seen[end], true) {
                len += 1;
                end = next[end];
            }
            len
        };
        for source in vertices..next.len() {
            follow(source);
        }
        (0..vertices).map(follow).filter(|&len| len > 0).collect()
    }

    fn connected(nodes: usize, edges: &[(usize, usize)], cut: Option<usize>) -> bool {
        // Bit n of `reached` stands for node n.
        let mut reached = 1_u32;
        loop {
            let before = reached;
            for (index, &(a, b)) in edges.iter().enumerate() {
                if reached & (1 << a | 1 << b) != 0 && Some(index) != cut {
                    reached |= 1 << a | 1 << b;
                }
            }
            if reached == before {
                return reached.count_ones() as usize == nodes;
            }
        }
    }

    fn permutations(items: &mut [usize], fixed: usize, visit: &mut impl FnMut(&[usize])) {
        if fixed == items.len() {
            return visit(items);
        }
        for index in fixed..items.len() {
            items.swap(fixed, index);
            permutations(items, fixed + 1, visit);
            items.swap(fixed, index);
        }
    }

    fn pairings(mut ends: Vec<usize>) -> Vec<Vec<(usize, usize)>> {
        let Some(last) = ends.pop() else {
            return vec![Vec::new()];
        };
        let mut found = Vec::new();
        for index in 0..ends.len() {
            let mut rest = ends.clone();
            let mate = rest.remove(index);
            for mut pairs in pairings(rest) {
                pairs.push((mate, last));
                found.push(pairs);
            }
        }
        found
    }
}

/// Compares with the enumeration in every order with at most `limit`
/// contractions. Returns the number of orders that have vertices.
fn compare_with_enumeration(rule: LoopRule, limit: u64) -> usize {
    let mut compared = 0;
    for (lines, photons) in (0..4).flat_map(|f| (0..6).map(move |p| (f, p))).skip(1) {
        let boundary = boundary(lines, photons);
        let small = |loops: &usize| {
            let vertices = boundary.vertices(*loops);
            vertices.is_none_or(|n| contractions::number(boundary, n) <= limit)
        };
        let Some(max_loops) = (0..).take_while(small).last() else {
            continue;
        };
        let table = counts_by_closed_loops(boundary, rule, max_loops).unwrap();
        for loops in 0..=max_loops {
            let expected = match boundary.vertices(loops) {
                Some(vertices) => {
                    compared += 1;
                    contractions::census(boundary, vertices, rule)
                }
                None => [vec![0], vec![0]],
            };
            for (expected, found) in expected.iter().zip([table.connected(), table.proper()]) {
                assert_eq!(found[loops].len(), loops + 1);
                // More closed loops than loops is impossible.
                let len = expected.len().max(loops + 1);
                let pad = |list: Vec<Natural>| {
                    let mut list = list;
                    list.resize(len, Natural::zero());
                    list
                };
                assert_eq!(
                    pad(found[loops].clone()),
                    pad(naturals(expected)),
                    "{boundary:?} {rule:?} {loops}"
                );
            }
        }
    }
    compared
}

#[test]
fn enumeration_with_all_loops() {
    assert_eq!(compare_with_enumeration(LoopRule::All, 80_000), 26);
}

#[test]
fn enumeration_with_furry() {
    assert_eq!(compare_with_enumeration(LoopRule::Furry, 80_000), 26);
}

/// Up to 604800 contractions for each case.
#[test]
#[ignore = "slow without optimisation"]
fn larger_enumeration() {
    for rule in RULES {
        assert_eq!(compare_with_enumeration(rule, 700_000), 34);
    }
}

#[test]
fn published_sequences() {
    // P. Cvitanović, B. Lautrup and R. B. Pearson, Phys. Rev. D 18 (1978) 1939.
    // OEIS A005411, A005412 and A005413.
    let propagator = [1, 4, 25, 208, 2146, 26_368, 375_733, 6_092_032, 110_769_550];
    let self_energy = [1, 3, 18, 153, 1638, 20_898, 307_908, 5_134_293];
    let vertex = [1, 1, 7, 72, 891, 12_672, 202_770, 3_602_880, 70_425_747];
    for (lines, photons) in [(1, 0), (0, 2)] {
        let table = counts(boundary(lines, photons), LoopRule::Furry, 9).unwrap();
        assert_eq!(totals(table.connected())[1..], naturals(&propagator));
        assert_eq!(totals(table.proper())[1..9], naturals(&self_energy));
    }
    let table = counts(boundary(1, 1), LoopRule::Furry, 8).unwrap();
    assert_eq!(totals(table.proper()), naturals(&vertex));
}

#[test]
fn compton_and_two_electron_tables() {
    let table = counts(boundary(1, 2), LoopRule::All, 5).unwrap();
    let proper = [0, 2, 36, 600, 10_584, 200_880];
    assert_eq!(totals(table.proper()), naturals(&proper));
    let table = counts(boundary(2, 0), LoopRule::All, 5).unwrap();
    let connected = [2, 26, 330, 4546, 69_154, 1_162_266];
    assert_eq!(totals(table.connected()), naturals(&connected));
}

/// Without a condition on the closed loops, the vertex of an external photon
/// can be inserted on any fermion edge. It keeps a proper diagram proper unless
/// that edge is an external leg.
#[test]
fn insertion_of_an_external_photon() {
    let max_loops = 12;
    for (lines, photons) in [(0, 1), (0, 2), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)] {
        let [before, after] = [photons, photons + 1].map(|photons| {
            counts_by_closed_loops(boundary(lines, photons), LoopRule::All, max_loops).unwrap()
        });
        for loops in 0..=max_loops {
            let Some(vertices) = boundary(lines, photons).vertices(loops) else {
                continue;
            };
            let scale = |list: &[Natural], edges| -> Vec<Natural> {
                list.iter().map(|n| times(n, edges)).collect()
            };
            assert_eq!(
                after.connected()[loops],
                scale(&before.connected()[loops], vertices + lines)
            );
            // The external legs of a proper diagram are 2 * lines distinct edges.
            let internal = (vertices + lines).saturating_sub(2 * lines);
            assert_eq!(
                after.proper()[loops],
                scale(&before.proper()[loops], internal)
            );
        }
    }
}

/// Diagrams without closed fermion loops do not depend on the rule.
#[test]
fn quenched_diagrams_agree() {
    for (lines, photons) in [(1, 0), (1, 3), (2, 1), (3, 2)] {
        let [all, furry] =
            RULES.map(|rule| counts_by_closed_loops(boundary(lines, photons), rule, 9).unwrap());
        for (all, furry) in (all.connected().iter().zip(furry.connected()))
            .chain(all.proper().iter().zip(furry.proper()))
        {
            assert_eq!(all[0], furry[0]);
            assert!(all.iter().zip(furry).all(|(all, furry)| all >= furry));
        }
    }
    // Every tree-like photon line is a bridge, so there is no proper diagram
    // at tree level apart from the vertex.
    for (lines, photons) in [(1, 1), (1, 2), (2, 0), (2, 3), (4, 1)] {
        let table = counts(boundary(lines, photons), LoopRule::All, 0).unwrap();
        let expected = Natural::from(u64::from((lines, photons) == (1, 1)));
        assert_eq!(table.proper()[0].total(), expected);
        assert!(!table.connected()[0].even.is_zero());
    }
}

#[test]
fn both_resolutions_agree() {
    let check = |parity: Counts<Parity>, loops: Counts<Vec<Natural>>| {
        for (parity, loops) in (parity.connected().iter().zip(loops.connected()))
            .chain(parity.proper().iter().zip(loops.proper()))
        {
            let mut sums = [Natural::zero(), Natural::zero()];
            for (closed, count) in loops.iter().enumerate() {
                sums[closed % 2] += count;
            }
            assert_eq!([&parity.even, &parity.odd], [&sums[0], &sums[1]]);
        }
    };
    for (lines, photons, max_loops) in [(0, 2, 20), (1, 1, 30), (2, 0, 12), (2, 2, 6), (5, 4, 2)] {
        for rule in RULES {
            let boundary = boundary(lines, photons);
            check(
                counts(boundary, rule, max_loops).unwrap(),
                counts_by_closed_loops(boundary, rule, max_loops).unwrap(),
            );
        }
    }
}

/// The electron propagator from exact integers, without residues or flavours.
#[test]
fn propagator_from_integer_series() {
    let max_loops = 60;
    for rule in RULES {
        // Contractions of the fermion ends of 2k labelled vertices, for every
        // k. The number for n vertices follows from those before it.
        let contractions = |lines: u64| -> Vec<Natural> {
            let mut all = naturals(&[1, lines + u64::from(rule == LoopRule::All)]);
            for n in 1..2 * max_loops {
                let vertices = n as u64;
                let next = match rule {
                    LoopRule::All => &all[n] * &(vertices + lines + 1).into(),
                    LoopRule::Furry => {
                        let mut next = &all[n] * &lines.into();
                        next += &(&all[n - 1] * &(vertices * (vertices + lines)).into());
                        next
                    }
                };
                all.push(next);
            }
            all.into_iter().step_by(2).collect()
        };
        let [vacuum, electron] = [contractions(0), contractions(1)];
        let table = counts(boundary(1, 0), rule, max_loops).unwrap();
        // Entry k is 2^k k! times the number of connected diagrams with k
        // loops. This factor turns products of series into binomial sums.
        let mut connected: Vec<Natural> = Vec::new();
        let mut scale = Natural::one();
        for k in 0..=max_loops {
            let mut other = Natural::zero();
            let mut choose = Natural::one();
            for (i, earlier) in connected.iter().enumerate() {
                other += &(&(&choose * earlier) * &vacuum[k - i]);
                choose = divide(&times(&choose, k - i), i as u64 + 1);
            }
            connected.push(electron[k].checked_sub(&other).unwrap());
            if k > 0 {
                scale *= 2 * k;
                let expected = &table.connected()[k].total() * &scale;
                assert_eq!(connected[k], expected);
            }
        }
    }
}

/// Exact division by a small number through its decimal digits.
fn divide(value: &Natural, divisor: u64) -> Natural {
    let mut quotient = Natural::zero();
    let mut remainder = 0;
    for digit in value.to_string().bytes() {
        remainder = 10 * remainder + u64::from(digit - b'0');
        quotient *= 10;
        quotient += &(remainder / divisor).into();
        remainder %= divisor;
    }
    assert_eq!(remainder, 0);
    quotient
}

/// The proper electron and photon functions determine the propagators.
#[test]
fn dyson_equation() {
    let max_loops = 40;
    for (lines, photons, rule) in [
        (1, 0, LoopRule::Furry),
        (0, 2, LoopRule::Furry),
        (1, 0, LoopRule::All),
    ] {
        let table = counts(boundary(lines, photons), rule, max_loops).unwrap();
        let (connected, proper) = (totals(table.connected()), totals(table.proper()));
        let mut chains: Vec<Natural> = vec![Natural::zero()];
        for loops in 1..=max_loops {
            let mut sum = proper[loops].clone();
            for first in 1..loops {
                sum += &(&proper[first] * &chains[loops - first]);
            }
            chains.push(sum);
        }
        if rule == LoopRule::Furry {
            assert_eq!(chains, connected);
        } else {
            // The missing diagrams contain a tadpole.
            assert!(chains[1..].iter().zip(&connected[1..]).all(|(a, b)| a < b));
        }
    }
}

/// With weight -1 for every closed fermion loop the numbers of proper diagrams
/// with one electron line and two photons are `L * binomial(2 * L, L)`, and the
/// connected ones cancel. Part T of `docs/proofs/qed.md` derives this.
#[test]
fn signed_sums_at_high_order() {
    let max_loops = 100;
    let table = counts(boundary(1, 2), LoopRule::All, max_loops).unwrap();
    let mut central = Natural::one();
    for loops in 1..=max_loops {
        // binomial(2L, L) = binomial(2L - 2, L - 1) * 2 * (2L - 1) / L.
        central = divide(&times(&central, 2 * (2 * loops - 1)), loops as u64);
        let proper = &table.proper()[loops];
        let difference = proper.even.checked_sub(&proper.odd);
        assert_eq!(difference, Some(times(&central, loops)), "{loops}");
        let connected = &table.connected()[loops];
        assert_eq!(connected.even, connected.odd, "{loops}");
    }
}

#[test]
fn prefixes_and_threads() {
    let three = NonZeroUsize::new(3).unwrap();
    for rule in RULES {
        let long = counts(boundary(1, 2), rule, 40).unwrap();
        assert!(long.prime_count() > 3);
        assert_eq!(
            counts_with_threads(boundary(1, 2), rule, 40, three).unwrap(),
            long
        );
        for max_loops in [0, 1, 7] {
            let short = counts(boundary(1, 2), rule, max_loops).unwrap();
            assert_eq!(short.connected(), &long.connected()[..=max_loops]);
            assert_eq!(short.proper(), &long.proper()[..=max_loops]);
        }
        let single = counts_by_closed_loops(boundary(2, 0), rule, 9).unwrap();
        let several = counts_by_closed_loops_with_threads(boundary(2, 0), rule, 9, three);
        assert_eq!(several.unwrap(), single);
    }
}

#[test]
fn free_propagators_and_impossible_orders() {
    assert_eq!(boundary(1, 0).vertices(0), None);
    assert_eq!(boundary(0, 2).vertices(0), None);
    assert_eq!(boundary(0, 1).vertices(0), None);
    assert_eq!(boundary(0, 0).vertices(0), None);
    assert_eq!(boundary(1, 1).vertices(0), Some(1));
    assert_eq!(boundary(2, 0).vertices(0), Some(2));
    assert_eq!(boundary(0, 1).vertices(1), Some(1));
    assert_eq!(boundary(1, 2).vertices(usize::MAX), None);
    for (lines, photons) in [(1, 0), (0, 1), (0, 2), (0, 5)] {
        for rule in RULES {
            let table = counts(boundary(lines, photons), rule, 0).unwrap();
            assert_eq!(table.connected(), [Parity::default()]);
            assert_eq!(table.proper(), [Parity::default()]);
        }
    }
    // Furry's theorem in its usual form.
    for photons in [1, 3, 5] {
        let table = counts(boundary(0, photons), LoopRule::Furry, 8).unwrap();
        assert!(table.connected().iter().all(|n| n.total().is_zero()));
        assert!(table.proper().iter().all(|n| n.total().is_zero()));
    }
}

#[test]
fn rejected_arguments() {
    let error = |lines, photons, max_loops| {
        let boundary = boundary(lines, photons);
        let first = counts(boundary, LoopRule::All, max_loops).unwrap_err();
        let second = counts_by_closed_loops(boundary, LoopRule::All, max_loops).unwrap_err();
        assert_eq!(first, second);
        first
    };
    assert_eq!(error(0, 0, 3), CountError::NoExternalLegs);
    assert_eq!(error(MAX_LEGS, 1, 3), CountError::TooManyLegs);
    assert_eq!(error(usize::MAX, usize::MAX, 3), CountError::TooManyLegs);
    assert_eq!(error(1, 0, MAX_LOOPS + 1), CountError::TooManyLoops);
    assert_eq!(
        CountError::TooManyLegs.to_string(),
        "more than 24 fermion lines and photons"
    );
}

#[test]
fn many_legs() {
    // One closed loop with labelled photons in cyclic order.
    let table = counts(boundary(0, 6), LoopRule::Furry, 1).unwrap();
    assert_eq!(totals(table.proper()), naturals(&[0, 120]));
    assert_eq!(totals(table.connected()), naturals(&[0, 120]));
    // Photons on one open line, in any order.
    let table = counts(boundary(1, 8), LoopRule::All, 0).unwrap();
    assert_eq!(totals(table.connected()), naturals(&[40_320]));
    // The outgoing ends of six electron lines can be permuted freely.
    let lines = 6_u64;
    for rule in RULES {
        let table = counts(boundary(6, 0), rule, 0).unwrap();
        assert!(table.proper()[0].total().is_zero());
        let unlabelled = divide(&table.connected()[0].total(), (1..=lines).product());
        assert!(!unlabelled.is_zero());
    }
}

#[test]
#[ignore = "slow without optimisation"]
fn largest_boundary() {
    let table = counts(boundary(MAX_LEGS, 0), LoopRule::All, 0).unwrap();
    assert!(table.proper()[0].total().is_zero());
    assert!(!table.connected()[0].total().is_zero());
}
