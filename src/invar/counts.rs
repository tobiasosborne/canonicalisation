//! Dimensions of spaces of scalars from characters of symmetric groups.
//!
//! No contraction is formed here. The slots of all factors carry a
//! representation of the symmetric group on `N` slots. Contractions pair up
//! the slots, so the scalars are its overlap with the permutation action on
//! all pairings. That action contains the irreducible representations whose
//! rows all have even length, each once. In dimension `d` only diagrams with
//! at most `d` rows remain.
//!
//! A factor with `k` derivatives contributes, stage by stage, `k` arbitrary
//! slots times the slot symmetry `h2[e2]` of the Riemann tensor, times the
//! diagram `(2,2)`, then `k - 1` slots times `(3,2)`, and finally the single
//! diagram `(k+2,2)`. Equal factors commute, which is a plethysm with `h_m`.

use std::collections::{BTreeMap, HashMap};

use super::case::Case;
use super::system::Stage;
use crate::linear::{Integer, Rational};

/// Cycle lengths in decreasing order.
type Cycles = Vec<u8>;

/// A symmetric function in the basis of power sums.
#[derive(Clone, Debug)]
struct Symmetric(BTreeMap<Cycles, Rational>);

fn partitions(n: u8, largest: u8, prefix: &mut Cycles, visit: &mut dyn FnMut(&Cycles)) {
    if n == 0 {
        visit(prefix);
        return;
    }
    for part in (1..=n.min(largest)).rev() {
        prefix.push(part);
        partitions(n - part, part, prefix, visit);
        prefix.pop();
    }
}

/// Order of the centraliser of a permutation with these cycles.
fn centraliser(cycles: &[u8]) -> Integer {
    let mut order = Integer::ONE;
    let mut run = 0;
    for (i, &k) in cycles.iter().enumerate() {
        run = if i > 0 && cycles[i - 1] == k {
            run + 1
        } else {
            1
        };
        order *= &Integer::from(i64::from(k) * run);
    }
    order
}

impl Symmetric {
    fn one() -> Self {
        Self(BTreeMap::from([(Vec::new(), Rational::from(1_i64))]))
    }

    /// The sum over all cycle types, with signs for the alternating case.
    fn full(n: u8, alternating: bool) -> Self {
        let mut terms = BTreeMap::new();
        partitions(n, n, &mut Vec::new(), &mut |cycles| {
            let odd = alternating && (usize::from(n) - cycles.len()) % 2 == 1;
            let value = Rational::new(if odd { -1_i64 } else { 1 }, centraliser(cycles));
            terms.insert(cycles.clone(), value);
        });
        Self(terms)
    }

    /// The diagram with two rows, by the Jacobi and Trudi determinant.
    fn two_rows(a: u8, b: u8) -> Self {
        let mut out = Self::full(a, false).times(&Self::full(b, false));
        let minus = Self::full(a + 1, false).times(&Self::full(b - 1, false));
        for (cycles, value) in minus.0 {
            *out.0.entry(cycles).or_default() -= &value;
        }
        out.0.retain(|_, value| !value.is_zero());
        out
    }

    fn times(&self, other: &Self) -> Self {
        let mut out: BTreeMap<Cycles, Rational> = BTreeMap::new();
        for (a, x) in &self.0 {
            for (b, y) in &other.0 {
                let mut cycles = [a.as_slice(), b.as_slice()].concat();
                cycles.sort_unstable_by(|x, y| y.cmp(x));
                *out.entry(cycles).or_default() += &(x * y);
            }
        }
        out.retain(|_, value| !value.is_zero());
        Self(out)
    }

    /// The symmetric power of a representation.
    fn power(&self, count: u8) -> Self {
        let mut out: BTreeMap<Cycles, Rational> = BTreeMap::new();
        partitions(count, count, &mut Vec::new(), &mut |exchange| {
            let mut term = Self::one();
            for &k in exchange {
                let stretched = (self.0.iter())
                    .map(|(cycles, value)| (cycles.iter().map(|&c| c * k).collect(), value.clone()))
                    .collect();
                term = term.times(&Self(stretched));
            }
            let weight = Rational::new(1_i64, centraliser(exchange));
            for (cycles, value) in term.0 {
                *out.entry(cycles).or_default() += &(&value * &weight);
            }
        });
        out.retain(|_, value| !value.is_zero());
        Self(out)
    }
}

/// The representation of the slot permutations on all factors of a case.
fn module(case: &Case, stage: Stage) -> Symmetric {
    let single = Symmetric::full(1, false);
    let mut out = Symmetric::one();
    let orders = case.orders();
    let mut start = 0;
    while start < orders.len() {
        let k = orders[start];
        let count = orders[start..].iter().take_while(|&&j| j == k).count();
        let (free, mut factor) = match stage {
            Stage::Slots => (k, Symmetric::full(2, true).power(2)),
            Stage::Cyclic => (k, Symmetric::two_rows(2, 2)),
            Stage::Bianchi if k > 0 => (k - 1, Symmetric::two_rows(3, 2)),
            _ => (0, Symmetric::two_rows(k + 2, 2)),
        };
        for _ in 0..free {
            factor = factor.times(&single);
        }
        out = out.times(&factor.power(count as u8));
        start += count;
    }
    if case.is_dual() {
        out = out.times(&Symmetric::full(4, true));
    }
    out
}

/// Number of pairings fixed by a permutation with these cycles.
///
/// A cycle of even length can be paired with itself in one way. Two cycles of
/// length `k` can be paired in `k` ways.
fn fixed_pairings(cycles: &[u8]) -> i64 {
    let mut total = 1;
    let mut start = 0;
    while start < cycles.len() {
        let k = i64::from(cycles[start]);
        let count = cycles[start..]
            .iter()
            .take_while(|&&j| i64::from(j) == k)
            .count() as i64;
        let itself = i64::from(k % 2 == 0);
        let (mut before, mut now) = (0, 1);
        for i in 1..=count {
            (before, now) = (now, itself * now + (i - 1) * k * before);
        }
        total *= now;
        start += count as usize;
    }
    total
}

/// Irreducible characters by removing rim hooks.
#[derive(Default)]
struct Characters {
    known: HashMap<(Vec<u8>, Cycles), i64>,
}

impl Characters {
    /// The diagram is given by first column hook lengths, in increasing order.
    fn value(&mut self, hooks: &[u8], cycles: &[u8]) -> i64 {
        let Some((&k, rest)) = cycles.split_first() else {
            return 1;
        };
        let key = (hooks.to_vec(), cycles.to_vec());
        if let Some(&value) = self.known.get(&key) {
            return value;
        }
        let mut value = 0;
        for (i, &hook) in hooks.iter().enumerate() {
            let Some(shorter) = hook.checked_sub(k) else {
                continue;
            };
            let Err(place) = hooks.binary_search(&shorter) else {
                continue;
            };
            let mut next = hooks.to_vec();
            next.remove(i);
            next.insert(place, shorter);
            let inner = self.value(&next, rest);
            value += if (i - place) % 2 == 0 { inner } else { -inner };
        }
        self.known.insert(key, value);
        value
    }
}

fn integral(value: &Rational) -> u64 {
    assert!(value.denominator().is_one(), "a multiplicity is integral");
    (value.numerator().to_i64())
        .and_then(|n| u64::try_from(n).ok())
        .expect("a multiplicity is a small natural number")
}

/// Dimension of the space of all scalars of a case, including products.
///
/// `stage` says which relations are imposed, together with all earlier ones.
/// Commutators count modulo products with more curvatures. `dimension` limits
/// the result to a manifold of this dimension, for the relations up to
/// `stage`. [`Stage::Dimension`] counts the same as [`Stage::Commute`].
///
/// ```
/// use canonicalisation::invar::{Stage, scalars};
///
/// let case = "0,1,3".parse()?;
/// assert_eq!(scalars(&case, Stage::Slots, None), 3237);
/// assert_eq!(scalars(&case, Stage::Commute, None), 58);
/// assert_eq!(scalars(&case, Stage::Commute, Some(4)), 47);
/// # Ok::<(), canonicalisation::invar::Error>(())
/// ```
pub fn scalars(case: &Case, stage: Stage, dimension: Option<usize>) -> u64 {
    let module = module(case, stage);
    let mut sum = Rational::default();
    let slots = case.slots();
    match dimension {
        // Half as many rows as slots is enough for every even diagram.
        Some(d) if d < slots / 2 => {
            let mut characters = Characters::default();
            partitions(
                slots as u8 / 2,
                slots as u8 / 2,
                &mut Vec::new(),
                &mut |half| {
                    if half.len() > d {
                        return;
                    }
                    let hooks: Vec<u8> = (half.iter().rev().zip(0..))
                        .map(|(&r, i)| 2 * r + i)
                        .collect();
                    for (cycles, value) in &module.0 {
                        let character = Rational::from(characters.value(&hooks, cycles));
                        sum += &(value * &character);
                    }
                },
            );
        }
        _ => {
            for (cycles, value) in &module.0 {
                sum += &(value * &Rational::from(fixed_pairings(cycles)));
            }
        }
    }
    integral(&sum)
}

/// Dimension of the scalars of a case modulo products of scalars.
///
/// This holds in sufficiently high dimension, where scalars form a polynomial
/// algebra and all relations can be written without products.
///
/// ```
/// use canonicalisation::invar::{Stage, connected_scalars};
///
/// let case = "0,1,3".parse()?;
/// let counts = [Stage::Slots, Stage::Cyclic, Stage::Bianchi, Stage::Commute]
///     .map(|stage| connected_scalars(&case, stage));
/// assert_eq!(counts, [3099, 1387, 442, 53]);
/// # Ok::<(), canonicalisation::invar::Error>(())
/// ```
pub fn connected_scalars(case: &Case, stage: Stage) -> u64 {
    connected(case, stage, &mut HashMap::new())
}

fn connected(case: &Case, stage: Stage, known: &mut HashMap<Case, u64>) -> u64 {
    if let Some(&count) = known.get(case) {
        return count;
    }
    let mut products = 0;
    for parts in case.splittings() {
        if parts.len() == 1 {
            continue;
        }
        let mut count = 1_u128;
        for (i, part) in parts.iter().enumerate() {
            // Choose a multiset of scalars for equal parts.
            let earlier = parts[..i].iter().filter(|p| *p == part).count() as u128;
            let choices = u128::from(connected(part, stage, known)) + earlier;
            count = count * choices / (earlier + 1);
        }
        products += u64::try_from(count).expect("less than all scalars");
    }
    let count = scalars(case, stage, None) - products;
    known.insert(case.clone(), count);
    count
}
