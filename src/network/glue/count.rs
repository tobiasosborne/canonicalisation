//! Labelled counts before taking any quotient by a symmetry group.

use super::{Legs, Order, PortType};
use std::collections::BTreeMap;

/// Count labelled gluings using only the two lists of leg types. Neither
/// symmetry search nor a construction of the underlying networks is needed.
/// The right types are dualised here. An impossible request has count zero.
///
/// `Legs::All` requires that **both** boundaries be exhausted. In contrast,
/// `Legs::Exactly(left.len())` can leave legs on the right.
///
/// ```
/// use canonicalisation::network::{glue::{count_gluings, Legs}, open::PortType};
/// let v = PortType::self_dual("V");
/// let (l, r) = (vec![v.clone(); 3], vec![v; 4]);
/// assert_eq!(count_gluings(&l, &r, Legs::Exactly(2)).to_u128(), Some(36));
/// assert_eq!(count_gluings(&l, &r, Legs::Exactly(3)).to_u128(), Some(24));
/// assert!(count_gluings(&l, &r, Legs::All).is_zero());
/// ```
pub fn count_gluings(left: &[PortType], right: &[PortType], legs: Legs) -> Order {
    let k = match legs {
        Legs::All if left.len() != right.len() => return Order::zero(),
        Legs::All => left.len(),
        Legs::Exactly(k) => k,
    };
    if k > left.len().min(right.len()) {
        return Order::zero();
    }
    if k == 0 {
        return Order::one();
    }
    coefficients(left, right, Some(k)).pop().unwrap_or_default()
}

/// Number of labelled gluings for every possible size in increasing order.
/// Entry zero always equals one. The last index is the maximum feasible
/// number of pairs, even for boundaries of incompatible types.
pub fn counts_by_size(left: &[PortType], right: &[PortType]) -> Vec<Order> {
    coefficients(left, right, None)
}

/// For one type the generating polynomial has coefficient
/// C(a,r) C(b,r) r! at degree r. Multiply the polynomials, retaining only
/// degrees that can still contribute to the answer. At a requested degree
/// k, after processing types of total capacity p, retain precisely the range
/// max(0, k - remaining)..=min(k,p). Full matchings need only one entry.
fn coefficients(left: &[PortType], right: &[PortType], goal: Option<usize>) -> Vec<Order> {
    let mut counts: BTreeMap<PortType, (usize, usize)> = BTreeMap::new();
    for leg in left {
        counts.entry(leg.clone()).or_default().0 += 1;
    }
    for leg in right {
        counts.entry(leg.dual()).or_default().1 += 1;
    }
    let capacity: usize = counts.values().map(|&(a, b)| a.min(b)).sum();
    let top = goal.unwrap_or(capacity);
    if top > capacity {
        return Vec::new();
    }
    let mut low = 0;
    let mut row = vec![Order::one()];
    let mut remaining = capacity;
    for (a, b) in counts.into_values() {
        let c = a.min(b);
        if c == 0 {
            continue;
        }
        remaining -= c;
        let start = goal.unwrap_or(0).saturating_sub(remaining);
        let end = top.min(capacity - remaining);
        let mut next = vec![Order::zero(); end - start + 1];
        let first = start.saturating_sub(low + row.len() - 1);
        let last = (end - low).min(c);
        let mut term = Order::one();
        for r in 0..=last {
            if r >= first {
                let from = start.saturating_sub(low + r);
                let through = (end - (low + r)).min(row.len() - 1);
                for i in from..=through {
                    next[low + i + r - start] += &(&row[i] * &term);
                }
            }
            if r < last {
                term *= a - r;
                term *= b - r;
                term.div_exact_assign(r + 1);
            }
        }
        low = start;
        row = next;
    }
    row
}
