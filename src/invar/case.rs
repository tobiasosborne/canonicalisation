//! Which curvature factors occur in a monomial.

use std::fmt;
use std::str::FromStr;

use super::Error;

/// Every contraction has at most this many slots. Slot numbers and dummy
/// names then fit into the packed words of [`Connected`](super::Connected).
pub const MAX_SLOTS: usize = 32;

/// Largest number of curvature factors, reached without derivatives.
pub(super) const MAX_FACTORS: usize = MAX_SLOTS / 4;

/// The derivative orders of the curvature factors, in increasing order.
///
/// `{0,1,3}` stands for contractions of `R`, `∇R` and `∇∇∇R`. A dual case has
/// one additional totally antisymmetric tensor with four slots, which comes
/// last. The order of the derivatives on a factor matters.
///
/// ```
/// use canonicalisation::invar::Case;
///
/// let case: Case = "0,3,1".parse()?;
/// assert_eq!(case.to_string(), "{0,1,3}");
/// assert_eq!((case.degree(), case.slots(), case.metric_order()), (3, 16, 10));
/// # Ok::<(), canonicalisation::invar::Error>(())
/// ```
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Case {
    orders: Vec<u8>,
    dual: bool,
}

/// Fewer curvatures come later. This order makes the additional terms of a
/// commutator smaller than its two leading terms. Cases of one degree
/// compare by their derivative orders.
impl Ord for Case {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (other.orders.len().cmp(&self.orders.len()))
            .then_with(|| self.orders.cmp(&other.orders))
            .then_with(|| self.dual.cmp(&other.dual))
    }
}

impl PartialOrd for Case {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Case {
    /// Sorts the given derivative orders.
    ///
    /// # Errors
    ///
    /// Fails without factors, for an odd number of slots and above [`MAX_SLOTS`].
    pub fn new(orders: &[usize]) -> Result<Self, Error> {
        Self::build(orders, false)
    }

    /// The same factors together with one totally antisymmetric tensor.
    ///
    /// # Errors
    ///
    /// Fails under the same conditions as [`Self::new`].
    pub fn dual(orders: &[usize]) -> Result<Self, Error> {
        Self::build(orders, true)
    }

    fn build(orders: &[usize], dual: bool) -> Result<Self, Error> {
        let slots = orders
            .iter()
            .try_fold(4 * usize::from(dual), |sum: usize, &k| {
                sum.checked_add(k)?.checked_add(4)
            })
            .filter(|&slots| slots <= MAX_SLOTS)
            .ok_or(Error::TooManySlots)?;
        if orders.is_empty() {
            return Err(Error::NoCurvature);
        }
        if slots % 2 == 1 {
            return Err(Error::OddSlots(slots));
        }
        let mut orders: Vec<u8> = orders.iter().map(|&k| k as u8).collect();
        orders.sort_unstable();
        Ok(Self { orders, dual })
    }

    /// Derivative order of each factor, from least to greatest.
    pub fn orders(&self) -> &[u8] {
        &self.orders
    }

    /// Whether the totally antisymmetric tensor occurs.
    pub fn is_dual(&self) -> bool {
        self.dual
    }

    /// Number of curvature factors.
    pub fn degree(&self) -> usize {
        self.orders.len()
    }

    /// Number of slots, counting those of the antisymmetric tensor.
    pub fn slots(&self) -> usize {
        self.orders
            .iter()
            .map(|&k| 4 + usize::from(k))
            .sum::<usize>()
            + 4 * usize::from(self.dual)
    }

    /// Total number of derivatives of the metric. All relations preserve it.
    pub fn metric_order(&self) -> usize {
        self.orders.iter().map(|&k| 2 + usize::from(k)).sum()
    }

    /// Lists the cases reached by commuting derivatives, including this one.
    ///
    /// A commutator replaces a factor with `k >= 2` derivatives by two
    /// factors that share `k - 2` derivatives. The list is in increasing order,
    /// so the case itself comes last.
    ///
    /// # Errors
    ///
    /// Fails if one of the cases exceeds [`MAX_SLOTS`]. Every step adds two slots.
    pub fn closure(&self) -> Result<Vec<Self>, Error> {
        let mut found = std::collections::BTreeSet::from([self.clone()]);
        let mut pending = vec![self.clone()];
        while let Some(case) = pending.pop() {
            for (i, &k) in case.orders.iter().enumerate() {
                for a in 0..k.saturating_sub(1) {
                    let mut orders = case.orders.clone();
                    orders[i] = a;
                    orders.push(k - 2 - a);
                    orders.sort_unstable();
                    let next = Self {
                        orders,
                        dual: case.dual,
                    };
                    if next.slots() > MAX_SLOTS {
                        return Err(Error::TooManySlots);
                    }
                    if found.insert(next.clone()) {
                        pending.push(next);
                    }
                }
            }
        }
        Ok(found.into_iter().collect())
    }

    /// Lists all cases without a dual tensor at one metric order.
    ///
    /// The number `metric_order` is even and at least two for a nonempty list.
    ///
    /// # Errors
    ///
    /// Fails if a case would exceed [`MAX_SLOTS`].
    pub fn of_order(metric_order: usize) -> Result<Vec<Self>, Error> {
        fn extend(rest: usize, least: usize, orders: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
            if rest == 0 {
                out.push(orders.clone());
                return;
            }
            for part in least..=rest {
                if part == rest || rest - part >= part {
                    orders.push(part - 2);
                    extend(rest - part, part, orders, out);
                    orders.pop();
                }
            }
        }
        if metric_order > MAX_SLOTS / 2 {
            return Err(Error::TooManySlots);
        }
        let mut lists = Vec::new();
        if metric_order >= 2 && metric_order % 2 == 0 {
            extend(metric_order, 2, &mut Vec::new(), &mut lists);
        }
        let mut cases = lists
            .iter()
            .map(|orders| Self::new(orders))
            .collect::<Result<Vec<_>, _>>()?;
        cases.sort_unstable();
        Ok(cases)
    }

    /// Distributes the factors over an unordered list of scalars.
    ///
    /// Each part has at least one curvature and an even number of slots. The
    /// antisymmetric tensor belongs to one of the parts. Every multiset occurs
    /// once and the case itself is the last entry.
    pub fn splittings(&self) -> Vec<Vec<Self>> {
        let mut out = std::collections::BTreeSet::new();
        let mut parts: Vec<Vec<u8>> = Vec::new();
        self.split(0, &mut parts, &mut out);
        let mut list: Vec<Vec<Self>> = out.into_iter().collect();
        list.sort_by_key(|parts| std::cmp::Reverse(parts.len()));
        list
    }

    fn split(
        &self,
        next: usize,
        parts: &mut Vec<Vec<u8>>,
        out: &mut std::collections::BTreeSet<Vec<Self>>,
    ) {
        let Some(&order) = self.orders.get(next) else {
            if parts
                .iter()
                .any(|p| p.iter().map(|&k| u32::from(k)).sum::<u32>() % 2 == 1)
            {
                return;
            }
            for home in 0..parts.len() {
                let mut cases: Vec<Self> = parts
                    .iter()
                    .enumerate()
                    .map(|(i, orders)| Self {
                        orders: orders.clone(),
                        dual: self.dual && i == home,
                    })
                    .collect();
                cases.sort_unstable();
                out.insert(cases);
                if !self.dual {
                    break;
                }
            }
            return;
        };
        for i in 0..parts.len() {
            parts[i].push(order);
            self.split(next + 1, parts, out);
            parts[i].pop();
        }
        parts.push(vec![order]);
        self.split(next + 1, parts, out);
        parts.pop();
    }

    /// The case of a product.
    pub(super) fn merge<'a>(cases: impl IntoIterator<Item = &'a Self>) -> Self {
        let mut orders = Vec::new();
        let mut dual = false;
        for case in cases {
            orders.extend_from_slice(&case.orders);
            dual |= case.dual;
        }
        orders.sort_unstable();
        Self { orders, dual }
    }

    pub(super) fn from_sorted(orders: Vec<u8>, dual: bool) -> Self {
        debug_assert!(orders.is_sorted());
        Self { orders, dual }
    }
}

impl fmt::Display for Case {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("{")?;
        for (i, order) in self.orders.iter().enumerate() {
            write!(f, "{}{order}", if i == 0 { "" } else { "," })?;
        }
        f.write_str(if self.dual { "}*" } else { "}" })
    }
}

impl FromStr for Case {
    type Err = Error;

    /// Reads `0,1,3` or `{0,1,3}`. A final `*` adds the antisymmetric tensor.
    fn from_str(text: &str) -> Result<Self, Error> {
        let bad = || Error::Syntax(format!("expected a case such as {{0,1,3}}, got {text}"));
        let body = text.trim();
        let (body, dual) = match body.strip_suffix('*') {
            Some(rest) => (rest.trim_end(), true),
            None => (body, false),
        };
        let body = match body.strip_prefix('{') {
            Some(rest) => rest.strip_suffix('}').ok_or_else(bad)?,
            None => body,
        };
        let orders = body
            .split(',')
            .map(|k| k.trim().parse().map_err(|_| bad()))
            .collect::<Result<Vec<usize>, _>>()?;
        Self::build(&orders, dual)
    }
}
