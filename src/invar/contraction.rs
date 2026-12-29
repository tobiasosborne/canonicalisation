//! Products of curvature tensors with paired names, and their normal order.

use std::fmt;

use super::Error;
use super::case::{Case, MAX_FACTORS, MAX_SLOTS};
use super::word::{Layout, Least, OPEN, Search, mates, pack, unpack};
use crate::Sign;

/// A product of curvature factors in which every name occurs twice.
///
/// Each factor lists the four slots of `R(a, b, c, d)` and then the indices
/// of its derivatives. The innermost derivative comes first, so `a b c d e f`
/// means the derivative along `f` of the derivative along `e`.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Contraction {
    factors: Vec<Vec<u8>>,
    alternating: Option<[u8; 4]>,
}

impl Contraction {
    /// Collects factors with arbitrary names.
    ///
    /// # Errors
    ///
    /// Fails if a factor has fewer than four slots, some name does not occur
    /// exactly twice, or the limits of [`Case`] are exceeded.
    pub fn new(factors: Vec<Vec<u8>>, alternating: Option<[u8; 4]>) -> Result<Self, Error> {
        if let Some(factor) = factors.iter().find(|f| f.len() < 4) {
            return Err(Error::ShortFactor(factor.len()));
        }
        let orders: Vec<usize> = factors.iter().map(|f| f.len() - 4).collect();
        if alternating.is_some() {
            Case::dual(&orders)?;
        } else {
            Case::new(&orders)?;
        }
        let mut count = [0_u8; 256];
        for &name in factors.iter().flatten().chain(alternating.iter().flatten()) {
            count[usize::from(name)] = count[usize::from(name)].saturating_add(1);
        }
        if let Some(name) = count.iter().position(|&n| n != 0 && n != 2) {
            return Err(Error::Unpaired(name as u8));
        }
        Ok(Self::from_parts(factors, alternating))
    }

    pub(super) fn from_parts(factors: Vec<Vec<u8>>, alternating: Option<[u8; 4]>) -> Self {
        Self {
            factors,
            alternating,
        }
    }

    /// The names in each curvature factor.
    pub fn factors(&self) -> &[Vec<u8>] {
        &self.factors
    }

    /// The names in the totally antisymmetric tensor.
    pub fn alternating(&self) -> Option<[u8; 4]> {
        self.alternating
    }

    /// The case of the whole product.
    pub fn case(&self) -> Case {
        let mut orders: Vec<u8> = self.factors.iter().map(|f| f.len() as u8 - 4).collect();
        orders.sort_unstable();
        Case::from_sorted(orders, self.alternating.is_some())
    }
}

/// A contraction that is not a product, in its least notation.
///
/// Comparison is by case and then by a rank that puts Ricci scalars, Ricci
/// tensors and repeated adjacent derivatives first, in this order. The word
/// decides last. Linear reduction rewrites larger scalars into smaller ones.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Connected {
    case: Case,
    rank: [u8; 3],
    word: u128,
}

impl Connected {
    pub(super) fn new(case: Case, word: u128) -> Self {
        let layout = Layout::new(&case);
        let mates = mates(&unpack(word, layout.slots())[..layout.slots()]);
        // Count complements, since larger counts come first.
        let mut rank = [MAX_FACTORS as u8, MAX_FACTORS as u8, MAX_SLOTS as u8];
        for i in 0..layout.degree {
            let start = layout.starts[i];
            let end = layout.starts[i + 1];
            let inside = (start..start + 4)
                .filter(|&s| (start..start + 4).contains(&mates[usize::from(s)]))
                .count();
            match inside {
                4 => rank[0] -= 1,
                2 => rank[1] -= 1,
                _ => {}
            }
            for s in start + 5..end {
                rank[2] -= u8::from(mates[usize::from(s)] == s - 1);
            }
        }
        Self { case, rank, word }
    }

    /// The derivative orders of its factors.
    pub fn case(&self) -> &Case {
        &self.case
    }

    /// The word, with names numbered in the order of first appearance.
    pub fn word(&self) -> Vec<u8> {
        let slots = self.case.slots();
        unpack(self.word, slots)[..slots].to_vec()
    }

    /// Number of undifferentiated or differentiated Ricci scalars.
    pub fn scalars(&self) -> usize {
        MAX_FACTORS - usize::from(self.rank[0])
    }

    /// Number of Ricci tensors that are not scalars.
    pub fn riccis(&self) -> usize {
        MAX_FACTORS - usize::from(self.rank[1])
    }

    /// The same scalar as a contraction.
    pub fn contraction(&self) -> Contraction {
        let word = self.word();
        let layout = Layout::new(&self.case);
        let factors = (0..layout.degree)
            .map(|i| {
                word[usize::from(layout.starts[i])..usize::from(layout.starts[i + 1])].to_vec()
            })
            .collect();
        let last = &word[layout.curvature_slots()..];
        Contraction::from_parts(factors, last.try_into().ok())
    }
}

/// A commuting product of connected contractions, sorted.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct Monomial {
    parts: Vec<Connected>,
}

impl Monomial {
    /// Sorts the parts of a product. An empty product is the number one.
    pub fn new(mut parts: Vec<Connected>) -> Self {
        parts.sort_unstable();
        Self { parts }
    }

    /// The connected parts in increasing order.
    pub fn parts(&self) -> &[Connected] {
        &self.parts
    }

    /// The case with the factors of all parts.
    ///
    /// Returns `None` for the empty product.
    pub fn case(&self) -> Option<Case> {
        (!self.parts.is_empty()).then(|| Case::merge(self.parts.iter().map(Connected::case)))
    }
}

/// Compares cases first, then puts products with more parts first.
impl Ord for Monomial {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.case().cmp(&other.case()))
            .then_with(|| other.parts.len().cmp(&self.parts.len()))
            .then_with(|| self.parts.cmp(&other.parts))
    }
}

impl PartialOrd for Monomial {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// A contraction in normal order, together with the way there.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Canonical {
    /// The least notation of each connected part.
    pub monomial: Monomial,
    /// `input = sign * monomial`. Zero means that slot symmetries cancel it.
    pub sign: Sign,
}

/// A normal order with evidence that can be replayed slot by slot.
///
/// Input slots are numbered through the factors as written, followed by the
/// antisymmetric tensor. Output slots are numbered through the parts of the
/// monomial in order. Every map moves whole factors and acts on the slots of
/// each by one of its signed symmetries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Transport {
    /// The result.
    pub canonical: Canonical,
    /// The input slot at each output slot. Its sign is that of the result, or
    /// arbitrary if the result vanishes.
    pub pullback: Vec<usize>,
    /// A map to the same word with the opposite sign, if the result vanishes.
    pub opposite: Option<Vec<usize>>,
}

/// One connected part of a contraction in normal order.
struct Solved<'a> {
    part: &'a Connected,
    layout: &'a Layout,
    least: &'a Least,
}

/// Brings contractions into normal order and keeps the memory for the next.
#[derive(Default)]
pub struct Canoniser {
    search: Search,
}

impl Canoniser {
    /// Uses all slot symmetries and exchanges of commuting factors.
    pub fn canonicalise(&mut self, input: &Contraction) -> Canonical {
        self.solve(input, &mut |_, _| {})
    }

    /// The same with maps of slots as evidence.
    pub fn transport(&mut self, input: &Contraction) -> Transport {
        let mut starts = vec![0];
        for i in 0..input.tensors() {
            starts.push(starts[i] + input.tensor(i).len());
        }
        // Each part with its word, and maps of either sign.
        let mut parts: Vec<(Connected, Vec<usize>, Option<Vec<usize>>)> = Vec::new();
        let mut alone = None;
        let canonical = self.solve(input, &mut |members, solved| {
            let slots: Vec<usize> = members
                .iter()
                .flat_map(|&i| starts[i]..starts[i + 1])
                .collect();
            let Some(solved) = solved else {
                alone = Some(slots);
                return;
            };
            let read = |map: Vec<usize>| map.into_iter().map(|s| slots[s]).collect();
            parts.push((
                solved.part.clone(),
                read(solved.least.pullback(solved.layout)),
                solved.least.opposite(solved.layout).map(read),
            ));
        });
        // Stable, as the sort of the monomial's equal parts does not matter.
        parts.sort_by(|a, b| a.0.cmp(&b.0));
        let mut pullback: Vec<usize> = parts.iter().flat_map(|p| p.1.clone()).collect();
        let mut opposite = None;
        if let Some(odd) = parts.iter().position(|p| p.2.is_some()) {
            let changed = parts.iter().enumerate().flat_map(|(i, p)| {
                let map = if i == odd { p.2.as_ref() } else { None };
                map.unwrap_or(&p.1).clone()
            });
            opposite = Some(changed.collect());
        }
        if let Some(slots) = alone {
            // Exchange two contracted slots of the antisymmetric tensor.
            let names = input.tensor(input.tensors() - 1);
            let mate = (1..4)
                .find(|&j| names[j] == names[0])
                .expect("paired names");
            let mut swapped = slots.clone();
            swapped.swap(0, mate);
            let mut other = pullback.clone();
            pullback.extend(slots);
            other.extend(swapped);
            opposite = Some(other);
        }
        Transport {
            canonical,
            pullback,
            opposite,
        }
    }

    fn solve(
        &mut self,
        input: &Contraction,
        visit: &mut dyn FnMut(&[usize], Option<Solved<'_>>),
    ) -> Canonical {
        let tensors = input.tensors();
        // Join tensors that share a name.
        let mut owner = [OPEN; 256];
        let mut component: [u8; MAX_FACTORS + 1] = std::array::from_fn(|i| i as u8);
        for i in 0..tensors {
            for &name in input.tensor(i) {
                let other = &mut owner[usize::from(name)];
                if *other == OPEN {
                    *other = i as u8;
                    continue;
                }
                let (a, b) = (component[usize::from(*other)], component[i]);
                for c in &mut component {
                    if *c == b {
                        *c = a;
                    }
                }
            }
        }
        let mut parts = Vec::with_capacity(1);
        let mut negative = false;
        let mut vanishes = false;
        for c in 0..tensors as u8 {
            if !component[..tensors].contains(&c) {
                continue;
            }
            let mut members: Vec<usize> = (0..input.factors.len())
                .filter(|&i| component[i] == c)
                .collect();
            members.sort_by_key(|&i| input.factors[i].len());
            let dual = input.alternating.is_some() && component[tensors - 1] == c;
            let orders: Vec<u8> = members
                .iter()
                .map(|&i| input.factors[i].len() as u8 - 4)
                .collect();
            if dual {
                members.push(tensors - 1);
            }
            if orders.is_empty() {
                // An antisymmetric tensor contracted with itself.
                vanishes = true;
                visit(&members, None);
                continue;
            }
            let case = Case::from_sorted(orders, dual);
            let (layout, least) = self.part(input, &members, &case);
            negative ^= least.negative;
            vanishes |= least.vanishes;
            let part = Connected::new(case, pack(&least.word[..layout.slots()]));
            visit(
                &members,
                Some(Solved {
                    part: &part,
                    layout: &layout,
                    least: &least,
                }),
            );
            parts.push(part);
        }
        Canonical {
            monomial: Monomial::new(parts),
            sign: match (vanishes, negative) {
                (true, _) => Sign::Zero,
                (_, true) => Sign::Negative,
                _ => Sign::Positive,
            },
        }
    }

    fn part(&mut self, input: &Contraction, members: &[usize], case: &Case) -> (Layout, Least) {
        let layout = Layout::new(case);
        let mut first = [OPEN; 256];
        let mut mates = [OPEN; MAX_SLOTS];
        let names = members.iter().flat_map(|&i| input.tensor(i));
        for (slot, &name) in names.enumerate() {
            let other = &mut first[usize::from(name)];
            if *other == OPEN {
                *other = slot as u8;
            } else {
                mates[slot] = *other;
                mates[usize::from(*other)] = slot as u8;
            }
        }
        let least = self
            .search
            .least(&layout, &mates, layout.factors(), None)
            .expect("a search without target finds a word");
        (layout, least)
    }
}

impl Contraction {
    fn tensors(&self) -> usize {
        self.factors.len() + usize::from(self.alternating.is_some())
    }

    fn tensor(&self, i: usize) -> &[u8] {
        match self.factors.get(i) {
            Some(factor) => factor,
            None => self.alternating.as_ref().expect("last tensor"),
        }
    }
}

/// Names `a` to `z`, then numbered ones.
fn write_name(f: &mut fmt::Formatter<'_>, name: u8) -> fmt::Result {
    match name {
        0..=25 => write!(f, "{}", char::from(b'a' + name)),
        _ => write!(f, "x{name}"),
    }
}

impl fmt::Display for Contraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut space = "";
        for factor in &self.factors {
            write!(f, "{space}R(")?;
            for (i, &name) in factor.iter().enumerate() {
                f.write_str(match i {
                    0 => "",
                    4 => ";",
                    _ => ",",
                })?;
                write_name(f, name)?;
            }
            f.write_str(")")?;
            space = " ";
        }
        if let Some(slots) = self.alternating {
            write!(f, "{space}E(")?;
            for (i, &name) in slots.iter().enumerate() {
                f.write_str(if i == 0 { "" } else { "," })?;
                write_name(f, name)?;
            }
            f.write_str(")")?;
        }
        Ok(())
    }
}

impl fmt::Display for Connected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.contraction().fmt(f)
    }
}

impl fmt::Display for Monomial {
    /// Separates the parts of a product by dots.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.parts.is_empty() {
            return f.write_str("1");
        }
        for (i, part) in self.parts.iter().enumerate() {
            write!(f, "{}{part}", if i == 0 { "" } else { " . " })?;
        }
        Ok(())
    }
}
