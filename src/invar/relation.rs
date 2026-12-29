//! Linear relations between contractions beyond the slot symmetries.

use std::fmt;
use std::str::FromStr;

use super::Error;
use super::case::{Case, MAX_SLOTS};
use super::contraction::{Canoniser, Contraction, Monomial};
use super::word::{LETTERS, Layout, pack, unpack};
use crate::Sign;

/// The identity that a relation expresses.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Identity {
    /// `R(a,b,c,d;..) + R(a,c,d,b;..) + R(a,d,b,c;..) = 0` on one factor.
    Cyclic {
        /// Place of the factor.
        factor: usize,
    },
    /// The differential Bianchi identity for the innermost derivative.
    ///
    /// The cyclic sum runs over this derivative and the second pair of slots,
    /// or the first pair if `first_pair` is set.
    Bianchi {
        /// Place of the factor.
        factor: usize,
        /// Which pair of slots takes part.
        first_pair: bool,
    },
    /// Exchange of the derivatives `position` and `position + 1`, counted from
    /// the innermost one. The remainder is a sum over products with an
    /// additional curvature. Outer derivatives act on both of its factors.
    Commutator {
        /// Place of the factor.
        factor: usize,
        /// The inner one of the two derivatives.
        position: usize,
    },
    /// Alternation over `dimension + 1` slots gives zero.
    Dimension {
        /// The dimension of the manifold.
        dimension: usize,
    },
}

/// An identity applied to one contraction, enough to write the relation again.
///
/// The text form is the identity, the case and the word in hexadecimal digits.
/// In a dimension identity the digits `e` and `f` stand for the two sets of
/// slots to be contracted with each other in all orders.
///
/// ```
/// use canonicalisation::invar::Source;
///
/// let source: Source = "cyclic 0 {0,0} 01230123".parse()?;
/// let relation = source.relation(true);
/// assert_eq!(relation.to_string(), "R(a,b,c,d) R(a,b,c,d) - 2 R(a,b,c,d) R(a,c,b,d)");
/// # Ok::<(), canonicalisation::invar::Error>(())
/// ```
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Source {
    identity: Identity,
    case: Case,
    word: u128,
}

/// An integral combination of distinct monomials that vanishes.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Relation {
    terms: Vec<(Monomial, i64)>,
}

/// Adds like terms, and leaves them in increasing order.
fn collect(terms: &mut Vec<(Monomial, i64)>) {
    terms.sort_by(|a, b| a.0.cmp(&b.0));
    terms.dedup_by(|term, last| {
        let same = term.0 == last.0;
        last.1 += if same { term.1 } else { 0 };
        same
    });
    terms.retain(|term| term.1 != 0);
}

impl Relation {
    /// Terms in increasing order of monomials, with nonzero coefficients.
    pub fn terms(&self) -> &[(Monomial, i64)] {
        &self.terms
    }

    /// Whether the relation says nothing beyond the slot symmetries.
    pub fn is_trivial(&self) -> bool {
        self.terms.is_empty()
    }
}

impl fmt::Display for Relation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return f.write_str("0");
        }
        for (i, (monomial, coefficient)) in self.terms.iter().enumerate() {
            f.write_str(match (i, *coefficient < 0) {
                (0, false) => "",
                (0, true) => "-",
                (_, false) => " + ",
                (_, true) => " - ",
            })?;
            if coefficient.unsigned_abs() != 1 {
                write!(f, "{} ", coefficient.unsigned_abs())?;
            }
            write!(f, "{monomial}")?;
        }
        Ok(())
    }
}

/// Collects terms while they are brought into normal order.
struct Sum<'a> {
    canoniser: &'a mut Canoniser,
    terms: Vec<(Monomial, i64)>,
    // Number of terms at which to add like ones.
    limit: usize,
}

const LIMIT: usize = 1 << 12;

impl Sum<'_> {
    fn add(&mut self, factors: Vec<Vec<u8>>, alternating: Option<[u8; 4]>, coefficient: i64) {
        let result = (self.canoniser).canonicalise(&Contraction::from_parts(factors, alternating));
        let coefficient = match result.sign {
            Sign::Zero => return,
            Sign::Positive => coefficient,
            Sign::Negative => -coefficient,
        };
        self.terms.push((result.monomial, coefficient));
        // Many terms of an alternation agree. This bounds the memory.
        if self.terms.len() >= self.limit {
            collect(&mut self.terms);
            self.limit = (2 * self.terms.len()).max(LIMIT);
        }
    }
}

impl Source {
    /// Applies an identity to a contraction.
    ///
    /// # Errors
    ///
    /// Fails if the word is not a contraction of this case with names in the
    /// order of appearance, or the identity does not apply to it. A dimension
    /// identity needs a word with two sets of `dimension + 1` marked slots.
    pub fn new(identity: Identity, case: Case, word: &[u8]) -> Result<Self, Error> {
        let bad = |text: &str| Err(Error::Source(text.to_string()));
        if word.len() != case.slots() {
            return bad("the word and its case have different lengths");
        }
        let marks = match identity {
            Identity::Dimension { dimension } => dimension.saturating_add(1),
            _ => 0,
        };
        let mut count = [0_usize; 16];
        let mut next = 0;
        for &name in word {
            if usize::from(name) >= count.len() {
                return bad("expected names below 16");
            }
            if marks == 0 || !LETTERS.contains(&name) {
                if name > next {
                    return bad("names have to be numbered in the order of appearance");
                }
                next += u8::from(name == next);
            }
            count[usize::from(name)] += 1;
        }
        if count[..usize::from(next)].iter().any(|&n| n != 2) {
            return bad("every name has to occur twice");
        }
        if marks > 0 && LETTERS.iter().any(|&l| count[usize::from(l)] != marks) {
            return bad("wrong number of marked slots");
        }
        let order = |factor: usize| case.orders().get(factor).map(|&k| usize::from(k));
        let applies = match identity {
            Identity::Cyclic { factor } => order(factor).is_some(),
            Identity::Bianchi { factor, .. } => order(factor).is_some_and(|k| k >= 1),
            Identity::Commutator { factor, position } => {
                case.slots() + 2 <= MAX_SLOTS
                    && order(factor).is_some_and(|k| k >= 2 && position <= k - 2)
            }
            Identity::Dimension { dimension } => dimension > 0,
        };
        if !applies {
            return bad("the identity does not apply to this case");
        }
        Ok(Self::from_parts(identity, case, pack(word)))
    }

    pub(super) fn from_parts(identity: Identity, case: Case, word: u128) -> Self {
        Self {
            identity,
            case,
            word,
        }
    }

    /// The identity.
    pub fn identity(&self) -> Identity {
        self.identity
    }

    /// The case of the contraction. Its leading terms have the same case.
    pub fn case(&self) -> &Case {
        &self.case
    }

    /// The contraction as a word.
    pub fn word(&self) -> Vec<u8> {
        let slots = self.case.slots();
        unpack(self.word, slots)[..slots].to_vec()
    }

    /// Writes out the relation.
    ///
    /// Without `remainder`, commutators omit the terms with an additional
    /// curvature. Such a graded relation holds for leading terms only.
    ///
    /// A dimension identity in dimension `d` adds up to `(d + 1)!` terms. The
    /// time grows accordingly, but the memory only with the number of distinct
    /// scalars.
    pub fn relation(&self, remainder: bool) -> Relation {
        self.relation_with(remainder, &mut Canoniser::default())
    }

    /// The same as [`Self::relation`], with reusable memory.
    pub fn relation_with(&self, remainder: bool, canoniser: &mut Canoniser) -> Relation {
        let word = self.word();
        let layout = Layout::new(&self.case);
        let factors: Vec<Vec<u8>> = (0..layout.degree)
            .map(|i| {
                word[usize::from(layout.starts[i])..usize::from(layout.starts[i + 1])].to_vec()
            })
            .collect();
        let alternating: Option<[u8; 4]> = word[layout.curvature_slots()..].try_into().ok();
        let mut sum = Sum {
            canoniser,
            terms: Vec::new(),
            limit: LIMIT,
        };
        match self.identity {
            Identity::Cyclic { factor } => {
                rotate(&mut sum, &factors, alternating, factor, [1, 2, 3]);
            }
            Identity::Bianchi { factor, first_pair } => {
                let slots = if first_pair { [0, 1, 4] } else { [2, 3, 4] };
                rotate(&mut sum, &factors, alternating, factor, slots);
            }
            Identity::Commutator { factor, position } => {
                let mut swapped = factors.clone();
                swapped[factor].swap(4 + position, 5 + position);
                sum.add(factors.clone(), alternating, 1);
                sum.add(swapped, alternating, -1);
                if remainder {
                    curvature_terms(&mut sum, &factors, alternating, factor, position);
                }
            }
            Identity::Dimension { dimension } => {
                alternate(&mut sum, &layout, &word, dimension + 1);
            }
        }
        collect(&mut sum.terms);
        Relation { terms: sum.terms }
    }
}

/// Adds the three cyclic permutations of three slots of one factor.
fn rotate(
    sum: &mut Sum<'_>,
    factors: &[Vec<u8>],
    alternating: Option<[u8; 4]>,
    factor: usize,
    [i, j, k]: [usize; 3],
) {
    for shift in 0..3 {
        let mut term = factors.to_vec();
        let old = &factors[factor];
        let names = [old[i], old[j], old[k]];
        for (n, slot) in [i, j, k].into_iter().enumerate() {
            term[factor][slot] = names[(n + shift) % 3];
        }
        sum.add(term, alternating, 1);
    }
}

/// Moves the curvature terms of a commutator to the side of its difference.
///
/// Let `T` be the factor below the two derivatives `c` (inner) and `d`. Then
/// `T;c,d - T;d,c + sum R(c,d,b,e) T(..e..) = 0`, summed over the slots `b`
/// of `T`. The outer derivatives are shared out in all ways.
fn curvature_terms(
    sum: &mut Sum<'_>,
    factors: &[Vec<u8>],
    alternating: Option<[u8; 4]>,
    factor: usize,
    position: usize,
) {
    let old = &factors[factor];
    let (inner, rest) = old.split_at(4 + position);
    let (c, d, outer) = (rest[0], rest[1], &rest[2..]);
    // The least name that is free. There are at most 16 names.
    let new = (0..=u8::MAX)
        .find(|name| {
            !factors.iter().flatten().any(|n| n == name)
                && !alternating.iter().flatten().any(|n| n == name)
        })
        .expect("fewer than 256 names");
    for slot in 0..inner.len() {
        for share in 0_u32..1 << outer.len() {
            let mut curvature = vec![c, d, inner[slot], new];
            let mut tensor = inner.to_vec();
            tensor[slot] = new;
            for (i, &name) in outer.iter().enumerate() {
                if share >> i & 1 == 1 {
                    curvature.push(name);
                } else {
                    tensor.push(name);
                }
            }
            let mut term = factors.to_vec();
            term[factor] = tensor;
            term.push(curvature);
            sum.add(term, alternating, 1);
        }
    }
}

/// Contracts the two marked sets in all orders with alternating signs.
///
/// An exchange of two marks of one set in antisymmetric slots reverses the sign
/// of the order and of the tensor. So these orders give equal terms, and one of
/// them with a multiplicity stands for all.
fn alternate(sum: &mut Sum<'_>, layout: &Layout, word: &[u8], size: usize) {
    let find =
        |letter: u8| -> Vec<usize> { (0..word.len()).filter(|&s| word[s] == letter).collect() };
    let sets = LETTERS.map(|letter| {
        let slots = find(letter);
        // Runs of consecutive marks in antisymmetric slots.
        let block = |slot: usize| {
            let start = (0..layout.degree)
                .rev()
                .map(|i| usize::from(layout.starts[i]))
                .find(|&start| start <= slot);
            match start {
                _ if slot >= layout.curvature_slots() => Some(word.len()),
                Some(start) if slot < start + 4 => Some(start + (slot - start) / 2),
                _ => None,
            }
        };
        let blocks: Vec<Option<usize>> = slots.iter().map(|&s| block(s)).collect();
        let joined = |i: &usize| blocks[*i].is_some() && blocks[*i] == blocks[i - 1];
        let ascents: Vec<usize> = (1..size).filter(joined).collect();
        let mut multiplicity = 1;
        let mut run = 1;
        for i in 1..size {
            run = if ascents.contains(&i) { run + 1 } else { 1 };
            multiplicity *= run;
        }
        (multiplicity, slots, ascents)
    });
    // The sign of an order is that of its inverse, so the sets can change roles.
    let [a, b] = sets;
    let ((multiplicity, left, ascents), (_, right, _)) = if a.0 >= b.0 { (a, b) } else { (b, a) };
    // Marked slots take names above all others.
    let mut order: Vec<usize> = (0..size).collect();
    let mut negative = false;
    loop {
        if ascents.iter().all(|&i| order[i - 1] < order[i]) {
            let mut names = word.to_vec();
            for i in 0..size {
                names[left[i]] = 16 + i as u8;
                names[right[order[i]]] = 16 + i as u8;
            }
            let factors = (0..layout.degree)
                .map(|i| {
                    names[usize::from(layout.starts[i])..usize::from(layout.starts[i + 1])].to_vec()
                })
                .collect();
            let alternating = names[layout.curvature_slots()..].try_into().ok();
            let coefficient = if negative {
                -multiplicity
            } else {
                multiplicity
            };
            sum.add(factors, alternating, coefficient);
        }
        // Next permutation in lexicographic order, with its sign.
        let Some(i) = (1..size).rev().find(|&i| order[i - 1] < order[i]) else {
            return;
        };
        let j = (i..size)
            .rev()
            .find(|&j| order[j] > order[i - 1])
            .expect("a larger entry exists");
        order.swap(i - 1, j);
        order[i..].reverse();
        negative ^= ((size - i) / 2) % 2 == 0;
    }
}

impl fmt::Display for Source {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.identity {
            Identity::Cyclic { factor } => write!(f, "cyclic {factor}")?,
            Identity::Bianchi { factor, first_pair } => {
                write!(f, "bianchi {factor} {}", u8::from(first_pair))?;
            }
            Identity::Commutator { factor, position } => write!(f, "commute {factor} {position}")?,
            Identity::Dimension { dimension } => write!(f, "dimension {dimension}")?,
        }
        write!(f, " {} ", self.case)?;
        for name in self.word() {
            write!(f, "{name:x}")?;
        }
        Ok(())
    }
}

impl FromStr for Source {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        let bad = || Error::Syntax(format!("cannot read the source `{text}`"));
        let fields: Vec<&str> = text.split_whitespace().collect();
        let number = |i: usize| -> Result<usize, Error> {
            fields.get(i).and_then(|n| n.parse().ok()).ok_or_else(bad)
        };
        let (identity, used) = match *fields.first().ok_or_else(bad)? {
            "cyclic" => (Identity::Cyclic { factor: number(1)? }, 2),
            "bianchi" => {
                let first_pair = match number(2)? {
                    0 => false,
                    1 => true,
                    _ => return Err(bad()),
                };
                (
                    Identity::Bianchi {
                        factor: number(1)?,
                        first_pair,
                    },
                    3,
                )
            }
            "commute" => (
                Identity::Commutator {
                    factor: number(1)?,
                    position: number(2)?,
                },
                3,
            ),
            "dimension" => (
                Identity::Dimension {
                    dimension: number(1)?,
                },
                2,
            ),
            _ => return Err(bad()),
        };
        let [case, word] = fields[used..] else {
            return Err(bad());
        };
        let word = word
            .chars()
            .map(|c| c.to_digit(16).map(|d| d as u8).ok_or_else(bad))
            .collect::<Result<Vec<u8>, _>>()?;
        Self::new(identity, case.parse()?, &word)
    }
}
