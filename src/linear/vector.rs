//! Sparse vectors with rational entries.

use super::Rational;
use std::fmt;
use std::ops::{Add, Neg, Sub};

/// A finitely supported vector, sorted by index, without zero entries.
///
/// The same type holds an equation (indexed by column), a combination of
/// equations (indexed by row) and a linear functional (indexed by column).
///
/// ```
/// use canonicalisation::linear::{Rational, Vector};
///
/// let v = Vector::new([(4, 1), (0, 2), (4, -3), (7, 0)]);
/// assert_eq!(v.to_string(), "2*e0 - 2*e4");
/// assert_eq!(v.leading(), Some((4, &Rational::from(-2))));
/// ```
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct Vector {
    terms: Vec<(usize, Rational)>,
}

impl Vector {
    /// Collects terms in any order. Repeated indices add up.
    pub fn new<C: Into<Rational>>(terms: impl IntoIterator<Item = (usize, C)>) -> Self {
        let mut terms: Vec<(usize, Rational)> =
            terms.into_iter().map(|(i, c)| (i, c.into())).collect();
        if !terms.is_sorted_by(|a, b| a.0 < b.0) {
            terms.sort_by_key(|term| term.0);
            terms.dedup_by(|next, kept| {
                let same = next.0 == kept.0;
                if same {
                    kept.1 += &next.1;
                }
                same
            });
        }
        terms.retain(|term| !term.1.is_zero());
        Self { terms }
    }

    /// The zero vector.
    pub const fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    /// The vector with a single entry one.
    pub fn unit(index: usize) -> Self {
        Self {
            terms: vec![(index, Rational::ONE)],
        }
    }

    /// Indices with their nonzero entries, ascending.
    pub fn terms(&self) -> &[(usize, Rational)] {
        &self.terms
    }

    /// Whether there are no entries.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The entry at an index, possibly zero.
    pub fn coefficient(&self, index: usize) -> &Rational {
        match self.terms.binary_search_by_key(&index, |term| term.0) {
            Ok(i) => &self.terms[i].1,
            Err(_) => &Rational::ZERO,
        }
    }

    /// The greatest index with its entry.
    pub fn leading(&self) -> Option<(usize, &Rational)> {
        self.terms.last().map(|(i, c)| (*i, c))
    }

    /// The scalar multiple.
    pub fn scaled(&self, factor: &Rational) -> Self {
        if factor.is_zero() {
            return Self::zero();
        }
        Self {
            terms: self.terms.iter().map(|(i, c)| (*i, c * factor)).collect(),
        }
    }

    /// The sum of products of corresponding entries.
    pub fn dot(&self, other: &Self) -> Rational {
        let mut sum = Rational::ZERO;
        self.merge(other, |_, a, b| {
            if let (Some(a), Some(b)) = (a, b) {
                sum += &(a * b);
            }
        });
        sum
    }

    fn merge<'a>(
        &'a self,
        other: &'a Self,
        mut f: impl FnMut(usize, Option<&'a Rational>, Option<&'a Rational>),
    ) {
        let (mut left, mut right) = (self.terms.iter().peekable(), other.terms.iter().peekable());
        while let Some(i) = [left.peek(), right.peek()]
            .into_iter()
            .flatten()
            .map(|term| term.0)
            .min()
        {
            let a = left.next_if(|term| term.0 == i).map(|term| &term.1);
            let b = right.next_if(|term| term.0 == i).map(|term| &term.1);
            f(i, a, b);
        }
    }

    fn zip(&self, other: &Self, f: impl Fn(&Rational, &Rational) -> Rational) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        self.merge(other, |i, a, b| {
            let value = f(a.unwrap_or(&Rational::ZERO), b.unwrap_or(&Rational::ZERO));
            if !value.is_zero() {
                terms.push((i, value));
            }
        });
        Self { terms }
    }
}

impl<C: Into<Rational>> FromIterator<(usize, C)> for Vector {
    fn from_iter<I: IntoIterator<Item = (usize, C)>>(terms: I) -> Self {
        Self::new(terms)
    }
}

impl Add for &Vector {
    type Output = Vector;

    fn add(self, other: &Vector) -> Vector {
        self.zip(other, |a, b| a + b)
    }
}

impl Sub for &Vector {
    type Output = Vector;

    fn sub(self, other: &Vector) -> Vector {
        self.zip(other, |a, b| a - b)
    }
}

impl Neg for &Vector {
    type Output = Vector;

    fn neg(self) -> Vector {
        Vector {
            terms: self.terms.iter().map(|(i, c)| (*i, -c)).collect(),
        }
    }
}

impl fmt::Display for Vector {
    /// Writes `e3` for the unit vector at index three.
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_zero() {
            return out.write_str("0");
        }
        for (k, (i, c)) in self.terms.iter().enumerate() {
            let negative = c.numerator().is_negative();
            out.write_str(match (k, negative) {
                (0, false) => "",
                (0, true) => "-",
                (_, false) => " + ",
                (_, true) => " - ",
            })?;
            let magnitude = if negative { -c } else { c.clone() };
            if !magnitude.is_one() {
                write!(out, "{magnitude}*")?;
            }
            write!(out, "e{i}")?;
        }
        Ok(())
    }
}
