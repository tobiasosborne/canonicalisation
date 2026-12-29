//! Rational combinations of scalars and their ordinary notation.

use std::collections::BTreeMap;
use std::fmt;
use std::str::FromStr;

use super::Error;
use super::case::MAX_SLOTS;
use super::contraction::{Canoniser, Contraction, Monomial};
use crate::Sign;
use crate::linear::Rational;

/// A sum of monomials with nonzero rational coefficients.
///
/// Reading brings every term into normal order. `R(a,b,c,d;e,f)` is the
/// Riemann tensor with the derivative along `e` applied first. `Ric(a,b;c)`
/// stands for `R(a,x,b,x;c)` and `S` for the scalar `Ric(x,x)`, with
/// derivatives as in `S(;a,a)`. `E(a,b,c,d)` is a totally antisymmetric tensor,
/// at most once per term. Dots and spaces between factors mean the same, and
/// repeated names are summed. No index can stay free.
///
/// ```
/// use canonicalisation::invar::Expression;
///
/// let a: Expression = "Ric(a,b) Ric(b,a) - 1/2 S S".parse()?;
/// assert_eq!(a.to_string(), "-1/2 R(a,b,a,b) . R(a,b,a,b) + R(a,b,a,c) R(b,d,c,d)");
/// let b: Expression = "R(a,b,c,d) R(b,a,c,d) + R(x,y,z,w) R(z,w,x,y)".parse()?;
/// assert!(b.is_zero());
/// # Ok::<(), canonicalisation::invar::Error>(())
/// ```
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Expression {
    terms: BTreeMap<Monomial, Rational>,
}

impl Expression {
    /// Terms in increasing order of monomials.
    pub fn terms(&self) -> impl ExactSizeIterator<Item = (&Monomial, &Rational)> {
        self.terms.iter()
    }

    /// Whether no term is left.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// Adds a multiple of a monomial.
    pub fn add(&mut self, monomial: Monomial, coefficient: &Rational) {
        let entry = self.terms.entry(monomial);
        match entry {
            std::collections::btree_map::Entry::Vacant(place) => {
                if !coefficient.is_zero() {
                    place.insert(coefficient.clone());
                }
            }
            std::collections::btree_map::Entry::Occupied(mut place) => {
                *place.get_mut() += coefficient;
                if place.get().is_zero() {
                    place.remove();
                }
            }
        }
    }

    /// Brings a contraction into normal order and adds a multiple of it.
    pub fn add_contraction(
        &mut self,
        contraction: &Contraction,
        coefficient: &Rational,
        canoniser: &mut Canoniser,
    ) {
        let result = canoniser.canonicalise(contraction);
        match result.sign {
            Sign::Zero => {}
            Sign::Positive => self.add(result.monomial, coefficient),
            Sign::Negative => self.add(result.monomial, &-coefficient),
        }
    }

    /// The difference of two expressions.
    #[must_use]
    pub fn minus(&self, other: &Self) -> Self {
        let mut out = self.clone();
        for (monomial, coefficient) in other.terms() {
            out.add(monomial.clone(), &-coefficient);
        }
        out
    }
}

impl FromIterator<(Monomial, Rational)> for Expression {
    fn from_iter<T: IntoIterator<Item = (Monomial, Rational)>>(terms: T) -> Self {
        let mut out = Self::default();
        for (monomial, coefficient) in terms {
            out.add(monomial, &coefficient);
        }
        out
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return f.write_str("0");
        }
        let zero = Rational::default();
        for (i, (monomial, coefficient)) in self.terms().enumerate() {
            let negative = *coefficient < zero;
            f.write_str(match (i, negative) {
                (0, false) => "",
                (0, true) => "-",
                (_, false) => " + ",
                (_, true) => " - ",
            })?;
            let size = if negative {
                -coefficient
            } else {
                coefficient.clone()
            };
            if monomial.parts().is_empty() {
                write!(f, "{size}")?;
            } else if size.is_one() {
                write!(f, "{monomial}")?;
            } else {
                write!(f, "{size} {monomial}")?;
            }
        }
        Ok(())
    }
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn fail<T>(&self, wanted: &str) -> Result<T, Error> {
        Err(Error::Syntax(format!(
            "expected {wanted} at byte {} of `{}`",
            self.at, self.text
        )))
    }

    fn rest(&self) -> &'a str {
        &self.text[self.at..]
    }

    fn space(&mut self) {
        self.at = self.text.len() - self.rest().trim_start().len();
    }

    fn take(&mut self, token: char) -> bool {
        self.space();
        let found = self.rest().starts_with(token);
        if found {
            self.at += token.len_utf8();
        }
        found
    }

    fn while_true(&mut self, keep: impl Fn(char) -> bool) -> &'a str {
        self.space();
        let rest = self.rest();
        let end = rest.find(|c| !keep(c)).unwrap_or(rest.len());
        self.at += end;
        &rest[..end]
    }

    /// Names separated by commas, up to a closing sign or a semicolon.
    fn names(&mut self) -> Result<Vec<&'a str>, Error> {
        let mut out = Vec::new();
        self.space();
        if self.rest().starts_with([';', ')']) {
            return Ok(out);
        }
        loop {
            let name = self.while_true(|c| c.is_alphanumeric() || c == '_');
            if name.is_empty() {
                return self.fail("an index name");
            }
            out.push(name);
            if out.len() > MAX_SLOTS {
                return Err(Error::TooManySlots);
            }
            if !self.take(',') {
                return Ok(out);
            }
        }
    }
}

/// Numbers the names of one term.
#[derive(Default)]
struct Names<'a> {
    known: Vec<Option<&'a str>>,
}

impl<'a> Names<'a> {
    fn number(&mut self, name: &'a str) -> Result<u8, Error> {
        let place = self.known.iter().position(|n| *n == Some(name));
        match place {
            Some(place) => Ok(place as u8),
            None => self.push(Some(name)),
        }
    }

    fn fresh(&mut self) -> Result<u8, Error> {
        self.push(None)
    }

    fn push(&mut self, name: Option<&'a str>) -> Result<u8, Error> {
        if self.known.len() > 2 * MAX_SLOTS {
            return Err(Error::TooManySlots);
        }
        self.known.push(name);
        Ok(self.known.len() as u8 - 1)
    }
}

impl<'a> Reader<'a> {
    fn term(
        &mut self,
        negative: bool,
        out: &mut Expression,
        canoniser: &mut Canoniser,
    ) -> Result<(), Error> {
        let mut names = Names::default();
        let mut factors: Vec<Vec<u8>> = Vec::new();
        let mut alternating = None;
        let mut slots = 0;
        let digits = self.while_true(|c| c.is_ascii_digit() || c == '/');
        let mut coefficient = if digits.is_empty() {
            Rational::from(1_i64)
        } else {
            digits.parse().or_else(|_| self.fail("a rational number"))?
        };
        if negative {
            coefficient = -coefficient;
        }
        let mut empty = digits.is_empty();
        self.take('*');
        loop {
            self.take('.');
            let head = self.while_true(char::is_alphabetic);
            if head.is_empty() {
                if empty {
                    return self.fail("a number or a tensor");
                }
                break;
            }
            empty = false;
            let mut inner = Vec::new();
            let mut outer = Vec::new();
            if self.take('(') {
                inner = self.names()?;
                if self.take(';') {
                    outer = self.names()?;
                }
                if !self.take(')') {
                    return self.fail("a closing parenthesis");
                }
            }
            let mut numbers = Vec::with_capacity(4 + outer.len());
            for name in &inner {
                numbers.push(names.number(name)?);
            }
            match (head, inner.len()) {
                ("R", 4) => {}
                ("Ric", 2) => {
                    let x = names.fresh()?;
                    numbers = vec![numbers[0], x, numbers[1], x];
                }
                ("S", 0) => {
                    let (x, y) = (names.fresh()?, names.fresh()?);
                    numbers = vec![x, y, x, y];
                }
                ("E", 4) if outer.is_empty() && alternating.is_none() => {
                    alternating = numbers.try_into().ok();
                    slots += 4;
                    continue;
                }
                _ => return self.fail(
                    "R with four, Ric with two, S without or one E with four indices before this",
                ),
            }
            for name in outer {
                numbers.push(names.number(name)?);
            }
            slots += numbers.len();
            if slots > MAX_SLOTS {
                return Err(Error::TooManySlots);
            }
            factors.push(numbers);
        }
        if factors.is_empty() && alternating.is_none() {
            out.add(Monomial::default(), &coefficient);
            return Ok(());
        }
        let contraction = Contraction::new(factors, alternating).map_err(|error| match error {
            Error::Unpaired(name) => Error::Syntax(format!(
                "index `{}` does not occur exactly twice in a term of `{}`",
                names.known[usize::from(name)].unwrap_or("?"),
                self.text
            )),
            other => other,
        })?;
        out.add_contraction(&contraction, &coefficient, canoniser);
        Ok(())
    }
}

impl FromStr for Expression {
    type Err = Error;

    fn from_str(text: &str) -> Result<Self, Error> {
        let mut reader = Reader { text, at: 0 };
        let mut out = Self::default();
        let mut canoniser = Canoniser::default();
        let mut negative = reader.take('-');
        if !negative {
            reader.take('+');
        }
        loop {
            reader.term(negative, &mut out, &mut canoniser)?;
            reader.space();
            if reader.rest().is_empty() {
                return Ok(out);
            }
            negative = if reader.take('-') {
                true
            } else if reader.take('+') {
                false
            } else {
                return reader.fail("a sign or the end");
            };
        }
    }
}
