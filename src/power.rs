//! Many identical components, each with its own local action.
//!
//! The input declares a wreath product. A move records a local signed
//! permutation per occurrence and a permutation of the occurrences. In
//! particular two local negative identities remain distinct moves even
//! when their combined sign is positive. Hidden symmetries are counted.
//!
//! The only certificate bytes needed are those of the base action. The
//! caller supplies the multiplicity and exchange convention to both
//! [Power::new] and the Lean checker `canon-power-check`.

use crate::coset::Certificate;
use crate::order::Order;
use crate::{Generator, Sign};
use std::fmt;

/// The exact number `base^copies * copies!`, kept symbolic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Formula {
    pub base: Order,
    pub copies: usize,
}

impl fmt::Display for Formula {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{}^{} * {}!", self.base, self.copies, self.copies)
    }
}

/// A generator of the full input stabiliser. The other components stay fixed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Fixer<'a> {
    /// Apply one base stabiliser generator at a specified occurrence.
    Local { at: usize, generator: &'a Generator },
    /// Exchange two occurrences.
    Swap {
        first: usize,
        second: usize,
        negative: bool,
    },
}

/// A shared base certificate, with no allocation per occurrence.
#[derive(Clone, Copy, Debug)]
pub struct Power<'a> {
    base: &'a Certificate,
    copies: usize,
    negative: bool,
}

impl<'a> Power<'a> {
    /// The occurrences can be permuted freely. An exchange of two
    /// occurrences contributes the supplied sign bit.
    pub fn new(base: &'a Certificate, copies: usize, negative: bool) -> Self {
        Self {
            base,
            copies,
            negative,
        }
    }

    /// The least tuple consists of this many copies of the given word.
    pub fn representative(self) -> (usize, &'a [usize]) {
        (self.copies, self.base.word())
    }

    /// Apply this transporter at every occurrence and leave their order alone.
    pub fn transporter(self) -> (usize, &'a Generator) {
        (self.copies, self.base.transporter())
    }

    /// All local generators at all occurrences, together with all pair
    /// exchanges, generate the input stabiliser. Query one local generator.
    pub fn local(self, at: usize, index: usize) -> Option<Fixer<'a>> {
        let generator = self.base.stabiliser_generators().get(index)?;
        (at < self.copies).then_some(Fixer::Local { at, generator })
    }

    /// Query one whole-occurrence exchange.
    pub fn swap(self, first: usize, second: usize) -> Option<Fixer<'a>> {
        (first < self.copies && second < self.copies && first != second).then_some(Fixer::Swap {
            first,
            second,
            negative: self.negative,
        })
    }

    /// An odd input fixer if one exists, even when the representative is empty.
    pub fn odd_fixer(self) -> Option<Fixer<'a>> {
        if self.copies == 0 {
            return None;
        }
        if self.negative && self.copies >= 2 {
            return self.swap(0, 1);
        }
        self.base
            .stabiliser_generators()
            .iter()
            .find(|g| g.negative)
            .map(|generator| Fixer::Local { at: 0, generator })
    }

    /// The sign of the least tuple, or zero when both signs reach it.
    pub fn sign(self) -> Sign {
        if self.copies == 0 {
            Sign::Positive
        } else if self.base.sign() == Sign::Zero || (self.negative && self.copies >= 2) {
            Sign::Zero
        } else if self.copies % 2 == 1 {
            self.base.sign()
        } else {
            Sign::Positive
        }
    }

    /// Number of signed component moves, including occurrence exchanges.
    pub fn group_order(self) -> Formula {
        Formula {
            base: self.base.group_order(),
            copies: self.copies,
        }
    }

    /// Number of moves preserving the unsigned input tuple.
    pub fn stabiliser_order(self) -> Formula {
        Formula {
            base: self.base.stabiliser_order(),
            copies: self.copies,
        }
    }
}
