//! Linear canonicalisation of a product of identical commuting vectors.
//!
//! Every slot is a distinct dummy end. Consequently the word is itself
//! the forward occurrence transporter to the range. Every legal relabelling
//! determines a unique transporter between any two words in this frame.
//! The proof and format are in [the vector contraction note](../docs/proofs/vector.md).

use crate::Sign;
use crate::tensor::{Document, Grade, Metric};
use std::io::{self, Write};
use std::ops::Range;

/// A signed move between two written products. Both maps are pushforwards.
/// At the destination of factor i the new label is the image of its old label.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Transport {
    /// Forward occurrence permutation.
    pub occurrences: Vec<usize>,
    /// Forward permutation of dummy ends.
    pub labels: Vec<usize>,
    /// Total sign, counting both permutations.
    pub negative: bool,
}

/// Simultaneous disjoint transpositions, each given as two endpoints.
/// Only the first `count` transpositions are active.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Exchange {
    /// Pairs of input factors to exchange.
    pub occurrences: [(usize, usize); 2],
    /// Pairs of dummy labels to exchange.
    pub labels: [(usize, usize); 2],
    /// One for an end flip, two for a whole-pair exchange.
    pub count: usize,
    /// Total sign, including the sign of the occurrence permutation.
    pub negative: bool,
}

/// A factorised order `factorial(occurrences) * 2^flips * factorial(pairs)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Order {
    /// Number of freely exchangeable vector occurrences.
    pub occurrences: usize,
    /// Number of independently reversible pairs.
    pub flips: usize,
    /// Number of freely exchangeable pairs.
    pub pairs: usize,
}

/// The canonical range, a transporter and an implicit full stabiliser.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Contraction {
    word: Vec<usize>,
    inverse: Vec<usize>,
    metric: Metric,
    odd: bool,
    parity: bool,
}

impl Contraction {
    /// Check the exact rank-one fragment and find the sign by cycle counting.
    /// No square array or large factorial is formed.
    ///
    /// # Errors
    ///
    /// Rejects any other declarations, a wrong kind, an invalid factor,
    /// an incorrect number of dummy ends, a duplicate or an out-of-range label.
    pub fn from_document(doc: &Document) -> Result<Self, &'static str> {
        let decl = &doc.declarations;
        let ([metric], [kind], [pairs]) = (
            decl.types.as_slice(),
            decl.kinds.as_slice(),
            doc.monomial.pairs.as_slice(),
        ) else {
            return Err("expected one type and one vector kind");
        };
        if !decl.names.is_empty() || kind.ordered || kind.slots != [0] || !kind.moves.is_empty() {
            return Err("expected a commuting vector with no names or slot moves");
        }
        let n = doc.monomial.factors.len();
        if pairs.checked_mul(2) != Some(n) {
            return Err("wrong number of vector factors");
        }
        let mut word = Vec::with_capacity(n);
        let mut inverse = vec![n; n];
        for (i, factor) in doc.monomial.factors.iter().enumerate() {
            let (0, &[j]) = (factor.kind, factor.labels.as_slice()) else {
                return Err("invalid vector factor");
            };
            if j >= n || inverse[j] != n {
                return Err("dummy ends must form a permutation");
            }
            inverse[j] = i;
            word.push(j);
        }
        let mut seen = vec![false; n];
        // (-1)^(size - cycles). The size is even.
        let mut parity = false;
        for start in 0..n {
            if !seen[start] {
                parity = !parity;
                let mut i = start;
                while !seen[i] {
                    seen[i] = true;
                    i = word[i];
                }
            }
        }
        Ok(Self {
            word,
            inverse,
            metric: *metric,
            odd: kind.grade == Grade::Odd,
            parity,
        })
    }

    /// The least word, also when the coefficient vanishes.
    pub fn image(&self) -> Range<usize> {
        0..self.word.len()
    }

    /// A forward occurrence transporter to the least word with all labels fixed.
    pub fn transporter(&self) -> &[usize] {
        &self.word
    }

    /// Sign bit of the specified transporter, even on cancellation.
    pub fn transporter_negative(&self) -> bool {
        self.odd && self.parity
    }

    fn flip_negative(&self) -> bool {
        self.odd ^ (self.metric == Metric::Antisymmetric)
    }

    /// The coefficient of the canonical form.
    pub fn sign(&self) -> Sign {
        if self.metric != Metric::None && !self.word.is_empty() && self.flip_negative() {
            Sign::Zero
        } else if self.transporter_negative() {
            Sign::Negative
        } else {
            Sign::Positive
        }
    }

    /// Order of the group of all moves.
    pub fn group_order(&self) -> Order {
        Order {
            occurrences: self.word.len(),
            ..self.stabiliser_order()
        }
    }

    /// Order of the stabiliser and of every transport fibre.
    pub fn stabiliser_order(&self) -> Order {
        let pairs = self.word.len() / 2;
        Order {
            occurrences: 0,
            flips: if self.metric == Metric::None {
                0
            } else {
                pairs
            },
            pairs,
        }
    }

    /// All adjacent pair exchanges followed by one flip per reversible pair.
    /// The simultaneous occurrence exchanges are forced by the labels.
    pub fn stabiliser_generators(&self) -> impl Iterator<Item = Exchange> + '_ {
        let order = self.stabiliser_order();
        let rename = (1..order.pairs).map(|p| {
            let i = 2 * p;
            self.exchange([(i - 2, i), (i - 1, i + 1)], 2, false)
        });
        let flips = (0..order.flips)
            .map(|p| self.exchange([(2 * p, 2 * p + 1), (0, 0)], 1, self.flip_negative()));
        rename.chain(flips)
    }

    fn exchange(&self, labels: [(usize, usize); 2], count: usize, negative: bool) -> Exchange {
        Exchange {
            labels,
            occurrences: labels.map(|(i, j)| (self.inverse[i], self.inverse[j])),
            count,
            negative,
        }
    }

    /// The unique transporter with the specified pair permutation and source
    /// flips. Returns `None` if the frames differ or the label move is illegal.
    pub fn transport_to(
        &self,
        target: &Self,
        pairs: &[usize],
        flips: &[bool],
    ) -> Option<Transport> {
        let n = self.word.len() / 2;
        if target.word.len() != self.word.len()
            || self.metric != target.metric
            || self.odd != target.odd
            || pairs.len() != n
            || flips.len() != n
        {
            return None;
        }
        let mut labels = Vec::with_capacity(self.word.len());
        let mut seen = vec![false; n];
        let mut negative = self.transporter_negative() ^ target.transporter_negative();
        for (&j, &flip) in pairs.iter().zip(flips) {
            if j >= n || seen[j] || (flip && self.metric == Metric::None) {
                return None;
            }
            seen[j] = true;
            labels.extend([2 * j + usize::from(flip), 2 * j + usize::from(!flip)]);
            negative ^= flip && self.flip_negative();
        }
        let occurrences = self
            .word
            .iter()
            .map(|&x| target.inverse[labels[x]])
            .collect();
        Some(Transport {
            occurrences,
            labels,
            negative,
        })
    }

    /// Write constant-field evidence for `canon-vector-check`.
    ///
    /// # Errors
    ///
    /// Propagates output failures.
    pub fn write_certificate(&self, out: &mut impl Write) -> io::Result<()> {
        let parity = if self.parity { '-' } else { '+' };
        let sign = match self.sign() {
            Sign::Positive => '+',
            Sign::Negative => '-',
            Sign::Zero => '0',
        };
        writeln!(out, "vector-v1 {} {parity} {sign}", self.word.len() / 2)
    }
}
