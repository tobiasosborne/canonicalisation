//! Fusion states of paired defects, stored as a matching with signs.

use std::collections::HashMap;
use std::ops::Range;

use super::braid::{Braid, Crossing, compatible};
use super::{Channel, DefectError, Dyadic, Exchange, Signed, check_count};

/// A fusion state in which every defect shares a definite channel with one partner.
///
/// Four bytes per defect determine the state up to a phase. Equality of two
/// values is equality of rays with the same exchange data.
///
/// Exchanges and pairwise measurements stay within this class and take
/// constant time. A measurement of the joint charge of four or more defects
/// can leave it. Such charges can be queried with [`parity`](Self::parity), but
/// not projected.
///
/// For an odd number of defects, add one more defect at the right end and never
/// exchange or measure it. The fusion space and all remaining operators are
/// unchanged.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct DefectState {
    exchange: Exchange,
    /// `links[i]` is the partner `j` of `i` and the sign `s(i, j)` for which
    /// `-i s(i, j) g_i g_j` fixes the state. Hence `s(j, i) = -s(i, j)`.
    links: Vec<Signed>,
}

/// The outcome of a measurement and its probability.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Measurement {
    /// The channel found.
    pub channel: Channel,
    /// The probability of this channel, one or one half.
    pub probability: Dyadic,
}

/// The squared overlap of two states with the evidence for it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Overlap {
    probability: Dyadic,
    cycles: usize,
    conflict: Option<Vec<usize>>,
}

impl Overlap {
    /// Returns the squared modulus of the inner product of unit vectors.
    pub fn probability(&self) -> Dyadic {
        self.probability
    }

    /// Returns the number of cycles formed by the partners in both states.
    ///
    /// Without a conflict, `m` pairs and `c` cycles give probability `2^(c - m)`.
    pub fn cycles(&self) -> usize {
        self.cycles
    }

    /// For orthogonal states, returns an increasing set of defects whose joint
    /// charge is definite in both states and differs.
    pub fn conflict(&self) -> Option<&[usize]> {
        self.conflict.as_deref()
    }
}

impl DefectState {
    /// Creates `pairs` neighbouring pairs from the vacuum.
    ///
    /// # Errors
    ///
    /// There may be at most [`MAX_DEFECTS`](super::MAX_DEFECTS) defects.
    pub fn vacuum(exchange: Exchange, pairs: usize) -> Result<Self, DefectError> {
        let count = pairs.saturating_mul(2);
        check_count(count)?;
        Ok(Self {
            exchange,
            links: (0..count).map(|i| Signed::new(i ^ 1, i % 2 == 1)).collect(),
        })
    }

    /// Returns the basis state in which defects `2j` and `2j + 1` have channel
    /// `channels[j]`.
    ///
    /// # Errors
    ///
    /// There may be at most [`MAX_DEFECTS`](super::MAX_DEFECTS) defects.
    pub fn basis(exchange: Exchange, channels: &[Channel]) -> Result<Self, DefectError> {
        let mut state = Self::vacuum(exchange, channels.len())?;
        for (links, channel) in state.links.chunks_exact_mut(2).zip(channels) {
            for link in links {
                *link = link.flip(channel.is_fermion());
            }
        }
        Ok(state)
    }

    /// Returns the state in which each listed pair has the listed channel.
    ///
    /// The channel refers to `P_ij` with `i < j`, whichever defect is given first.
    ///
    /// # Errors
    ///
    /// The count must be valid and every defect must occur in exactly one pair.
    pub fn from_pairs(
        exchange: Exchange,
        count: usize,
        pairs: impl IntoIterator<Item = (usize, usize, Channel)>,
    ) -> Result<Self, DefectError> {
        check_count(count)?;
        // A defect linked to itself is not yet paired.
        let mut links: Vec<_> = (0..count).map(|i| Signed::new(i, false)).collect();
        let free = |links: &[Signed], defect: usize| match links.get(defect) {
            None => Err(DefectError::Range { defect, count }),
            Some(link) if link.defect() != defect => Err(DefectError::Repeated { defect }),
            Some(_) => Ok(()),
        };
        for (i, j, channel) in pairs {
            free(&links, i)?;
            free(&links, j)?;
            if i == j {
                return Err(DefectError::Repeated { defect: i });
            }
            link(&mut links, i, j, channel.is_fermion() ^ (i > j));
        }
        let lone = links.iter().enumerate().find(|(i, x)| x.defect() == *i);
        match lone {
            Some((defect, _)) => Err(DefectError::Unpaired { defect }),
            None => Ok(Self { exchange, links }),
        }
    }

    /// Returns the local exchange data.
    pub fn exchange(&self) -> Exchange {
        self.exchange
    }

    /// Returns the number of defects.
    pub fn count(&self) -> usize {
        self.links.len()
    }

    /// Returns the partner of a defect and their channel.
    ///
    /// # Errors
    ///
    /// The defect must be in range.
    pub fn partner(&self, defect: usize) -> Result<(usize, Channel), DefectError> {
        self.check(defect)?;
        let link = self.links[defect];
        let negative = link.negative() ^ (link.defect() < defect);
        Ok((link.defect(), Channel::new(negative)))
    }

    /// Lists all pairs `(i, j, channel)` with `i < j` in order of `i`.
    pub fn pairs(&self) -> impl Iterator<Item = (usize, usize, Channel)> + '_ {
        let links = self.links.iter().enumerate();
        links
            .filter(|(i, link)| *i < link.defect())
            .map(|(i, link)| (i, link.defect(), Channel::new(link.negative())))
    }

    /// Exchanges two neighbouring defects.
    ///
    /// # Errors
    ///
    /// The position must have a right neighbour.
    pub fn cross(&mut self, crossing: Crossing) -> Result<(), DefectError> {
        crossing.check(self.count())?;
        let i = crossing.at;
        let (left, right) = (self.links[i], self.links[i + 1]);
        if left.defect() == i + 1 {
            return Ok(());
        }
        let negative = self.exchange.reversed() != crossing.inverse;
        link(
            &mut self.links,
            i,
            right.defect(),
            right.negative() ^ negative,
        );
        link(
            &mut self.links,
            i + 1,
            left.defect(),
            left.negative() ^ !negative,
        );
        Ok(())
    }

    /// Performs a whole braid in linear time.
    ///
    /// # Errors
    ///
    /// The braid needs the same count and exchange data.
    pub fn apply(&mut self, braid: &Braid) -> Result<(), DefectError> {
        compatible(
            (self.exchange, self.count()),
            (braid.exchange(), braid.count()),
        )?;
        let origins = braid.origins();
        let mut position = vec![0_u32; self.count()];
        for (j, origin) in origins.iter().enumerate() {
            position[origin.defect()] = j as u32;
        }
        self.links = origins
            .iter()
            .map(|origin| {
                let old = self.links[origin.defect()];
                let partner = position[old.defect()] as usize;
                let negative = origin.negative() ^ origins[partner].negative();
                Signed::new(partner, negative ^ old.negative())
            })
            .collect();
        Ok(())
    }

    /// Returns the channel of two defects, or `None` if both channels have
    /// probability one half.
    ///
    /// # Errors
    ///
    /// The defects must be distinct and in range.
    pub fn channel(&self, first: usize, second: usize) -> Result<Option<Channel>, DefectError> {
        self.check(second)?;
        let (partner, channel) = self.partner(first)?;
        if first == second {
            return Err(DefectError::Repeated { defect: first });
        }
        Ok((partner == second).then_some(channel))
    }

    /// Projects two defects onto a channel and returns its probability.
    ///
    /// If the defects were not partners, their former partners become partners
    /// of each other. This is entanglement swapping.
    ///
    /// # Errors
    ///
    /// The defects must be distinct and in range. A channel of probability zero
    /// cannot be selected.
    pub fn project(
        &mut self,
        first: usize,
        second: usize,
        channel: Channel,
    ) -> Result<Dyadic, DefectError> {
        let (i, j) = (first.min(second), first.max(second));
        match self.channel(i, j)? {
            Some(actual) if actual == channel => Ok(Dyadic::ONE),
            Some(_) => Err(DefectError::Impossible { first, second }),
            None => {
                let (left, right) = (self.links[i], self.links[j]);
                let sign = channel.is_fermion();
                // The sign along k-i-j-l is s(k, i) s(i, j) s(j, l).
                let outer = !left.negative() ^ sign ^ right.negative();
                link(&mut self.links, i, j, sign);
                link(&mut self.links, left.defect(), right.defect(), outer);
                Ok(Dyadic::HALF)
            }
        }
    }

    /// Measures the channel of two defects.
    ///
    /// `coin` supplies the outcome when both channels have probability one
    /// half. It is not called otherwise.
    ///
    /// # Errors
    ///
    /// The defects must be distinct and in range.
    pub fn measure(
        &mut self,
        first: usize,
        second: usize,
        coin: impl FnOnce() -> Channel,
    ) -> Result<Measurement, DefectError> {
        let known = self.channel(first, second)?;
        let channel = known.unwrap_or_else(coin);
        Ok(Measurement {
            channel,
            probability: self.project(first, second, channel)?,
        })
    }

    /// Returns the joint charge of an increasing, even set of defects, or
    /// `None` if both values have probability one half.
    ///
    /// The charge of `s_0 < s_1 < ...` is the value of `P_{s_0 s_1} P_{s_2 s_3} ...`.
    /// It is definite exactly when the set contains the partner of each member.
    /// For a set of size `k` this takes `O(k)` expected time.
    ///
    /// # Errors
    ///
    /// The set must be strictly increasing, in range and of even size.
    pub fn parity(&self, defects: &[usize]) -> Result<Option<Channel>, DefectError> {
        for (k, &defect) in defects.iter().enumerate() {
            self.check(defect)?;
            if k > 0 && defects[k - 1] >= defect {
                return Err(DefectError::Repeated { defect });
            }
        }
        if defects.len() % 2 == 1 {
            return Err(DefectError::OddSet {
                size: defects.len(),
            });
        }
        let ranks: HashMap<_, _> = defects.iter().enumerate().map(|(k, &x)| (x, k)).collect();
        Ok(self.closed_charge(
            defects.len(),
            |k| defects[k],
            |defect| ranks.get(&defect).copied(),
        ))
    }

    /// Returns the total charge of the defects in a range, or `None` if both
    /// values have probability one half.
    ///
    /// This is [`parity`](Self::parity) of consecutive defects without a table.
    ///
    /// # Errors
    ///
    /// The range must have even length and lie within `0..count`.
    pub fn segment(&self, range: Range<usize>) -> Result<Option<Channel>, DefectError> {
        let size = self.check_range(&range)?;
        if size % 2 == 1 {
            return Err(DefectError::OddSet { size });
        }
        Ok(self.closed_charge(
            size,
            |k| range.start + k,
            |defect| range.contains(&defect).then(|| defect - range.start),
        ))
    }

    /// Returns the number of pairs with exactly one member in the range.
    ///
    /// # Errors
    ///
    /// The range must lie within `0..count`.
    pub fn split_pairs(&self, range: Range<usize>) -> Result<usize, DefectError> {
        self.check_range(&range)?;
        let links = self.links[range.clone()].iter();
        Ok(links.filter(|link| !range.contains(&link.defect())).count())
    }

    /// Returns the total charge, which every operation here preserves.
    pub fn total(&self) -> Channel {
        self.closed_charge(self.count(), |k| k, Some)
            .expect("the set of all defects contains every partner")
    }

    /// Computes the squared overlap with another state in linear time.
    ///
    /// The value is also the probability of finding `other` by measuring the
    /// channels of all its pairs in this state.
    ///
    /// # Errors
    ///
    /// Both states need the same count and exchange data.
    pub fn overlap(&self, other: &Self) -> Result<Overlap, DefectError> {
        compatible(
            (self.exchange, self.count()),
            (other.exchange, other.count()),
        )?;
        let mut seen = vec![false; self.count()];
        let (mut cycles, mut conflict) = (0, None);
        for start in 0..self.count() {
            if seen[start] {
                continue;
            }
            cycles += 1;
            let compatible = walk(
                start,
                |i| self.links[i],
                |i| other.links[i],
                |i| seen[i] = true,
            );
            if !compatible && conflict.is_none() {
                conflict = Some(start);
            }
        }
        let conflict = conflict.map(|start| {
            let mut cycle = Vec::new();
            walk(
                start,
                |i| self.links[i],
                |i| other.links[i],
                |i| cycle.push(i),
            );
            cycle.sort_unstable();
            cycle
        });
        let probability = match conflict {
            Some(_) => Dyadic::ZERO,
            None => Dyadic::new((self.count() / 2 - cycles) as u64),
        };
        Ok(Overlap {
            probability,
            cycles,
            conflict,
        })
    }

    /// Places another line of defects to the right of this one.
    ///
    /// # Errors
    ///
    /// The exchange data must agree and the total count must stay in range.
    pub fn join(&self, right: &Self) -> Result<Self, DefectError> {
        if self.exchange != right.exchange {
            return Err(DefectError::Exchange);
        }
        let shift = self.count();
        check_count(shift.saturating_add(right.count()))?;
        let moved = right
            .links
            .iter()
            .map(|link| Signed::new(link.defect() + shift, link.negative()));
        Ok(Self {
            exchange: self.exchange,
            links: self.links.iter().copied().chain(moved).collect(),
        })
    }

    /// Separates the defects in a range from the others.
    ///
    /// The first result contains the range and the second the remaining
    /// defects in their old order. All channels within each part are unchanged.
    /// Measuring two neighbours and separating them fuses them. If their
    /// channel is the fermion, the total charge of the others differs from the
    /// old total.
    ///
    /// # Errors
    ///
    /// No pair may have one member inside and one outside the range.
    pub fn separate(&self, range: Range<usize>) -> Result<(Self, Self), DefectError> {
        let size = self.check_range(&range)?;
        let inside = &self.links[range.clone()];
        if let Some(k) = inside.iter().position(|x| !range.contains(&x.defect())) {
            return Err(DefectError::Split {
                defect: range.start + k,
            });
        }
        let part = |links: Vec<Signed>| Self {
            exchange: self.exchange,
            links,
        };
        let shift = |link: &Signed, by: usize| Signed::new(link.defect() - by, link.negative());
        let outside = self.links[..range.start]
            .iter()
            .chain(&self.links[range.end..]);
        Ok((
            part(inside.iter().map(|x| shift(x, range.start)).collect()),
            part(
                outside
                    .map(|x| shift(x, if x.defect() < range.start { 0 } else { size }))
                    .collect(),
            ),
        ))
    }

    /// Computes the charge of the set `defect(0) < defect(1) < ...`.
    fn closed_charge(
        &self,
        size: usize,
        defect: impl Fn(usize) -> usize,
        rank: impl Fn(usize) -> Option<usize>,
    ) -> Option<Channel> {
        // The reference state pairs ranks 2k and 2k + 1 in the vacuum channel.
        let mut links = Vec::with_capacity(size);
        for k in 0..size {
            let link = self.links[defect(k)];
            links.push(Signed::new(rank(link.defect())?, link.negative()));
        }
        let mut seen = vec![false; size];
        let mut fermion = false;
        for start in 0..size {
            if !seen[start] {
                fermion ^= !walk(
                    start,
                    |k| links[k],
                    |k| Signed::new(k ^ 1, k % 2 == 1),
                    |k| seen[k] = true,
                );
            }
        }
        Some(Channel::new(fermion))
    }

    fn check(&self, defect: usize) -> Result<(), DefectError> {
        let count = self.count();
        if defect >= count {
            return Err(DefectError::Range { defect, count });
        }
        Ok(())
    }

    fn check_range(&self, range: &Range<usize>) -> Result<usize, DefectError> {
        let count = self.count();
        if range.end > count {
            return Err(DefectError::Range {
                defect: range.end - 1,
                count,
            });
        }
        if range.start > range.end {
            return Err(DefectError::Repeated {
                defect: range.start,
            });
        }
        Ok(range.end - range.start)
    }
}

/// Stores `s(i, j)` and `s(j, i) = -s(i, j)`.
fn link(links: &mut [Signed], i: usize, j: usize, negative: bool) {
    links[i] = Signed::new(j, negative);
    links[j] = Signed::new(i, !negative);
}

/// Follows links of two matchings alternately and reports each defect once.
///
/// Returns whether the product of the signs around the cycle is -1, which
/// means that the two sets of channels on the cycle are compatible.
fn walk(
    start: usize,
    first: impl Fn(usize) -> Signed,
    second: impl Fn(usize) -> Signed,
    mut visit: impl FnMut(usize),
) -> bool {
    let (mut defect, mut negative) = (start, false);
    loop {
        visit(defect);
        let link = first(defect);
        visit(link.defect());
        let back = second(link.defect());
        negative ^= link.negative() ^ back.negative();
        defect = back.defect();
        if defect == start {
            return negative;
        }
    }
}
