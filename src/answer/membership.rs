//! Membership in the displayed fibre with one sift per query.

use std::borrow::Cow;

use crate::analysis::{AnalysisError, Embedding};
use crate::group::{Permutation, PermutationError, StabilizerChain};
use crate::network::Move;
use crate::{Generator, PermutationDomain, validate_permutation};

use super::{Canon, OpenCanon, Size, WordCanon};

// Keep every moved point and both sign points. Unlike a canonical search,
// membership needs no fixed position or label, even a label in the word.
// The action on words is always evaluated on the *original* domains.
const OMITTED: usize = usize::MAX;

#[derive(Debug)]
pub(super) struct PointSupport {
    rank: Vec<usize>,
    degree: usize,
}

impl PointSupport {
    // All maps have been validated by the caller. A position pullback and
    // its inverse have exactly the same fixed points.
    pub(super) fn new(
        embedding: &Embedding,
        generators: &[Generator],
    ) -> Result<Self, AnalysisError> {
        // The trivial chain stores no transversals, even at a huge degree.
        // Do not allocate a rank table just to reject an undersized submission.
        if generators.is_empty() {
            return Ok(Self {
                rank: Vec::new(),
                degree: embedding.degree,
            });
        }
        let mut rank = Vec::new();
        rank.try_reserve_exact(embedding.degree)?;
        rank.resize(embedding.degree - 2, OMITTED);
        for g in generators {
            let (positions, labels) = rank.split_at_mut(g.positions.len());
            for (block, map) in [(positions, &g.positions), (labels, &g.labels)] {
                for (i, &j) in map.iter().enumerate() {
                    if i != j {
                        block[i] = 0;
                    }
                }
            }
        }
        rank.extend([0, 0]);
        let mut degree = 0;
        for r in &mut rank {
            if *r != OMITTED {
                *r = degree;
                degree += 1;
            }
        }
        if degree == embedding.degree {
            rank = Vec::new();
        }
        Ok(Self { rank, degree })
    }

    /// Reject motion on omitted points *before* projecting. Otherwise an
    /// outsider moving only a fixed pair could pass as the identity.
    pub(super) fn project(&self, g: Permutation) -> Result<Option<Permutation>, PermutationError> {
        if self.rank.is_empty() {
            return Ok(Some(g));
        }
        let mut images = Vec::with_capacity(self.degree);
        for (i, &j) in g.images().iter().enumerate() {
            if self.rank[i] == OMITTED {
                if i != j {
                    return Ok(None);
                }
            } else {
                images.push(self.rank[j]);
            }
        }
        Permutation::new(images).map(Some)
    }

    pub(super) fn chain(
        &self,
        embedding: &Embedding,
        generators: &[Generator],
    ) -> Result<StabilizerChain, AnalysisError> {
        let mut moves = Vec::with_capacity(generators.len());
        for g in generators {
            let p = self
                .project(embedding.encode(g)?)?
                .expect("the support includes every point moved by a generator");
            moves.push(p);
        }
        Ok(StabilizerChain::build(self.degree, &moves)?)
    }
}

/// A prepared membership test for the displayed coset. A negative answer
/// excludes *all* transports only for a complete input stabiliser.
///
/// Permutations are checked in the native convention of the witness. The
/// inverse and chain are prepared once, without an orbit search.
#[derive(Debug)]
pub struct Transports<'a, T: ?Sized> {
    witness: &'a T,
    inverse: Permutation,
    chain: Cow<'a, StabilizerChain>,
    support: Option<PointSupport>,
}

impl<T: ?Sized> Transports<'_, T> {
    fn contains_encoded(&self, g: &Permutation) -> Result<bool, PermutationError> {
        let residue = g.then(&self.inverse)?;
        match &self.support {
            None => Ok(self.chain.contains(&residue)),
            Some(support) => Ok(support
                .project(residue)?
                .is_some_and(|p| self.chain.contains(&p))),
        }
    }
}

impl<'a> WordCanon<'a> {
    /// Prepare a membership test on just the moved points and sign. Reuse an
    /// existing coset result's lazy chain when every point is active.
    pub fn transports(&self) -> Result<Transports<'a, Generator>, AnalysisError> {
        let t = self.transporter;
        let embedding = Embedding::new(t.positions.len(), t.labels.len())?;
        let support = PointSupport::new(&embedding, self.stabiliser)?;
        let chain = match self.size {
            Size::Coset(solved) if support.rank.is_empty() => {
                Cow::Borrowed(solved.stabiliser_chain())
            }
            _ => Cow::Owned(support.chain(&embedding, self.stabiliser)?),
        };
        Ok(Transports {
            witness: t,
            inverse: embedding.encode(t)?.inverse(),
            chain,
            support: Some(support),
        })
    }
}

impl Transports<'_, Generator> {
    /// Test a signed map, including its action on labels absent from the word.
    /// A valid permutation outside the permitted group returns `Ok(false)`.
    pub fn contains(&self, candidate: &Generator) -> Result<bool, AnalysisError> {
        let n = self.witness.positions.len();
        let m = self.witness.labels.len();
        validate_permutation(&candidate.positions, n, 0, PermutationDomain::Positions)?;
        validate_permutation(&candidate.labels, m, 0, PermutationDomain::Labels)?;
        let g = Embedding::new(n, m)?.encode(candidate)?;
        Ok(self.contains_encoded(&g)?)
    }
}

impl<'a, R: ?Sized, C> Canon<'a, R, [usize], [Vec<usize>], C> {
    /// Prepare membership for a vertex or flag pushforward.
    pub fn transports(&self) -> Result<Transports<'a, [usize]>, PermutationError> {
        let moves = self
            .stabiliser
            .iter()
            .cloned()
            .map(Permutation::new)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Transports {
            witness: self.transporter,
            inverse: Permutation::new(self.transporter.to_vec())?.inverse(),
            chain: Cow::Owned(StabilizerChain::build(self.transporter.len(), &moves)?),
            support: None,
        })
    }
}

impl Transports<'_, [usize]> {
    /// Test a pushforward on the declared points.
    pub fn contains(&self, candidate: &[usize]) -> Result<bool, PermutationError> {
        self.contains_encoded(&Permutation::new(candidate.to_vec())?)
    }
}

impl OpenCanon<'_> {
    /// Test all components of a move, including invisible occurrences and sign.
    pub fn contains_transport(&self, candidate: &Move) -> bool {
        candidate
            .then(&self.transporter.inverse())
            .is_ok_and(|g| self.stabiliser.contains(&g))
    }
}
