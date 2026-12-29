//! Membership in the displayed fibre with one sift per query.

use std::borrow::Cow;

use crate::analysis::{AnalysisError, Embedding};
use crate::group::{Permutation, PermutationError, StabilizerChain};
use crate::network::Move;
use crate::{Generator, PermutationDomain, validate_permutation};

use super::{Canon, OpenCanon, Size, WordCanon};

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
}

impl<T: ?Sized> Transports<'_, T> {
    fn contains_encoded(&self, g: &Permutation) -> Result<bool, PermutationError> {
        Ok(self.chain.contains(&g.then(&self.inverse)?))
    }
}

pub(super) fn word_chain(
    embedding: &Embedding,
    generators: &[Generator],
) -> Result<StabilizerChain, AnalysisError> {
    let moves = generators
        .iter()
        .map(|g| embedding.encode(g))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(StabilizerChain::build(embedding.degree, &moves)?)
}

impl<'a> WordCanon<'a> {
    /// Prepare a membership test, reusing an existing coset result's lazy
    /// chain. For other sources this builds a chain on the displayed generators.
    pub fn transports(&self) -> Result<Transports<'a, Generator>, AnalysisError> {
        let t = self.transporter;
        let embedding = Embedding::new(t.positions.len(), t.labels.len())?;
        let chain = match self.size {
            Size::Coset(solved) => Cow::Borrowed(solved.stabiliser_chain()),
            _ => Cow::Owned(word_chain(&embedding, self.stabiliser)?),
        };
        Ok(Transports {
            witness: t,
            inverse: embedding.encode(t)?.inverse(),
            chain,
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
