//! All signed transports between two independently canonicalised words.
//!
//! The set is empty exactly when the two minima differ. Otherwise one
//! witness and the source stabiliser describe every possible transport.
//! Membership takes one stabiliser sift and no further orbit search.
//!
//! ```
//! use canonicalisation::{Generator, Sign, coset};
//!
//! let flip = Generator { negative: true, positions: vec![1, 0], labels: vec![0, 1] };
//! let group = std::slice::from_ref(&flip);
//! let a = coset::canonicalise(&[1, 0], 2, group, 16)?;
//! let b = coset::canonicalise(&[0, 1], 2, group, 16)?;
//! let arrows = a.transporters_to(&b)?.unwrap();
//! assert_eq!(arrows.witness(), &flip);
//! assert_eq!(arrows.sign(), Sign::Negative);
//! assert!(arrows.contains(&flip)?);
//! assert_eq!(arrows.order_decimal(), "1");
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use std::fmt;

use crate::analysis::{AnalysisError, Embedding};
use crate::coset::CosetCanonicalisation;
use crate::group::{Permutation, StabilizerChain};
use crate::{CanonicalisationError, Generator, Sign, validate_action};

/// An invalid comparison or a failure to construct the required permutation.
#[derive(Debug)]
pub enum TransportError {
    /// Position or label counts differ.
    DifferentDomains,
    /// The two generating sets define different signed permutation groups.
    DifferentGroups,
    /// A candidate is not a valid permutation of the declared domains.
    InvalidCandidate(CanonicalisationError),
    /// The dense representation could not be constructed.
    Analysis(AnalysisError),
}

impl fmt::Display for TransportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DifferentDomains => f.write_str("the position or label domains differ"),
            Self::DifferentGroups => f.write_str("the signed permutation groups differ"),
            Self::InvalidCandidate(e) => write!(f, "invalid transport candidate ({e})"),
            Self::Analysis(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for TransportError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::InvalidCandidate(e) => Some(e),
            Self::Analysis(e) => Some(e),
            _ => None,
        }
    }
}

impl From<AnalysisError> for TransportError {
    fn from(error: AnalysisError) -> Self {
        Self::Analysis(error)
    }
}

/// A nonempty transporter set, borrowing the two existing stabiliser chains.
///
/// Write products in application order. For witness `w`, the transports
/// are exactly `Aut(source) w = w Aut(target)`. Every element occurs once
/// in either description. Sign-reversing automorphisms remain present.
#[derive(Debug)]
pub struct Transporters<'a> {
    source: &'a CosetCanonicalisation,
    target: &'a CosetCanonicalisation,
    witness: Generator,
    inverse: Permutation,
}

impl CosetCanonicalisation {
    /// Compares the original inputs using their canonical forms.
    ///
    /// `Ok(None)` means distinct orbits under the same signed group.
    /// Two different presentations of that group are allowed. The groups
    /// are compared by mutual membership of their strong generators.
    ///
    /// # Errors
    ///
    /// Returns an error for different domains, different signed groups, or
    /// failure to construct the dense transport.
    pub fn transporters_to<'a>(
        &'a self,
        target: &'a Self,
    ) -> Result<Option<Transporters<'a>>, TransportError> {
        let n = self.word().len();
        let m = self.transporter().labels.len();
        if n != target.word().len() || m != target.transporter().labels.len() {
            return Err(TransportError::DifferentDomains);
        }
        let left = self.group_chain();
        let right = target.group_chain();
        if !left.strong_generators().eq(right.strong_generators())
            && !(left.strong_generators().all(|g| right.contains(g))
                && right.strong_generators().all(|g| left.contains(g)))
        {
            return Err(TransportError::DifferentGroups);
        }
        if self.word() != target.word() {
            return Ok(None);
        }
        let embedding = Embedding::new(n, m)?;
        let t = embedding.encode(self.transporter())?;
        let u = embedding.encode(target.transporter())?;
        let w = t.then(&u.inverse()).map_err(AnalysisError::from)?;
        Ok(Some(Transporters {
            source: self,
            target,
            witness: embedding.decode(&w)?,
            inverse: w.inverse(),
        }))
    }
}

impl Transporters<'_> {
    /// One group element taking the source input to the target input.
    pub fn witness(&self) -> &Generator {
        &self.witness
    }

    /// The stabiliser acting before the witness.
    pub fn source_stabiliser(&self) -> &StabilizerChain {
        self.source.stabiliser_chain()
    }

    /// The stabiliser acting after the witness.
    pub fn target_stabiliser(&self) -> &StabilizerChain {
        self.target.stabiliser_chain()
    }

    /// Exact number of transports, including both signs when present.
    pub fn order_decimal(&self) -> String {
        self.source_stabiliser().order_decimal()
    }

    /// The signs of all transports. [`Sign::Zero`] means both signs occur.
    pub fn sign(&self) -> Sign {
        if self.source.odd_stabiliser().is_some() {
            Sign::Zero
        } else if self.witness.negative {
            Sign::Negative
        } else {
            Sign::Positive
        }
    }

    /// A negative element that can precede the witness to reverse its sign.
    pub fn odd_stabiliser(&self) -> Option<&Generator> {
        self.source.odd_stabiliser()
    }

    /// Checks the group label as well as its effect on the input word.
    /// A valid permutation outside the permitted group returns `Ok(false)`.
    ///
    /// # Errors
    ///
    /// Returns an error for a malformed permutation or if the dense
    /// representation cannot be constructed.
    pub fn contains(&self, candidate: &Generator) -> Result<bool, TransportError> {
        let n = self.witness.positions.len();
        let m = self.witness.labels.len();
        validate_action(self.source.word(), m, std::slice::from_ref(candidate))
            .map_err(TransportError::InvalidCandidate)?;
        let g = Embedding::new(n, m)?.encode(candidate)?;
        let k = g.then(&self.inverse).map_err(AnalysisError::from)?;
        Ok(self.source_stabiliser().contains(&k))
    }
}
