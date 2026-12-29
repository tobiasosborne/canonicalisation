use std::sync::OnceLock;

use crate::Sign;
use crate::sparse::{Graph, Labelling};

use super::{Canon, Coefficient, Convention, Replay, Size, Subject, Support};

/// A graph and vertex pushforwards. Its ordering differs from the signed
/// word order and can also differ from the sparse coverage order.
pub type SparseCanon<'a> = Canon<'a, Graph, [usize], [Vec<usize>]>;

/// A solver result tied to its source. The graph at the other end of the
/// transporter is materialised only when a view or check needs it.
#[derive(Debug)]
pub struct SparseAnswer<'a> {
    input: &'a Graph,
    labelling: Labelling,
    image: OnceLock<Graph>,
}

impl<'a> SparseAnswer<'a> {
    /// Run the ordinary sparse engine without a coverage proof.
    pub fn solve(input: &'a Graph) -> Self {
        Self {
            input,
            labelling: input.canonicalise(),
            image: OnceLock::new(),
        }
    }

    /// The specialist output, without rebuilding a graph.
    pub fn labelling(&self) -> &Labelling {
        &self.labelling
    }

    /// Borrow the solver's claims. No independently checked coverage is implied.
    pub fn canon(&self) -> SparseCanon<'_> {
        let representative = self.image.get_or_init(|| {
            self.input
                .relabel(&self.labelling.image)
                .expect("the sparse solver returns a permutation")
        });
        view(representative, &self.labelling)
    }

    /// Check the displayed witnesses. Canonicality and generation of the
    /// whole stabiliser remain producer assertions.
    pub fn check(&self) -> Option<SparseCanon<'_>> {
        let mut result = check_sparse(self.input, self.canon().representative, &self.labelling)?;
        result.evidence.origin = Support::Produced;
        Some(result)
    }
}

fn view<'a>(representative: &'a Graph, labelling: &'a Labelling) -> SparseCanon<'a> {
    Canon::produced(
        Convention::Sparse,
        representative,
        &labelling.image,
        &labelling.generators,
        Size::Count(&labelling.order),
        Coefficient::Scalar(Sign::Positive),
    )
}

/// Check an **untrusted** sparse record against the caller's graph and
/// representative. An empty subgroup of generators of order one is a legal
/// lower bound. Passing that check confers no canonicality or coverage.
/// Returns `None` on a malformed map, incorrect image, non-fixer or wrong count.
pub fn check_sparse<'a>(
    input: &'a Graph,
    representative: &'a Graph,
    labelling: &'a Labelling,
) -> Option<SparseCanon<'a>> {
    if !labelling.check_witnesses(input, representative) {
        return None;
    }
    let mut result = view(representative, labelling);
    result.evidence.origin = Support::Claimed;
    result.evidence.replay = Replay::Witnesses {
        subject: Subject::Sparse(input),
        // The graph action has the trivial character by definition.
        coefficient: true,
    };
    Some(result)
}
