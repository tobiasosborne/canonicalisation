//! Directed QED diagrams, with optional setwise marks on propagators.
//! The specialist certificate describes the group on the representative.
//! Conjugate only when a caller asks for actual input permutations.

use std::borrow::Cow;
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;

use crate::Sign;
use crate::qed::{Canonical, CertificateError, Class, Edge, Graph, GraphError, canonicalise};

use super::{Canon, Coefficient, Convention, Evidence, Replay, Size, Subject, Support};

/// The usual representative is a graph. A marked answer uses the graph
/// **and** the sorted edge set as one key. Both use vertex pushforwards.
pub type QedCanon<'a, R = Graph> = Canon<'a, R, [usize], QedGroup<'a>>;

/// A complete group on the input vertices. At most one permutation sends
/// the chosen root to each possible image, so the root list suffices.
#[derive(Debug)]
pub struct QedGroup<'a> {
    input: &'a Graph,
    certificate: Cow<'a, Canonical>,
    // Increasing indices in certificate.orbit. None keeps the entire group.
    members: Option<Vec<usize>>,
}

fn inverse(image: &[usize]) -> Vec<usize> {
    let mut back = vec![0; image.len()];
    for (v, &w) in image.iter().enumerate() {
        back[w] = v;
    }
    back
}

impl QedGroup<'_> {
    /// Number of group elements, including the identity.
    pub fn order(&self) -> usize {
        self.members
            .as_ref()
            .map_or(self.certificate.order, Vec::len)
    }

    /// Every input fixer once, starting with the identity. For a graph
    /// transport t and representative symmetry a, return t a t⁻¹ in
    /// written order. Only one permutation at a time needs to be expanded.
    pub fn elements(&self) -> impl ExactSizeIterator<Item = Vec<usize>> + '_ {
        let t = &self.certificate.image;
        let back = inverse(t);
        let mut symmetries = self.certificate.symmetries();
        let mut next = 0;
        (0..self.order()).map(move |i| {
            let index = self.members.as_ref().map_or(i, |members| members[i]);
            let a = symmetries.nth(index - next).expect("stored symmetry index");
            next = index + 1;
            t.iter().map(|&w| back[a[w]]).collect()
        })
    }

    /// Test an input permutation, including any setwise restriction.
    /// A malformed permutation returns false.
    pub fn contains(&self, image: &[usize]) -> bool {
        if self.input.relabel(image).as_ref() != Ok(self.input) {
            return false;
        }
        let Some(members) = &self.members else {
            return true;
        };
        // Having checked the underlying automorphism, one vertex suffices.
        let t = &self.certificate.image;
        let root = t.iter().position(|&w| w == 0).expect("vertex permutation");
        members
            .binary_search_by_key(&t[image[root]], |&i| self.certificate.orbit[i])
            .is_ok()
    }
}

/// A directed diagram answer bound to the original graph. Public, editable
/// [`Canonical`] records must first pass [`check_qed`].
#[derive(Debug)]
pub struct QedAnswer<'a> {
    group: QedGroup<'a>,
    evidence: Evidence<'a>,
}

impl<'a> QedAnswer<'a> {
    /// Run the existing directed solver. The initial view reports producer
    /// evidence only. Invalid or disconnected diagrams are rejected.
    pub fn solve(input: &'a Graph) -> Result<Self, GraphError> {
        Ok(Self {
            group: QedGroup {
                input,
                certificate: Cow::Owned(canonicalise(input)?),
                members: None,
            },
            evidence: Evidence::PRODUCED,
        })
    }

    /// The specialist result, including the orbit in canonical coordinates.
    pub fn canonical(&self) -> &Canonical {
        &self.group.certificate
    }

    /// Borrow the result without copying tables or expanding the group.
    pub fn canon(&self) -> QedCanon<'_> {
        let c = self.canonical();
        let mut view = graph_view(&c.graph, &c.image, &self.group);
        view.evidence = self.evidence;
        view
    }

    /// Replay all claims against the original input. The check uses
    /// [`Canonical::verify`], which shares the solver's rooted traversal.
    pub fn check(&self) -> Result<QedCanon<'_>, CertificateError> {
        let mut view = self.canon();
        if !view.evidence.complete_replay() {
            self.canonical().verify(self.group.input)?;
            view.evidence.replay = Replay::Complete(Subject::Qed(self.group.input));
        }
        Ok(view)
    }
}

/// Check **every** field of a caller's proposed answer before using its
/// indicated roots. The returned answer borrows both records immutably.
pub fn check_qed<'a>(
    input: &'a Graph,
    claim: &'a Canonical,
) -> Result<QedAnswer<'a>, CertificateError> {
    claim.verify(input)?;
    Ok(QedAnswer {
        group: QedGroup {
            input,
            certificate: Cow::Borrowed(claim),
            members: None,
        },
        evidence: Evidence {
            origin: Support::Claimed,
            replay: Replay::Complete(Subject::Qed(input)),
        },
    })
}

fn graph_view<'a, R>(
    representative: &'a R,
    transporter: &'a [usize],
    group: &'a QedGroup<'a>,
) -> QedCanon<'a, R> {
    Canon::produced(
        Convention::Qed,
        representative,
        transporter,
        group,
        Size::Small(group.order() as u128),
        Coefficient::Scalar(Sign::Positive),
    )
}

impl<'a, R> QedCanon<'a, R> {
    /// The underlying diagram's Wick sign is [`Class::negative`]. Vertex
    /// relabellings have the positive character even for a negative class.
    /// The symmetry denominator is the order of the displayed stabiliser.
    pub fn class(&self) -> &'a Class {
        &self.stabiliser.certificate.class
    }

    /// Membership in the full transport coset. A malformed map returns false.
    pub fn contains_transport(&self, candidate: &[usize]) -> bool {
        if candidate.len() != self.transporter.len() {
            return false;
        }
        let back = inverse(self.transporter);
        let mut residual = Vec::with_capacity(candidate.len());
        for &v in candidate {
            let Some(&w) = back.get(v) else {
                return false;
            };
            residual.push(w);
        }
        self.stabiliser.contains(&residual)
    }
}

/// Why an input is not a set of internal propagators.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QedMarkError {
    /// Includes a reversed photon pair, wrong fermion orientation or external leg.
    NotInternal(Edge),
    Duplicate,
}

impl fmt::Display for QedMarkError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotInternal(e) => write!(out, "no such internal propagator {e:?}"),
            Self::Duplicate => out.write_str("a propagator was marked twice"),
        }
    }
}

impl std::error::Error for QedMarkError {}

fn internal(g: &Graph, edge: Edge) -> bool {
    match edge {
        Edge::Fermion { from, to } => to < g.vertices() && g.next.get(from) == Some(&to),
        Edge::Photon { left, right } => {
            left < right && right < g.vertices() && g.photon[left] == right
        }
    }
}

fn push(edge: Edge, image: &[usize]) -> Edge {
    match edge {
        Edge::Fermion { from, to } => Edge::Fermion {
            from: image[from],
            to: image[to],
        },
        Edge::Photon { left, right } => Edge::Photon {
            left: image[left].min(image[right]),
            right: image[left].max(image[right]),
        },
    }
}

/// A joint comparison key. The edges are in the numbering of this graph.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct QedMarkedGraph<'a> {
    pub graph: &'a Graph,
    pub edges: Vec<Edge>,
}

/// A second quotient obtained from the unmarked group without another
/// graph search. The members of the marked set can be interchanged.
#[derive(Debug)]
pub struct QedMarked<'a> {
    representative: QedMarkedGraph<'a>,
    transporter: Cow<'a, [usize]>,
    group: QedGroup<'a>,
    evidence: Evidence<'a>,
}

impl QedMarked<'_> {
    /// Only [checking the marked claim](check_qed_mark) upgrades this view.
    /// Replaying the underlying graph alone leaves the mark unchecked.
    pub fn canon(&self) -> QedCanon<'_, QedMarkedGraph<'_>> {
        let mut view = graph_view(&self.representative, &self.transporter, &self.group);
        view.evidence = self.evidence;
        view
    }

    /// Take an editable snapshot for replay against a separate caller input.
    pub fn claim(&self) -> QedMarkClaim {
        let c = &self.group.certificate;
        QedMarkClaim {
            canonical: (**c).clone(),
            edges: self.representative.edges.clone(),
            image: self.transporter.to_vec(),
            roots: match &self.group.members {
                Some(kept) => kept.iter().map(|&i| c.orbit[i]).collect(),
                None => c.orbit.clone(),
            },
            multiplicity: self.multiplicity(),
            coefficient: Sign::Positive,
        }
    }

    /// Distinct placements of this set on the fixed, unmarked graph.
    pub fn multiplicity(&self) -> usize {
        self.group.certificate.order / self.group.order()
    }

    /// Carry one marked input to another, if both graph and marks agree
    /// after reduction. Precede the map by any source fixer for all choices.
    pub fn transporter_to(&self, other: &Self) -> Option<Vec<usize>> {
        if self.representative != other.representative {
            return None;
        }
        let back = inverse(&other.transporter);
        Some(self.transporter.iter().map(|&w| back[w]).collect())
    }
}

impl<'a> QedCanon<'a> {
    /// Mark a set of [internal edges](Graph::edges) in **input** coordinates.
    /// Fermions follow their arrows. Photons use the smaller endpoint first.
    /// The empty set is allowed. A repeated or absent edge is an error.
    ///
    /// The least sorted set over all transports breaks ties on the unmarked
    /// representative. A symmetry survives exactly when it preserves the set.
    ///
    /// ```
    /// use canonicalisation::{Sign, answer::QedAnswer, qed::{Edge, Graph}};
    /// let g = Graph { incoming: vec![], next: vec![1, 2, 3, 0], photon: vec![2, 3, 0, 1] };
    /// let answer = QedAnswer::solve(&g)?;
    /// let diagram = answer.check()?;
    /// assert!(diagram.class().negative);
    /// assert_eq!(diagram.coefficient().scalar(), Some(Sign::Positive));
    /// assert_eq!(diagram.stabiliser().order(), 4);
    /// let marked = diagram.mark(&[Edge::Photon { left: 1, right: 3 }])?;
    /// let view = marked.canon();
    /// assert_eq!(view.representative().edges, [Edge::Photon { left: 0, right: 2 }]);
    /// assert_eq!(view.stabiliser().order(), 2);
    /// assert_eq!(marked.multiplicity(), 2);
    /// assert!(view.contains_transport(view.transporter()));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn mark(&self, edges: &[Edge]) -> Result<QedMarked<'a>, QedMarkError> {
        let mut initial = Vec::with_capacity(edges.len());
        for &edge in edges {
            if !internal(self.stabiliser.input, edge) {
                return Err(QedMarkError::NotInternal(edge));
            }
            initial.push(push(edge, self.transporter));
        }
        initial.sort_unstable();
        if initial.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(QedMarkError::Duplicate);
        }

        let c = &*self.stabiliser.certificate;
        let mut transporter = Cow::Borrowed(self.transporter);
        let mut members = None;
        // The identity is first. A pinned graph needs no group expansion.
        if c.order > 1 && !initial.is_empty() {
            let mut kept = vec![0];
            let mut best = initial.clone();
            let mut scratch = Vec::with_capacity(initial.len());
            for (i, a) in c.symmetries().enumerate().skip(1) {
                scratch.clear();
                scratch.extend(initial.iter().map(|&e| push(e, &a)));
                scratch.sort_unstable();
                if scratch == initial {
                    kept.push(i);
                }
                if scratch < best {
                    std::mem::swap(&mut best, &mut scratch);
                    transporter = Cow::Owned(self.transporter.iter().map(|&v| a[v]).collect());
                }
            }
            initial = best;
            if kept.len() != c.order {
                members = Some(kept);
            }
        }
        Ok(QedMarked {
            representative: QedMarkedGraph {
                graph: self.representative,
                edges: initial,
            },
            transporter,
            group: QedGroup {
                input: self.stabiliser.input,
                certificate: Cow::Borrowed(c),
                members,
            },
            evidence: Evidence::PRODUCED,
        })
    }
}

/// An untrusted marked answer. The input graph and original edge set are
/// supplied separately to [`check_qed_mark`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QedMarkClaim {
    /// All unmarked fields, including the representative graph and Wick sign.
    pub canonical: Canonical,
    /// Sorted marked set on `canonical.graph`.
    pub edges: Vec<Edge>,
    /// First graph transport in symmetry order attaining this set.
    pub image: Vec<usize>,
    /// Subsequence of `canonical.orbit` for the setwise input stabiliser.
    pub roots: Vec<usize>,
    /// Number of distinct placements on the input graph.
    pub multiplicity: usize,
    /// Character of vertex relabelling, always [`Sign::Positive`].
    pub coefficient: Sign,
}

/// First failing part of a marked replay.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QedMarkCheckError {
    Graph(CertificateError),
    Mark(QedMarkError),
    Representative,
    Transport,
    Roots,
    Multiplicity,
    Coefficient,
}

impl fmt::Display for QedMarkCheckError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Graph(e) => e.fmt(out),
            Self::Mark(e) => e.fmt(out),
            Self::Representative => out.write_str("incorrect least marked set"),
            Self::Transport => out.write_str("incorrect first marked transport"),
            Self::Roots => out.write_str("incorrect marked stabiliser roots"),
            Self::Multiplicity => out.write_str("incorrect placement multiplicity"),
            Self::Coefficient => out.write_str("vertex relabelling must have positive sign"),
        }
    }
}

impl std::error::Error for QedMarkCheckError {}

/// Replay the unmarked certificate, then test the marked claims by acting
/// **on the input** with every input automorphism. This Rust check shares
/// graph traversal, symmetry expansion and edge pushforward with the solver.
///
/// ```
/// use canonicalisation::answer::{QedAnswer, Subject, check_qed_mark};
/// use canonicalisation::qed::{Edge, Graph};
/// let g = Graph { incoming: vec![], next: vec![1, 2, 3, 0], photon: vec![2, 3, 0, 1] };
/// let edges = [Edge::Photon { left: 1, right: 3 }];
/// let mut claim = QedAnswer::solve(&g)?.canon().mark(&edges)?.claim();
/// let checked = check_qed_mark(&g, &edges, &claim)?;
/// assert_eq!(checked.canon().evidence().checked_against(), Some(Subject::QedMarked(&g, &edges)));
/// claim.multiplicity = 1;
/// assert!(check_qed_mark(&g, &edges, &claim).is_err());
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn check_qed_mark<'a>(
    input: &'a Graph,
    edges: &'a [Edge],
    claim: &'a QedMarkClaim,
) -> Result<QedMarked<'a>, QedMarkCheckError> {
    use QedMarkCheckError as Error;

    let c = &claim.canonical;
    let answer = check_qed(input, c).map_err(Error::Graph)?;
    if claim.coefficient != Sign::Positive {
        return Err(Error::Coefficient);
    }
    let available: BTreeSet<_> = input.edges().collect();
    let mut original = BTreeSet::new();
    for &edge in edges {
        if !available.contains(&edge) {
            return Err(Error::Mark(QedMarkError::NotInternal(edge)));
        }
        if !original.insert(edge) {
            return Err(Error::Mark(QedMarkError::Duplicate));
        }
    }

    let mut kept = Vec::new();
    let mut attained = false;
    for (i, s) in answer.group.elements().enumerate() {
        let moved: BTreeSet<_> = edges.iter().map(|&edge| push(edge, &s)).collect();
        if moved == original {
            kept.push(i);
        }
        // s followed by the unmarked transport ranges over all graph
        // transports in the verified root order. Check the bound and first hit.
        let image: BTreeSet<_> = moved.iter().map(|&edge| push(edge, &c.image)).collect();
        match image.iter().cmp(&claim.edges) {
            Ordering::Less => return Err(Error::Representative),
            Ordering::Equal if !attained => {
                if !s
                    .iter()
                    .map(|&v| c.image[v])
                    .eq(claim.image.iter().copied())
                {
                    return Err(Error::Transport);
                }
                attained = true;
            }
            _ => {}
        }
    }
    if !attained {
        return Err(Error::Representative);
    }
    if !kept
        .iter()
        .map(|&i| c.orbit[i])
        .eq(claim.roots.iter().copied())
    {
        return Err(Error::Roots);
    }
    if claim.multiplicity.checked_mul(kept.len()) != Some(c.order) {
        return Err(Error::Multiplicity);
    }
    Ok(QedMarked {
        representative: QedMarkedGraph {
            graph: &c.graph,
            edges: claim.edges.clone(),
        },
        transporter: Cow::Borrowed(&claim.image),
        group: QedGroup {
            input,
            certificate: Cow::Borrowed(c),
            members: (kept.len() != c.order).then_some(kept),
        },
        evidence: Evidence {
            origin: Support::Claimed,
            replay: Replay::Complete(Subject::QedMarked(input, edges)),
        },
    })
}
