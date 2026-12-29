//! Generate typed contractions by gluing smaller catalogues.
//!
//! The input is a product of factors and a requested number of remaining
//! legs. All pairings compatible with duality are allowed, including loops
//! and disconnected diagrams. The output retains the effect of symmetries
//! on any free legs, their kernel and all inequivalent ways to cut a diagram
//! at the chosen split. Occurrences with the same name can be distinguished
//! or exchangeable, and both slots and exchanges can carry signs.
//!
//! [`assemble`] builds a balanced tree of products and shares repeated
//! subproducts. The class list at the root forgets the split. Every class
//! has an exact labelled count and, if it was glued, an independent count
//! by summing the contributions of its cuts. Zero terms remain in the
//! catalogue so that its coverage can be checked even for odd symmetries.
//!
//! ```
//! use canonicalisation::wick::assemble;
//! use canonicalisation::network::{Exchange, SlotGenerator};
//! use canonicalisation::network::open::{OpenKind, PortType};
//!
//! // Two identical symmetric matrices. Contracting all four slots gives
//! // tr(A)^2 and tr(A^2). The latter has two labelled pairings.
//! let kind = OpenKind {
//!     name: "A".into(),
//!     slots: vec![PortType::self_dual("V"); 2],
//!     slot_generators: vec![SlotGenerator { pushforward: vec![1, 0], negative: false }],
//!     exchange: Exchange::Exchangeable { negative: false },
//! };
//! let atlas = assemble(&[kind], &["A", "A"], 0, 1000)?;
//! assert_eq!(atlas.root().classes().len(), 2);
//! assert_eq!(atlas.root().labelled().to_u128(), Some(3));
//! assert_eq!(atlas.root().placements().to_u128(), Some(2));
//! assert_eq!(atlas.stages().len(), 2); // one leaf shared by the two copies
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use crate::network::{
    Exchange, Move, NetworkError, Port, Wire,
    boundary::BoundarySign,
    glue::{Legs, classify_gluings},
    open::{Boundary, OpenAnalysis, OpenError, OpenKind, OpenNetwork, Piece},
};
use crate::order::Order;
use std::collections::{BTreeMap, BTreeSet};

/// A split distinguishes a left and a right set of occurrences.
/// The indices refer to earlier stages of the same assembly.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Split {
    /// Index of the left catalogue.
    pub left: usize,
    /// Index of the right catalogue. This can equal `left`.
    pub right: usize,
}

/// One orbit of markings of an output class. The pair list uses the
/// canonical legs of the two indicated input classes.
#[derive(Clone, Debug)]
pub struct Cut {
    /// Diagram index within the left catalogue.
    pub left: usize,
    /// Diagram index within the right catalogue.
    pub right: usize,
    /// Matched legs in left-to-right order.
    pub pairs: Vec<(usize, usize)>,
    /// From the glued piece to the canonical unmarked output.
    pub transport: Move,
    /// Number of matchings of the two representatives in this orbit.
    pub matchings: Order,
    /// Order of the symmetry group preserving both sides.
    pub stabiliser: Order,
    /// Number of markings in this orbit of a fixed output diagram.
    pub placements: Order,
    /// Number of concrete pairings for this orbit with the input split fixed.
    pub labelled: Order,
}

/// A single unmarked diagram and its assembly history.
#[derive(Clone, Debug)]
pub struct Diagram {
    piece: Piece,
    labelled: Order,
    cuts: Vec<Cut>,
}

impl Diagram {
    /// The canonical wiring, full group, boundary image and kernel.
    pub fn piece(&self) -> &Piece {
        &self.piece
    }

    /// The number of pairings of the specified slots in the orbit. Free
    /// slots have no names. Labelling equal-type legs would multiply this
    /// count by a factorial for each type.
    pub fn labelled(&self) -> &Order {
        &self.labelled
    }

    /// The marking orbits at this stage. Leaves have no cuts.
    pub fn cuts(&self) -> &[Cut] {
        &self.cuts
    }

    /// An odd symmetry fixing all legs forces zero over the rationals.
    /// An alternating boundary action alone leaves this false.
    pub fn vanishes(&self) -> bool {
        matches!(self.piece.symmetry().sign(), BoundarySign::Vanishing(_))
    }

    fn from_analysis(analysis: &OpenAnalysis) -> Result<Self, OpenError> {
        let mut labelled = analysis.orbit_len();
        let types = analysis.network().leg_types();
        // Leg names for a given type are consecutive at every construction.
        debug_assert!(types.is_sorted());
        for block in types.chunk_by(|x, y| x == y) {
            for j in 2..=block.len() {
                labelled.div_exact_assign(j);
            }
        }
        Ok(Self {
            piece: analysis.canonical_piece()?,
            labelled,
            cuts: vec![],
        })
    }

    fn check(&self, placements: &Order) {
        let mut labels = Order::zero();
        let mut marks = Order::zero();
        for cut in &self.cuts {
            assert_eq!(&self.labelled * &cut.placements, &cut.labelled * placements);
            labels += &cut.labelled;
            marks += &cut.placements;
        }
        assert_eq!(labels, self.labelled);
        assert_eq!(&marks, placements);
    }
}

/// One product. Internal stages keep every possible number of open legs.
#[derive(Clone, Debug)]
pub struct Stage {
    split: Option<Split>,
    factors: Vec<String>,
    placements: Order,
    classes: Vec<Diagram>,
}

impl Stage {
    /// The two inputs. Leaves and impossible arities have no inputs.
    pub fn split(&self) -> Option<Split> {
        self.split
    }

    /// Factor kinds in input order.
    pub fn factors(&self) -> &[String] {
        &self.factors
    }

    /// Ways to choose the left occurrences with the prescribed multiplicities.
    /// Distinct occurrences on either side cannot move across the cut.
    pub fn placements(&self) -> &Order {
        &self.placements
    }

    /// All classes, in increasing order of the canonical mate word.
    pub fn classes(&self) -> &[Diagram] {
        &self.classes
    }

    /// Total number of pairings of the named slots, including vanishing terms.
    pub fn labelled(&self) -> Order {
        let mut total = Order::zero();
        for class in &self.classes {
            total += class.labelled();
        }
        total
    }
}

/// A directed acyclic graph of stages, in dependency order.
#[derive(Clone, Debug)]
pub struct Contractions {
    stages: Vec<Stage>,
}

impl Contractions {
    /// The requested product and boundary.
    pub fn root(&self) -> &Stage {
        &self.stages[self.stages.len() - 1]
    }

    /// Every stage, including the root.
    pub fn stages(&self) -> &[Stage] {
        &self.stages
    }
}

type Classes = BTreeMap<Vec<usize>, Diagram>;

/// Enumerate all contractions of `factors` with exactly `legs` unpaired slots.
///
/// Pairings have no orientation. Each wire joins dual types. Equal-type legs
/// are interchangeable. The order of the factor list chooses the cuts, while
/// each unmarked result allows every declared exchange. If no such contraction
/// exists, the root class list is empty. The empty product has one scalar.
///
/// `node_budget` bounds each call to the coset search separately. The number
/// of distinct classes, including partially contracted subproducts, can be
/// exponential. Use [the quartic atlas](crate::quartic) for large homogeneous
/// scalar diagrams.
///
/// # Errors
/// Returns the validation errors of [`OpenNetwork::new`] or a failed group
/// operation or search. No partial catalogue is returned on budget exhaustion.
///
/// # Panics
/// An internal inconsistency in the three exact orbit counts would trigger an
/// assertion. The checks run in release builds too.
pub fn assemble(
    kinds: &[OpenKind],
    factors: &[&str],
    legs: usize,
    node_budget: usize,
) -> Result<Contractions, OpenError> {
    // Check the whole vocabulary, including malformed unused declarations.
    OpenNetwork::new(kinds.to_vec(), &[], 0, &[])?;
    let names = kinds
        .iter()
        .map(|k| (k.name.as_str(), k))
        .collect::<BTreeMap<_, _>>();
    let mut ports = 0usize;
    for (factor, &name) in factors.iter().enumerate() {
        let kind = names.get(name).ok_or_else(|| NetworkError::UnknownKind {
            factor,
            name: name.into(),
        })?;
        ports = ports
            .checked_add(kind.slots.len())
            .ok_or(NetworkError::LabelCountOverflow)?;
    }
    let mut builder = Builder {
        kinds: names,
        stages: vec![],
        cache: BTreeMap::new(),
        budget: node_budget,
    };
    if legs > ports || (ports - legs) % 2 != 0 {
        // Do not build an entire product just to detect a parity mismatch.
        builder.stages.push(Stage {
            split: None,
            factors: factors.iter().map(|&s| s.to_owned()).collect(),
            classes: vec![],
            placements: Order::one(),
        });
    } else {
        builder.stage(factors, Some(legs))?;
    }
    Ok(Contractions {
        stages: builder.stages,
    })
}

struct Builder<'a> {
    kinds: BTreeMap<&'a str, &'a OpenKind>,
    stages: Vec<Stage>,
    cache: BTreeMap<Vec<&'a str>, usize>,
    budget: usize,
}

impl<'a> Builder<'a> {
    fn stage(&mut self, names: &[&'a str], target: Option<usize>) -> Result<usize, OpenError> {
        if let Some(&known) = self.cache.get(names) {
            return Ok(known);
        }
        let (split, placements, classes) = match names {
            [] => {
                let unit = OpenNetwork::new(vec![], &[], 0, &[])?;
                let a = unit.analyse(Boundary::Free, self.budget)?;
                (None, Order::one(), vec![Diagram::from_analysis(&a)?])
            }
            [name] => (
                None,
                Order::one(),
                atoms(self.kinds[name], target, self.budget)?,
            ),
            _ => {
                let (l, r) = names.split_at(names.len() / 2);
                let split = Split {
                    left: self.stage(l, None)?,
                    right: self.stage(r, None)?,
                };
                let placements = self.placements(l, r);
                let mut all = Classes::new();
                for (i, left) in self.stages[split.left].classes.iter().enumerate() {
                    for (j, right) in self.stages[split.right].classes.iter().enumerate() {
                        join(&mut all, (i, left), (j, right), target, self.budget)?;
                    }
                }
                for class in all.values() {
                    class.check(&placements);
                }
                (Some(split), placements, all.into_values().collect())
            }
        };
        let index = self.stages.len();
        self.stages.push(Stage {
            factors: names.iter().map(|&s| s.to_owned()).collect(),
            split,
            placements,
            classes,
        });
        self.cache.insert(names.to_vec(), index);
        Ok(index)
    }

    fn placements(&self, left: &[&str], right: &[&str]) -> Order {
        let mut total = Order::one();
        for kind in self.kinds.values() {
            if kind.exchange == Exchange::Distinct {
                continue;
            }
            let count = |side: &[&str]| side.iter().filter(|&&s| s == kind.name).count();
            let (l, r) = (count(left), count(right));
            // C(m+i, i) = C(m+i-1, i-1) (m+i) / i.
            for i in 1..=l.min(r) {
                total *= l.max(r) + i;
                total.div_exact_assign(i);
            }
        }
        total
    }
}

fn intern<'a>(all: &'a mut Classes, analysis: &OpenAnalysis) -> Result<&'a mut Diagram, OpenError> {
    let key = analysis.canonical().word().to_vec();
    Ok(match all.entry(key) {
        std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
        std::collections::btree_map::Entry::Vacant(e) => {
            e.insert(Diagram::from_analysis(analysis)?)
        }
    })
}

fn join(
    all: &mut Classes,
    (i, left): (usize, &Diagram),
    (j, right): (usize, &Diagram),
    target: Option<usize>,
    budget: usize,
) -> Result<(), OpenError> {
    let l = left.piece.network().shape().legs;
    let r = right.piece.network().shape().legs;
    let sizes = match target {
        Some(legs) if legs > l + r || legs < l.abs_diff(r) || (l + r - legs) % 2 != 0 => {
            return Ok(());
        }
        Some(legs) => {
            let size = (l + r - legs) / 2;
            size..=size
        }
        None => 0..=l.min(r),
    };
    for size in sizes {
        let classes = match classify_gluings(&left.piece, &right.piece, Legs::Exactly(size), budget)
        {
            Ok(classes) => classes,
            Err(OpenError::NoGluing) => continue,
            Err(err) => return Err(err),
        };
        for marked in classes.classes() {
            let whole = marked.piece().forget_cut(budget)?;
            let entry = intern(all, &whole)?;
            let mut placements = whole.symmetry().order();
            for &factor in marked.piece().symmetry().order_factors() {
                placements.div_exact_assign(factor);
            }
            entry.cuts.push(Cut {
                left: i,
                right: j,
                pairs: marked.pairs().to_vec(),
                transport: whole.transport().clone(),
                matchings: marked.orbit_len().clone(),
                stabiliser: marked.piece().symmetry().order(),
                placements,
                labelled: &(&left.labelled * &right.labelled) * marked.orbit_len(),
            });
        }
    }
    Ok(())
}

// Start with an uncontracted occurrence. At each depth close one compatible
// pair of legs, up to the *actual* boundary group. Recanonicalise before the
// next step because forgetting the last chosen pair can enlarge the group.
fn atoms(kind: &OpenKind, target: Option<usize>, budget: usize) -> Result<Vec<Diagram>, OpenError> {
    let n = kind.slots.len();
    let mut level = Classes::new();
    atom(kind, &vec![n; n], budget, &mut level)?;
    let mut result = Classes::new();
    while !level.is_empty() {
        let mut next = Classes::new();
        for (key, entry) in level {
            let count = entry.piece.network().shape().legs;
            if count >= 2 && target.is_none_or(|want| want < count) {
                let mut slots = vec![0; count];
                for (i, &mate) in key.iter().enumerate() {
                    if mate >= n {
                        slots[mate - n] = i;
                    }
                }
                for (a, b) in pairs(&entry.piece) {
                    let mut mates = key.clone();
                    mates[slots[a]] = slots[b];
                    mates[slots[b]] = slots[a];
                    atom(kind, &mates, budget, &mut next)?;
                }
            }
            if target.is_none_or(|want| want == count) {
                result.insert(key, entry);
            }
        }
        level = next;
    }
    Ok(result.into_values().collect())
}

fn atom(
    kind: &OpenKind,
    mates: &[usize],
    budget: usize,
    level: &mut Classes,
) -> Result<(), OpenError> {
    let mut legs = vec![];
    let mut wires = vec![];
    for (i, &mate) in mates.iter().enumerate() {
        if mate >= mates.len() {
            legs.push((&kind.slots[i], i));
        } else if i < mate {
            wires.push(Wire::Internal(Port::new(0, i), Port::new(0, mate)));
        }
    }
    legs.sort_unstable();
    for (label, &(_, i)) in legs.iter().enumerate() {
        wires.push(Wire::External {
            port: Port::new(0, i),
            label,
        });
    }
    let network = OpenNetwork::new(vec![kind.clone()], &[&kind.name], legs.len(), &wires)?;
    intern(level, &network.analyse(Boundary::Free, budget)?)?;
    Ok(())
}

fn pairs(piece: &Piece) -> Vec<(usize, usize)> {
    let types = piece.network().leg_types();
    let lifts = piece.symmetry().image_lifts().collect::<Vec<_>>();
    let mut seen = BTreeSet::new();
    let mut choices = Vec::new();
    for (i, ty) in types.iter().enumerate() {
        let dual = ty.dual();
        for (j, other) in types.iter().enumerate().skip(i + 1) {
            if *other != dual || !seen.insert((i, j)) {
                continue;
            }
            choices.push((i, j));
            let mut work = vec![(i, j)];
            while let Some((a, b)) = work.pop() {
                for g in &lifts {
                    let p = g.legs().images();
                    let image = (p[a].min(p[b]), p[a].max(p[b]));
                    if seen.insert(image) {
                        work.push(image);
                    }
                }
            }
        }
    }
    choices
}
