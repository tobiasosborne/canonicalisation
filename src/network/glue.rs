//! Gluing two pieces along legs of dual types.
//!
//! A gluing is a partial matching `f` from left legs to right legs. If `A` and
//! `B` are the groups induced on the two boundaries, equivalent gluings are
//! `a⁻¹ f b`. For complete gluings the classes are double cosets.
//!
//! The search uses only the actions on the legs. Its result is lifted back to
//! the pieces and extended by both kernels, so its cost does not depend on the
//! number of internal ports. The resulting group preserves the cut and its two
//! sides. It is a subgroup of the symmetries of the glued network.

mod count;
pub mod replay;

pub use count::{count_gluings, counts_by_size};

use std::collections::{BTreeMap, BTreeSet};

use super::boundary::{BoundaryGroup, BoundarySign};
use super::moves::{Move, Shape, is_identity};
use super::open::{OpenAnalysis, OpenError, OpenKind, OpenNetwork, Piece, PortType, Side};
use super::{CompiledNetwork, Port, Wire};
use crate::Generator;
use crate::coset;
use crate::group::Permutation;
use crate::order::Order;

/// How many legs an enumeration joins.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Legs {
    /// Join every leg on both sides.
    All,
    /// Join this number of pairs and leave the other legs open.
    Exactly(usize),
}

/// One gluing of two distinguished pieces, with its class and symmetries.
#[derive(Clone, Debug)]
pub struct MarkedGluing {
    pairs: Vec<(usize, usize)>,
    canonical_pairs: Vec<(usize, usize)>,
    left_transport: Move,
    right_transport: Move,
    piece: Piece,
    open_legs: Vec<(Side, usize)>,
    orbit_len: Order,
}

impl MarkedGluing {
    /// Returns the glued pairs, ordered by left leg.
    pub fn pairs(&self) -> &[(usize, usize)] {
        &self.pairs
    }

    /// Returns the canonical pairs of the class. Two gluings of the same two
    /// pieces are equivalent exactly when these agree.
    pub fn canonical_pairs(&self) -> &[(usize, usize)] {
        &self.canonical_pairs
    }

    /// Returns symmetries of the left and the right piece that together take
    /// the input pairs to the canonical pairs.
    pub fn transport(&self) -> (&Move, &Move) {
        (&self.left_transport, &self.right_transport)
    }

    /// Returns the glued network with the symmetries that preserve the cut
    /// and its sides. The factors of the left piece come first. The remaining
    /// legs are ordered by type, then side, then their number on that side.
    pub fn piece(&self) -> &Piece {
        &self.piece
    }

    /// Returns the side and original number of each leg of the glued network.
    pub fn open_legs(&self) -> &[(Side, usize)] {
        &self.open_legs
    }

    /// Returns the number of gluings in the class.
    pub fn orbit_len(&self) -> &Order {
        &self.orbit_len
    }
}

/// Glues two pieces along the given pairs of a left and a right leg.
///
/// `node_budget` bounds the canonical search over matchings.
///
/// # Errors
/// Rejects invalid or repeated legs, types that are not dual, conflicting kind
/// declarations and an exhausted budget.
pub fn glue(
    left: &Piece,
    right: &Piece,
    pairs: &[(usize, usize)],
    node_budget: usize,
) -> Result<MarkedGluing, OpenError> {
    let interface = Interface::new(left, right)?;
    let word = interface.word(pairs)?;
    let matching = interface.canonicalise(&word, node_budget)?;
    interface.finish(&word, &matching)
}

/// Returns a word action whose stabiliser is the marked symmetry group.
///
/// The word lists the partner of each leg, alternating between the two sides.
/// Labels are the legs, one label for an open leg, then the occurrences and
/// ports of the left piece and those of the right piece. The word contains
/// none of the last four blocks. They keep both kernels in the group, so an
/// exact solver recovers the group returned by [`MarkedGluing::piece`] without
/// the lifting used by [`glue`]. Generators of the left piece come first.
///
/// # Errors
/// Returns the errors of [`glue`], apart from a failed search.
pub fn compile_gluing(
    left: &Piece,
    right: &Piece,
    pairs: &[(usize, usize)],
) -> Result<CompiledNetwork, OpenError> {
    let interface = Interface::new(left, right)?;
    let word = interface.mates(&interface.word(pairs)?);
    let hidden = [left, right].map(|piece| {
        let shape = piece.network.shape();
        shape.occurrences + shape.ports
    });
    let label_count = word.len() + 1 + hidden[0] + hidden[1];
    let mut generators = Vec::new();
    let mut offset = word.len() + 1;
    for ((piece, points), size) in [left, right].into_iter().zip(&interface.points).zip(hidden) {
        for symmetry in piece.symmetry.generators() {
            let mut generator = leg_generator(&symmetry, points, word.len(), label_count);
            let occurrences = symmetry.occurrences.images();
            for (index, &image) in occurrences.iter().enumerate() {
                generator.labels[offset + index] = offset + image;
            }
            let ports = offset + occurrences.len();
            for (index, &image) in symmetry.ports.images().iter().enumerate() {
                generator.labels[ports + index] = ports + image;
            }
            generator.negative = symmetry.negative;
            generators.push(generator);
        }
        offset += size;
    }
    Ok(CompiledNetwork {
        word,
        label_count,
        generators,
    })
}

impl OpenAnalysis {
    /// Glues two canonical representatives along a matching of the input legs.
    ///
    /// The two canonical networks and [`MarkedGluing::canonical_pairs`] are a
    /// complete invariant of the glued network with its cut and sides. The
    /// move from the inputs is [`Self::transport`] on either side followed by
    /// [`MarkedGluing::transport`]. Both analyses need a free boundary, since
    /// their transports can permute the legs.
    ///
    /// # Errors
    /// Returns the errors of [`glue`].
    pub fn glue(
        &self,
        right: &Self,
        pairs: &[(usize, usize)],
        node_budget: usize,
    ) -> Result<MarkedGluing, OpenError> {
        let (left_piece, right_piece) = (self.canonical_piece()?, right.canonical_piece()?);
        // Validate the caller's leg numbers before transporting them.
        Interface::new(&left_piece, &right_piece)?;
        check_range(
            pairs,
            self.network().shape().legs,
            right.network().shape().legs,
        )?;
        let moved: Vec<_> = pairs
            .iter()
            .map(|&(a, b)| {
                (
                    self.transport().legs().images()[a],
                    right.transport().legs().images()[b],
                )
            })
            .collect();
        glue(&left_piece, &right_piece, &moved, node_budget)
    }
}

/// All classes of gluings between two pieces.
#[derive(Clone, Debug)]
pub struct GluingClasses {
    left_odd: bool,
    right_odd: bool,
    classes: Vec<MarkedGluing>,
    total: Order,
}

impl GluingClasses {
    /// Returns one gluing for each class, in order of canonical matching. The
    /// representatives are the canonical matchings themselves.
    pub fn classes(&self) -> &[MarkedGluing] {
        &self.classes
    }

    /// Returns the number of matchings of the requested size that respect the
    /// types. The class sizes add up to this number.
    pub fn total(&self) -> &Order {
        &self.total
    }

    /// Collects the classes whose glued networks agree once the cut is
    /// forgotten.
    ///
    /// # Errors
    /// Returns an error if a search fails or exceeds the budget.
    pub fn forget_cuts(&self, node_budget: usize) -> Result<Vec<UnmarkedClass>, OpenError> {
        let mut outputs: Vec<UnmarkedClass> = Vec::new();
        for (index, class) in self.classes.iter().enumerate() {
            let analysis = class.piece.forget_cut(node_budget)?;
            let mut cuts = analysis.symmetry().order();
            for &factor in class.piece.symmetry.order_factors() {
                cuts.div_exact_assign(factor);
            }
            let known = outputs
                .iter()
                .position(|output| output.analysis.transports_to(&analysis).is_some());
            let output = match known {
                Some(known) => &mut outputs[known],
                None => {
                    outputs.push(UnmarkedClass {
                        analysis: analysis.clone(),
                        members: Vec::new(),
                        cuts: Order::zero(),
                        labelled: Order::zero(),
                        sum: SignedCount::default(),
                    });
                    outputs.last_mut().expect("an output was just added")
                }
            };
            output.members.push(index);
            output.cuts += &cuts;
            output.labelled += &class.orbit_len;
            // An odd symmetry of either piece pairs off the gluings in every
            // class with opposite signs. An odd symmetry of the whole network
            // removes the output itself.
            let cancels = self.left_odd
                || self.right_odd
                || matches!(
                    output.analysis.symmetry().sign(),
                    BoundarySign::Vanishing(_)
                );
            if !cancels {
                if analysis.transport().negative() {
                    output.sum.negative += &class.orbit_len;
                } else {
                    output.sum.positive += &class.orbit_len;
                }
            }
        }
        Ok(outputs)
    }
}

/// A difference of two exact counts.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SignedCount {
    /// Number of terms with positive sign.
    pub positive: Order,
    /// Number of terms with negative sign.
    pub negative: Order,
}

/// A glued network without its cut, and the marked classes that produce it.
#[derive(Clone, Debug)]
pub struct UnmarkedClass {
    analysis: OpenAnalysis,
    members: Vec<usize>,
    cuts: Order,
    labelled: Order,
    sum: SignedCount,
}

impl UnmarkedClass {
    /// Returns the analysis of the glued network under all its moves.
    pub fn analysis(&self) -> &OpenAnalysis {
        &self.analysis
    }

    /// Returns indices into [`GluingClasses::classes`].
    pub fn members(&self) -> &[usize] {
        &self.members
    }

    /// Returns the number of ways to cut the glued network into the two given
    /// pieces, with the sides distinguished.
    ///
    /// Each marked class contributes the index of its symmetry group in the
    /// full symmetry group. The count assumes that both pieces were glued with
    /// their full symmetry groups.
    pub fn cuts(&self) -> &Order {
        &self.cuts
    }

    /// Returns the number of labelled gluings that produce this network.
    pub fn labelled(&self) -> &Order {
        &self.labelled
    }

    /// Adds the signs of the transports to the canonical network over all
    /// labelled gluings, with unit weight for each gluing.
    ///
    /// The result is defined only if no legs remain. Otherwise the terms are
    /// functions of the legs and need a choice of leg names.
    pub fn signed_sum(&self) -> Option<&SignedCount> {
        (self.analysis.network().shape().legs == 0).then_some(&self.sum)
    }
}

/// Finds one gluing for each class of the requested size.
///
/// The search joins one pair of legs at a time and keeps one representative
/// of each class of partial matchings. It keeps partial matchings that have an
/// odd symmetry, since a further pair can break it. Distinct canonical
/// matchings are inequivalent. The class sizes are added and compared with the
/// number of typed matchings, so an omission would be detected.
///
/// The number of intermediate classes can be exponential in the number of
/// legs. `node_budget` applies separately to each canonical search.
///
/// # Errors
/// Returns [`OpenError::NoGluing`] if the boundary types admit no gluing of
/// this size. Also returns the errors of [`glue`].
///
/// # Panics
/// Panics if the class sizes do not add up to the number of matchings. This
/// would mean that the search or the group computation is wrong.
pub fn classify_gluings(
    left: &Piece,
    right: &Piece,
    legs: Legs,
    node_budget: usize,
) -> Result<GluingClasses, OpenError> {
    let interface = Interface::new(left, right)?;
    let total = count_gluings(left.network.leg_types(), right.network.leg_types(), legs);
    if total.is_zero() {
        return Err(OpenError::NoGluing);
    }
    let size = match legs {
        Legs::All => interface.left_legs(),
        Legs::Exactly(size) => size,
    };
    let mut level = interface.initial(node_budget)?;
    for _ in 0..size {
        level = interface.advance(&level, Some(size), node_budget)?;
    }
    interface.classes(&level, total)
}

/// Wick assembly needs every matching size at internal nodes. Visit the
/// levels in increasing order and discard them as soon as possible.
pub(crate) fn each_size(
    left: &Piece,
    right: &Piece,
    node_budget: usize,
    mut visit: impl FnMut(GluingClasses) -> Result<(), OpenError>,
) -> Result<(), OpenError> {
    let interface = Interface::new(left, right)?;
    let totals = counts_by_size(left.network.leg_types(), right.network.leg_types());
    let mut level = interface.initial(node_budget)?;
    for (size, total) in totals.into_iter().enumerate() {
        if size != 0 {
            level = interface.advance(&level, None, node_budget)?;
        }
        visit(interface.classes(&level, total)?)?;
    }
    Ok(())
}

type Level = BTreeMap<Vec<usize>, Representative>;

impl Interface<'_> {
    fn initial(&self, budget: usize) -> Result<Level, OpenError> {
        let empty = vec![self.unmatched(); self.left_legs()];
        let root = self.canonicalise(&empty, budget)?.at_representative()?;
        Ok(BTreeMap::from([(root.0.word.clone(), root)]))
    }

    fn advance(
        &self,
        level: &Level,
        target: Option<usize>,
        budget: usize,
    ) -> Result<Level, OpenError> {
        let mut next = Level::new();
        for matching in level.values() {
            self.extensions(matching, target, |a, b| {
                let mut word = matching.0.word.clone();
                word[a] = b;
                let child = self.canonicalise(&word, budget)?;
                if let std::collections::btree_map::Entry::Vacant(slot) =
                    next.entry(child.word.clone())
                {
                    slot.insert(child.at_representative()?);
                }
                Ok(())
            })?;
        }
        Ok(next)
    }

    fn classes(&self, level: &Level, total: Order) -> Result<GluingClasses, OpenError> {
        let mut classes = Vec::with_capacity(level.len());
        let mut mass = Order::zero();
        for (word, Representative(matching)) in level {
            let class = self.finish(word, matching)?;
            mass += &class.orbit_len;
            classes.push(class);
        }
        assert_eq!(mass, total, "the class sizes must cover every matching");
        let odd = |piece: &Piece| piece.symmetry.sign() != BoundarySign::Trivial;
        Ok(GluingClasses {
            left_odd: odd(self.left),
            right_odd: odd(self.right),
            classes,
            total,
        })
    }
}

/// The least matching, a transport to it, and the *input* stabiliser on the legs.
struct Matching {
    word: Vec<usize>,
    transport: (Permutation, Permutation),
    stabiliser: Vec<(Permutation, Permutation)>,
    stabiliser_factors: Vec<usize>,
}

/// Extension is defined only for a stabiliser based at the stored word.
/// A search result for a different source cannot be passed to it directly.
struct Representative(Matching);

impl Matching {
    /// Change the source to the stored representative before extending or
    /// lifting it. If f^t = c, then t⁻¹ g t fixes c for each g fixing f.
    /// Retaining the source stabiliser here may merge unrelated extensions.
    fn at_representative(mut self) -> Result<Representative, OpenError> {
        let (l, r) = &self.transport;
        if !is_identity(l) || !is_identity(r) {
            let (il, ir) = (l.inverse(), r.inverse());
            for (a, b) in &mut self.stabiliser {
                *a = il.then(a)?.then(l)?;
                *b = ir.then(b)?.then(r)?;
            }
            self.transport = (
                Permutation::identity(l.degree()),
                Permutation::identity(r.degree()),
            );
        }
        debug_assert!(self.stabiliser.iter().all(|(a, b)| {
            self.word.iter().enumerate().all(|(i, &j)| {
                self.word[a.images()[i]] == b.images().get(j).copied().unwrap_or(b.degree())
            })
        }));
        Ok(Representative(self))
    }
}

/// Two pieces and the action of their boundary groups on matchings.
///
/// A matching is listed as the word of right partners in left leg order, with
/// one more label for an open leg. The search uses the equivalent mate word on
/// the legs of both sides. That word alternates between the sides, so fixing
/// a leg soon fixes its partner and the bounds become sharp early.
struct Interface<'a> {
    left: &'a Piece,
    right: &'a Piece,
    kinds: BTreeMap<String, OpenKind>,
    // Position of each left and right leg in the mate word.
    points: [Vec<usize>; 2],
    generators: Vec<Generator>,
}

fn leg_points(n: usize, m: usize) -> [Vec<usize>; 2] {
    [
        (0..n).map(|i| i + i.min(m)).collect(),
        (0..m).map(|j| j + (j + 1).min(n)).collect(),
    ]
}

impl<'a> Interface<'a> {
    fn new(left: &'a Piece, right: &'a Piece) -> Result<Self, OpenError> {
        let mut kinds = left.network.kinds.clone();
        for (name, kind) in &right.network.kinds {
            if kinds
                .insert(name.clone(), kind.clone())
                .is_some_and(|k| k != *kind)
            {
                return Err(OpenError::KindConflict { name: name.clone() });
            }
        }
        let (n, m) = (left.network.shape().legs, right.network.shape().legs);
        let points = leg_points(n, m);
        let mut generators = Vec::new();
        for (piece, points) in [left, right].into_iter().zip(&points) {
            for lift in piece.symmetry.image_lifts() {
                generators.push(leg_generator(&lift, points, n + m, n + m + 1));
            }
        }
        Ok(Self {
            left,
            right,
            kinds,
            points,
            generators,
        })
    }

    fn left_legs(&self) -> usize {
        self.left.network.shape().legs
    }

    fn unmatched(&self) -> usize {
        self.right.network.shape().legs
    }

    fn compatible(&self, a: usize, b: usize) -> bool {
        self.left.network.leg_types()[a].pairs_with(&self.right.network.leg_types()[b])
    }

    fn word(&self, pairs: &[(usize, usize)]) -> Result<Vec<usize>, OpenError> {
        check_range(pairs, self.left_legs(), self.unmatched())?;
        let mut word = vec![self.unmatched(); self.left_legs()];
        let mut used = BTreeSet::new();
        for &(a, b) in pairs {
            if word[a] != self.unmatched() {
                return Err(OpenError::ReusedLeg {
                    side: Side::Left,
                    leg: a,
                });
            }
            if !used.insert(b) {
                return Err(OpenError::ReusedLeg {
                    side: Side::Right,
                    leg: b,
                });
            }
            if !self.compatible(a, b) {
                return Err(OpenError::LegTypeMismatch { left: a, right: b });
            }
            word[a] = b;
        }
        Ok(word)
    }

    fn pairs(&self, word: &[usize]) -> Vec<(usize, usize)> {
        word.iter()
            .copied()
            .enumerate()
            .filter(|&(_, b)| b != self.unmatched())
            .collect()
    }

    /// The partner of every leg on both sides. An open leg has the last label.
    fn mates(&self, word: &[usize]) -> Vec<usize> {
        let [left, right] = &self.points;
        let open = left.len() + right.len();
        let mut mates = vec![open; open];
        for (a, b) in self.pairs(word) {
            mates[left[a]] = right[b];
            mates[right[b]] = left[a];
        }
        mates
    }

    /// The signs are left out here. If a kernel contains an odd element, the
    /// sign is not a function of the action on the legs.
    fn canonicalise(&self, word: &[usize], node_budget: usize) -> Result<Matching, OpenError> {
        let [left, right] = &self.points;
        let mates = self.mates(word);
        let open = mates.len();
        let result = coset::canonicalise(&mates, open + 1, &self.generators, node_budget)?;
        let mut leg_at = vec![self.unmatched(); open + 1];
        for points in &self.points {
            for (leg, &point) in points.iter().enumerate() {
                leg_at[point] = leg;
            }
        }
        let split = |g: &Generator| -> Result<_, OpenError> {
            let side = |points: &[usize]| {
                Permutation::new(
                    points
                        .iter()
                        .map(|&point| leg_at[g.labels[point]])
                        .collect(),
                )
            };
            Ok((side(left)?, side(right)?))
        };
        Ok(Matching {
            word: left
                .iter()
                .map(|&point| leg_at[result.word()[point]])
                .collect(),
            transport: split(result.transporter())?,
            stabiliser: result
                .stabiliser_generators()
                .iter()
                .map(split)
                .collect::<Result<_, _>>()?,
            stabiliser_factors: result.stabiliser_chain().order_factors().to_vec(),
        })
    }

    /// Lifts the stabiliser of `word` and adds both kernels.
    fn finish(&self, word: &[usize], matching: &Matching) -> Result<MarkedGluing, OpenError> {
        let glued = Glued::new(self, word)?;
        let lift = |(a, b): &(Permutation, Permutation)| {
            let left = self.left.symmetry.lift(a);
            let right = self.right.symmetry.lift(b);
            left.zip(right).expect("the search stays inside the images")
        };
        let left_one = Move::identity(self.left.network.shape());
        let right_one = Move::identity(self.right.network.shape());
        let mut generators = Vec::new();
        for element in &matching.stabiliser {
            let (a, b) = lift(element);
            generators.push(glued.join(&a, &b)?);
        }
        for k in self.left.symmetry.kernel_generators() {
            generators.push(glued.join(&k, &right_one)?);
        }
        for k in self.right.symmetry.kernel_generators() {
            generators.push(glued.join(&left_one, &k)?);
        }
        let mut orbit_len: Order = self
            .left
            .symmetry
            .image_order_factors()
            .iter()
            .chain(self.right.symmetry.image_order_factors())
            .copied()
            .product();
        for &factor in &matching.stabiliser_factors {
            orbit_len.div_exact_assign(factor);
        }
        let (left_transport, right_transport) = lift(&matching.transport);
        Ok(MarkedGluing {
            pairs: self.pairs(word),
            canonical_pairs: self.pairs(&matching.word),
            left_transport,
            right_transport,
            open_legs: glued.open_legs(),
            piece: Piece {
                symmetry: BoundaryGroup::generate(glued.network.shape(), &generators)?,
                network: glued.network,
            },
            orbit_len,
        })
    }

    /// Choose an anchor on one boundary, then a partner under a subgroup
    /// fixing it. The two projections need not act independently. We retain
    /// their pairing in each generator throughout. The orbit tables take
    /// linear space even when there are quadratically many candidate pairs.
    fn extensions(
        &self,
        Representative(matching): &Representative,
        target: Option<usize>,
        mut emit: impl FnMut(usize, usize) -> Result<(), OpenError>,
    ) -> Result<(), OpenError> {
        let (n, m) = (self.left_legs(), self.unmatched());
        let mut used = vec![false; m + 1];
        for &b in &matching.word {
            used[b] = true;
        }
        let left: Vec<_> = (0..n).filter(|&a| matching.word[a] == m).collect();
        let right: Vec<_> = (0..m).filter(|&b| !used[b]).collect();

        // Prefer a boundary which must be exhausted. Otherwise start
        // with the smaller one. All pair indices returned are left-first.
        let flip = target != Some(n) && (target == Some(m) || m < n);
        let (p, q, mut anchors, partners) = if flip {
            (m, n, right, left)
        } else {
            (n, m, left, right)
        };
        let generators: Vec<_> = matching
            .stabiliser
            .iter()
            .map(|(a, b)| {
                if flip {
                    (b.images(), a.images())
                } else {
                    (a.images(), b.images())
                }
            })
            .collect();

        let mut side = Orbits::new(p);
        for &(g, _) in &generators {
            side.join_all(g);
        }
        if target == Some(p) {
            // Every completion covers this particular leg.
            anchors = vec![side.smallest(anchors.into_iter())];
        } else {
            anchors.retain(|&i| side.root(i) == i);
        }

        for i in anchors {
            let mut other = Orbits::new(q);
            // These generators may give a proper subgroup of the point
            // stabiliser. Canonicalising each child removes any duplicates.
            for &(g, h) in &generators {
                if g[i] == i {
                    other.join_all(h);
                }
            }
            for &j in &partners {
                if other.root(j) == j {
                    let (a, b) = if flip { (j, i) } else { (i, j) };
                    if self.compatible(a, b) {
                        emit(a, b)?;
                    }
                }
            }
        }
        Ok(())
    }
}

/// The positive action of a symmetry on the mate word of the legs.
fn leg_generator(
    symmetry: &Move,
    points: &[usize],
    leg_count: usize,
    label_count: usize,
) -> Generator {
    let mut positions: Vec<_> = (0..leg_count).collect();
    let mut labels: Vec<_> = (0..label_count).collect();
    for (leg, &image) in symmetry.legs.images().iter().enumerate() {
        labels[points[leg]] = points[image];
        positions[points[image]] = points[leg];
    }
    Generator {
        negative: false,
        positions,
        labels,
    }
}

fn check_range(pairs: &[(usize, usize)], left: usize, right: usize) -> Result<(), OpenError> {
    for &(a, b) in pairs {
        for (side, leg, leg_count) in [(Side::Left, a, left), (Side::Right, b, right)] {
            if leg >= leg_count {
                return Err(OpenError::InvalidLeg {
                    side,
                    leg,
                    leg_count,
                });
            }
        }
    }
    Ok(())
}

/// The glued network and the positions of both pieces inside it.
struct Glued {
    network: OpenNetwork,
    occurrences: [Vec<usize>; 2],
    ports: [Vec<usize>; 2],
    // Position of each remaining leg. A glued leg has no entry.
    legs: [Vec<Option<usize>>; 2],
}

impl Glued {
    fn new(interface: &Interface<'_>, word: &[usize]) -> Result<Self, OpenError> {
        let sides = [&interface.left.network, &interface.right.network];
        let shapes = sides.map(OpenNetwork::shape);
        let shift = [0, shapes[0].occurrences];
        let port = |side: usize, index: usize| {
            let Port { factor, slot } = sides[side]
                .network()
                .port_at(index)
                .expect("indices come from the compiled piece");
            Port::new(shift[side] + factor, slot)
        };

        let mut names = Vec::with_capacity(shapes[0].occurrences + shapes[1].occurrences);
        for open in sides {
            let layout = &open.network.layout;
            names.extend(
                layout
                    .by_input
                    .iter()
                    .map(|&index| layout.kinds[layout.factors[index].kind].name.as_str()),
            );
        }

        let unmatched = interface.unmatched();
        let used: BTreeSet<_> = word.iter().copied().collect();
        let mut remaining = Vec::new();
        for (side, open) in sides.iter().enumerate() {
            for (leg, leg_type) in open.leg_types().iter().enumerate() {
                let glued = match side {
                    0 => word[leg] != unmatched,
                    _ => used.contains(&leg),
                };
                if !glued {
                    remaining.push((leg_type, side, leg));
                }
            }
        }
        remaining.sort_unstable();

        let mut wires = Vec::new();
        for (side, open) in sides.iter().enumerate() {
            for (index, &mate) in open.word().iter().enumerate() {
                if index < mate && mate < shapes[side].ports {
                    wires.push(Wire::Internal(port(side, index), port(side, mate)));
                }
            }
        }
        for (a, b) in interface.pairs(word) {
            wires.push(Wire::Internal(
                port(0, sides[0].leg_ports[a]),
                port(1, sides[1].leg_ports[b]),
            ));
        }
        let mut legs = shapes.map(|shape| vec![None; shape.legs]);
        for (label, &(_, side, leg)) in remaining.iter().enumerate() {
            legs[side][leg] = Some(label);
            wires.push(Wire::External {
                port: port(side, sides[side].leg_ports[leg]),
                label,
            });
        }

        let kinds = interface.kinds.values().cloned().collect();
        let network = OpenNetwork::new(kinds, &names, remaining.len(), &wires)?;
        let ports = [0, 1].map(|side| {
            (0..shapes[side].ports)
                .map(|index| {
                    network
                        .network()
                        .port_index(port(side, index))
                        .expect("every port is kept")
                })
                .collect()
        });
        let occurrences = [0, 1].map(|side: usize| {
            (0..shapes[side].occurrences)
                .map(|index| {
                    let factor = sides[side]
                        .network()
                        .factor_at(index)
                        .expect("indices come from the compiled piece");
                    network
                        .network()
                        .occurrence_index(shift[side] + factor)
                        .expect("every factor is kept")
                })
                .collect()
        });
        Ok(Self {
            network,
            occurrences,
            ports,
            legs,
        })
    }

    fn open_legs(&self) -> Vec<(Side, usize)> {
        let mut result = vec![(Side::Left, 0); self.network.shape().legs];
        for (side, map) in [Side::Left, Side::Right].into_iter().zip(&self.legs) {
            for (leg, label) in map.iter().enumerate() {
                if let &Some(label) = label {
                    result[label] = (side, leg);
                }
            }
        }
        result
    }

    /// Combines symmetries of the two pieces that agree along the cut.
    fn join(&self, left: &Move, right: &Move) -> Result<Move, OpenError> {
        let Shape {
            occurrences,
            ports,
            legs,
        } = self.network.shape();
        let mut occurrence_images = vec![0; occurrences];
        let mut port_images = vec![0; ports];
        let mut leg_images = vec![0; legs];
        for (side, element) in [left, right].into_iter().enumerate() {
            let map = &self.occurrences[side];
            for (index, &image) in element.occurrences.images().iter().enumerate() {
                occurrence_images[map[index]] = map[image];
            }
            let map = &self.ports[side];
            for (index, &image) in element.ports.images().iter().enumerate() {
                port_images[map[index]] = map[image];
            }
            let map = &self.legs[side];
            for (index, &image) in element.legs.images().iter().enumerate() {
                if let (Some(from), Some(to)) = (map[index], map[image]) {
                    leg_images[from] = to;
                }
            }
        }
        Ok(Move {
            occurrences: Permutation::new(occurrence_images)?,
            ports: Permutation::new(port_images)?,
            legs: Permutation::new(leg_images)?,
            negative: left.negative ^ right.negative,
        })
    }
}

/// Orbits of points under permutations given by their images.
struct Orbits {
    parents: Vec<usize>,
}

impl Orbits {
    fn new(len: usize) -> Self {
        Self {
            parents: (0..len).collect(),
        }
    }

    fn join_all(&mut self, images: &[usize]) {
        for (point, &image) in images.iter().enumerate() {
            self.join(point, image);
        }
    }

    fn join(&mut self, point: usize, image: usize) {
        let (a, b) = (self.root(point), self.root(image));
        self.parents[a.max(b)] = a.min(b);
    }

    fn root(&mut self, mut point: usize) -> usize {
        while self.parents[point] != point {
            self.parents[point] = self.parents[self.parents[point]];
            point = self.parents[point];
        }
        point
    }

    fn smallest(&mut self, points: impl Iterator<Item = usize>) -> usize {
        let mut sizes = vec![0; self.parents.len()];
        for other in 0..self.parents.len() {
            sizes[self.root(other)] += 1;
        }
        points
            .min_by_key(|&a| sizes[self.root(a)])
            .expect("a leg is still available")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn move_the_stabiliser_before_extending_a_partial_matching() {
        // Input (0,2,1,_,_). Swapping 0 and 1 on the left and 0 and 2
        // on the right fixes it. Swap 1 with 2 on the right to normalise.
        let swap = |a, b| {
            let mut p: Vec<_> = (0..5).collect();
            p.swap(a, b);
            Permutation::new(p).unwrap()
        };
        let matching = Matching {
            word: vec![0, 1, 2, 5, 5],
            transport: (Permutation::identity(5), swap(1, 2)),
            stabiliser: vec![(swap(0, 1), swap(0, 2))],
            stabiliser_factors: vec![2],
        };
        let Representative(normal) = matching.at_representative().unwrap();
        assert_eq!(normal.stabiliser, vec![(swap(0, 1), swap(0, 1))]);
        assert!(is_identity(&normal.transport.0) && is_identity(&normal.transport.1));
        assert_eq!(normal.stabiliser_factors, [2]);
    }
}
