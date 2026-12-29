//! Networks built from analysed parts, without looking inside them again.
//!
//! A symmetry that preserves a cut acts on both sides. Whether two symmetries
//! of the sides fit together depends only on the legs that they move. A part
//! therefore keeps its group on the legs, with signs, and the order of the
//! subgroup that fixes them. Joining two parts is a search over their legs.
//!
//! Parts are numbered by equivalence and joins are remembered. A part that
//! occurs a thousand times is stored once, and after a change only the joins
//! above it are repeated.

use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use super::kinds::Kind;
use super::{Assembly, Catalogue, ComponentError, SymbolicOrder};
use crate::Generator;
use crate::coset;
use crate::group::Permutation;
use crate::network::boundary::{BoundaryGroup, BoundarySign};
use crate::network::moves::{Move, Shape};
use crate::network::open::{Boundary, OpenError, PortType, Side};

const NONE: u32 = u32::MAX;

/// How the sign of a symmetry of a [`Part`] depends on the legs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PartSign {
    /// Every symmetry is positive.
    Trivial,
    /// Some symmetries are odd, and all of them move a leg.
    Alternating,
    /// An odd symmetry fixes every leg. The network is zero.
    Vanishing,
}

/// A signed permutation of the legs of a [`Part`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LegSymmetry {
    /// Pairs of a moved leg and its image, by increasing leg.
    pub legs: Vec<(usize, usize)>,
    /// Whether the symmetry reverses the sign. This is always false for a
    /// vanishing part, where both signs occur.
    pub negative: bool,
}

/// An equivalence class of parts, in its own numbering of the legs.
#[derive(Debug)]
struct Node {
    source: Source,
    /// Number of the type of each leg.
    types: Box<[u32]>,
    /// Generators of the group on the legs. It never contains the negative
    /// identity: a vanishing node has positive generators only.
    generators: Vec<LegSymmetry>,
    image: SymbolicOrder,
    /// Symmetries that fix every leg, not counting the bare sign.
    kernel: SymbolicOrder,
    bare: bool,
    vanishing: bool,
    /// Total numbers of leaves, factors and ports.
    size: [u128; 3],
}

#[derive(Debug)]
enum Source {
    /// A network with the port of each leg, and whether it is minus the class.
    Leaf(Box<Assembly>, Box<[u32]>, bool),
    /// Two parts and the right partner of each left leg.
    Join(u32, u32, Box<[u32]>),
}

/// What identifies a class of leaves: the classes of components with their
/// names and multiplicities.
type LeafKey = Vec<(u32, Box<[u64]>, usize)>;
/// Two parts and the right partner of each left leg, or `NONE`.
type JoinKey = (u32, u32, Box<[u32]>);

/// A join in given numberings, and where it puts the open legs.
#[derive(Clone, Debug)]
struct Placement {
    node: u32,
    /// New number of each left leg, then of each right leg, or `NONE`.
    legs: Arc<[u32]>,
    negative: bool,
}

/// A network with marked cuts, known through its legs.
///
/// Legs are numbered from zero in the order chosen by the caller. The parts of
/// one [`Composer`] can be compared and joined with each other.
#[derive(Clone, Debug)]
pub struct Part {
    composer: u64,
    number: u32,
    node: Arc<Node>,
    /// Number of each leg in the node.
    legs: Arc<[u32]>,
    negative: bool,
}

impl Part {
    /// Returns the number of open legs.
    pub fn legs(&self) -> usize {
        self.legs.len()
    }

    /// Returns the numbers of leaves, factors and ports of the whole network.
    pub fn size(&self) -> [u128; 3] {
        self.node.size
    }

    /// Whether two parts are equivalent under moves that preserve all cuts and
    /// may permute the legs.
    ///
    /// Parts that were joined in a different order are not equivalent, because
    /// their cuts differ. They can still be equal as unmarked networks. Parts
    /// of different composers are never equivalent.
    pub fn is_equivalent(&self, other: &Self) -> bool {
        self.composer == other.composer && self.number == other.number
    }

    /// Returns a number that equivalent parts of one composer share.
    pub fn class(&self) -> u32 {
        self.number
    }

    /// Returns the position of a leg in the numbering of the class. Two
    /// equivalent parts correspond by legs with equal positions.
    pub fn class_leg(&self, leg: usize) -> Option<usize> {
        self.legs.get(leg).map(|&leg| leg as usize)
    }

    /// Whether the move to the numbering of the class reverses the sign. It has
    /// no meaning for a vanishing part.
    pub fn class_sign_is_negative(&self) -> bool {
        self.negative
    }

    /// Whether the negative move that fixes every point is permitted.
    pub fn has_bare_sign(&self) -> bool {
        self.node.bare
    }

    fn signs(&self) -> SymbolicOrder {
        [1 + usize::from(self.node.bare)].into_iter().collect()
    }

    /// Returns the number of symmetries that preserve all cuts.
    pub fn order(&self) -> SymbolicOrder {
        let mut order = self.kernel_order();
        order.multiply(&self.node.image, 1);
        order
    }

    /// Returns the number of these symmetries that fix every leg.
    pub fn kernel_order(&self) -> SymbolicOrder {
        let mut order = self.signs();
        order.multiply(&self.node.kernel, 1);
        order
    }

    /// Returns the order of the group induced on the legs.
    pub fn image_order(&self) -> SymbolicOrder {
        self.node.image.clone()
    }

    /// Describes the signs of the symmetries.
    pub fn sign(&self) -> PartSign {
        if self.node.vanishing {
            PartSign::Vanishing
        } else if self.node.generators.iter().any(|g| g.negative) {
            PartSign::Alternating
        } else {
            PartSign::Trivial
        }
    }

    /// Returns generators of the signed group induced on the legs.
    pub fn leg_symmetries(&self) -> impl Iterator<Item = LegSymmetry> + '_ {
        let mut names = vec![0; self.legs.len()];
        for (name, &leg) in self.legs.iter().enumerate() {
            names[leg as usize] = name;
        }
        self.node.generators.iter().map(move |generator| {
            let pairs = generator.legs.iter();
            let mut legs: Vec<_> = pairs.map(|&(a, b)| (names[a], names[b])).collect();
            legs.sort_unstable();
            LegSymmetry {
                legs,
                negative: generator.negative,
            }
        })
    }
}

/// Counts of the work done by a [`Composer`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ComposerStats {
    /// Joins whose numbering had been seen before.
    pub reused: usize,
    /// Joins that needed a search over the legs.
    pub searched: usize,
    /// Nodes visited in these searches.
    pub nodes: usize,
}

/// Analyses and joins parts, and remembers the results.
///
/// The answers never depend on what a composer has seen before, apart from the
/// numbers of the classes and the choice of generators.
#[derive(Debug, Default)]
pub struct Composer {
    catalogue: Catalogue,
    kinds: BTreeMap<String, Arc<Kind>>,
    types: Vec<PortType>,
    nodes: Vec<Arc<Node>>,
    leaves: HashMap<LeafKey, u32>,
    joins: HashMap<JoinKey, Placement>,
    /// Joins with the least partners in their class.
    canonical: HashMap<JoinKey, u32>,
    stats: ComposerStats,
}

/// Position of each left and right leg in the mate word. The sides alternate,
/// so the search soon meets the partner of a leg.
fn interleave(left: usize, right: usize) -> Vec<usize> {
    let left_points = (0..left).map(|leg| leg + leg.min(right));
    let right_points = (0..right).map(|leg| leg + (leg + 1).min(left));
    left_points.chain(right_points).collect()
}

impl Composer {
    /// Returns an empty composer.
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the catalogue of the components of all leaves.
    pub fn catalogue(&self) -> &Catalogue {
        &self.catalogue
    }

    /// Returns the counts of the joins.
    pub fn stats(&self) -> ComposerStats {
        self.stats
    }

    /// Returns the number of different classes of parts seen so far.
    pub fn class_count(&self) -> usize {
        self.nodes.len()
    }

    fn intern_type(&mut self, port_type: &PortType) -> u32 {
        let known = self.types.iter().position(|other| other == port_type);
        known.unwrap_or_else(|| {
            self.types.push(port_type.clone());
            self.types.len() - 1
        }) as u32
    }

    fn part(&self, number: u32, legs: Arc<[u32]>, negative: bool) -> Part {
        let node = Arc::clone(&self.nodes[number as usize]);
        Part {
            composer: self.catalogue.id,
            number,
            // Both signs reach the canonical numbering of a vanishing part.
            negative: negative && !node.vanishing,
            node,
            legs,
        }
    }

    /// Analyses a network and makes it a part. Its open legs are numbered by
    /// increasing name. Marks in the network are kept.
    ///
    /// The composer keeps one network for each class of leaves.
    ///
    /// # Errors
    /// Rejects networks with pinned legs, since the legs of a part move, and
    /// kinds that differ from earlier ones of the same name. Returns an error
    /// if a search exceeds the budget.
    pub fn leaf(&mut self, mut network: Assembly, budget: usize) -> Result<Part, ComponentError> {
        if network.boundary() == Boundary::Pinned {
            return Err(ComponentError::PinnedPart);
        }
        for entry in &network.kinds {
            let declaration = &entry.kind.declaration;
            let known = self.kinds.get(&declaration.name);
            if known.is_some_and(|known| known.declaration != *declaration) {
                let name = declaration.name.clone();
                return Err(OpenError::KindConflict { name }.into());
            }
        }
        for entry in &network.kinds {
            let name = &entry.kind.declaration.name;
            if !self.kinds.contains_key(name) {
                self.kinds.insert(name.clone(), Arc::clone(&entry.kind));
            }
        }
        let analysis = network.analyse(&mut self.catalogue, budget)?;
        let negative = analysis.transport().negative();
        let mut key = Vec::new();
        let mut ports = Vec::new();
        for class in analysis.classes() {
            key.push((class.number(), class.names().into(), class.copies()));
            for &component in class.members().iter().filter(|_| class.class().is_open()) {
                let points = analysis.ports(component).into_iter();
                ports.extend(points.filter(|&port| analysis.assembly().leg_at(port).is_some()));
            }
        }
        // The number in the class of each leg, by increasing name.
        let mut places: Vec<_> = ports.iter().zip(0u32..).collect();
        places.sort_unstable_by_key(|(port, _)| analysis.assembly().leg_at(**port));
        let legs: Arc<[u32]> = places.into_iter().map(|(_, place)| place).collect();

        let number = match self.leaves.get(&key) {
            Some(&known) => known,
            None => {
                let vanishing = matches!(analysis.sign(), super::ComponentSign::Vanishing(_));
                let names: HashMap<_, _> = ports
                    .iter()
                    .enumerate()
                    .map(|(place, &port)| (analysis.assembly().leg_at(port), place))
                    .collect();
                let mut generators = Vec::new();
                for element in analysis.generators().filter(|g| !g.fixes_boundary()) {
                    let pairs = element.legs().iter();
                    let mut legs: Vec<_> = pairs
                        .map(|&(leg, image)| (names[&Some(leg)], names[&Some(image)]))
                        .collect();
                    legs.sort_unstable();
                    generators.push(LegSymmetry {
                        legs,
                        negative: element.negative() && !vanishing,
                    });
                }
                let mut kernel = SymbolicOrder::one();
                for class in analysis.classes() {
                    kernel.multiply(&class.class().kernel_order(), class.copies() as u128);
                    if !class.class().is_open() {
                        kernel.multiply_factorial(class.copies(), 1);
                    }
                }
                let (image, bare) = (analysis.image_order(), analysis.has_bare_sign());
                let types = ports.iter().map(|&port| {
                    let port_type = &network.types[network.type_of(port) as usize];
                    self.intern_type(port_type)
                });
                let types = types.collect();
                let (factors, count) = (network.factor_count(), network.port_count());
                let number = self.add(Node {
                    source: Source::Leaf(Box::new(network), ports.into(), negative),
                    types,
                    generators,
                    image,
                    kernel,
                    bare,
                    vanishing,
                    size: [1, factors as u128, count as u128],
                })?;
                self.leaves.insert(key, number);
                number
            }
        };
        Ok(self.part(number, legs, negative))
    }

    fn add(&mut self, node: Node) -> Result<u32, ComponentError> {
        let number = u32::try_from(self.nodes.len()).map_err(|_| ComponentError::TooLarge)?;
        self.nodes.push(Arc::new(node));
        Ok(number)
    }

    /// Joins pairs of a left and a right leg. The wires form a marked cut.
    ///
    /// The remaining legs are numbered in their old order, with those of the
    /// left part first. The work depends on the legs of both parts and not on
    /// the size of the networks. `budget` bounds the nodes of the search.
    ///
    /// # Errors
    /// Rejects invalid or repeated legs, types that are not dual and parts of
    /// another composer. Returns an error if the search exceeds the budget.
    pub fn join(
        &mut self,
        left: &Part,
        right: &Part,
        pairs: &[(usize, usize)],
        budget: usize,
    ) -> Result<Part, ComponentError> {
        if [left, right]
            .iter()
            .any(|part| part.composer != self.catalogue.id)
        {
            return Err(ComponentError::ForeignPart);
        }
        let mut partners = vec![NONE; left.legs()];
        let mut used = vec![false; right.legs()];
        for &(a, b) in pairs {
            for (side, leg, leg_count) in
                [(Side::Left, a, left.legs()), (Side::Right, b, right.legs())]
            {
                if leg >= leg_count {
                    let error = OpenError::InvalidLeg {
                        side,
                        leg,
                        leg_count,
                    };
                    return Err(error.into());
                }
            }
            let (from, to) = (left.legs[a], right.legs[b]);
            if partners[from as usize] != NONE {
                return Err(OpenError::ReusedLeg {
                    side: Side::Left,
                    leg: a,
                }
                .into());
            }
            if std::mem::replace(&mut used[to as usize], true) {
                return Err(OpenError::ReusedLeg {
                    side: Side::Right,
                    leg: b,
                }
                .into());
            }
            let types = [
                left.node.types[from as usize],
                right.node.types[to as usize],
            ];
            let [first, second] = types.map(|number| &self.types[number as usize]);
            if first.dual() != *second {
                return Err(OpenError::LegTypeMismatch { left: a, right: b }.into());
            }
            partners[from as usize] = to;
        }
        let key = (left.number, right.number, partners.into());
        let placement = match self.joins.get(&key) {
            Some(known) => {
                self.stats.reused += 1;
                known.clone()
            }
            None => {
                let found = self.search([left, right], &key.2, budget)?;
                self.joins.insert(key, found.clone());
                found
            }
        };
        let old = left.legs.iter().copied();
        let old = old.chain(right.legs.iter().map(|&leg| leg + left.legs() as u32));
        let legs = old
            .map(|leg| placement.legs[leg as usize])
            .filter(|&leg| leg != NONE)
            .collect();
        let negative = left.negative ^ right.negative ^ placement.negative;
        Ok(self.part(placement.node, legs, negative))
    }

    /// Finds the least partners in the class of a join, and its symmetries.
    fn search(
        &mut self,
        sides: [&Part; 2],
        partners: &[u32],
        budget: usize,
    ) -> Result<Placement, ComponentError> {
        let [left, right] = sides.map(|part| &*part.node);
        let (n, m) = (left.types.len(), right.types.len());
        let points = interleave(n, m);
        let open = n + m;
        let mut mates = vec![open; open];
        for (leg, &partner) in partners.iter().enumerate() {
            if partner != NONE {
                let ends = [points[leg], points[n + partner as usize]];
                mates[ends[0]] = ends[1];
                mates[ends[1]] = ends[0];
            }
        }
        let mut generators = Vec::new();
        for (node, first) in [(left, 0), (right, n)] {
            for symmetry in &node.generators {
                let mut positions: Vec<_> = (0..open).collect();
                let mut labels: Vec<_> = (0..=open).collect();
                for &(leg, image) in &symmetry.legs {
                    let [leg, image] = [points[first + leg], points[first + image]];
                    labels[leg] = image;
                    positions[image] = leg;
                }
                generators.push(Generator {
                    negative: symmetry.negative,
                    positions,
                    labels,
                });
            }
        }
        let found = coset::canonicalise(&mates, open + 1, &generators, budget)?;
        self.stats.searched += 1;
        self.stats.nodes += found.stats().visited;

        // Legs in the canonical numbering: open legs of the left, then of the
        // right side.
        let mut leg_at = vec![0; open];
        for (leg, &point) in points.iter().enumerate() {
            leg_at[point] = leg;
        }
        let word = found.word();
        let mut numbers = vec![NONE; open];
        let mut next = 0;
        for (leg, &point) in points.iter().enumerate() {
            if word[point] == open {
                numbers[leg] = next;
                next += 1;
            }
        }
        let to = &found.transporter().labels;
        let target = |leg: usize| leg_at[to[points[leg]]];
        let legs = (0..open).map(|leg| numbers[target(leg)]).collect();
        let least: Box<[u32]> = points[..n]
            .iter()
            .map(|&point| match word[point] {
                mate if mate == open => NONE,
                mate => (leg_at[mate] - n) as u32,
            })
            .collect();
        let key = (sides[0].number, sides[1].number, least);
        let node = match self.canonical.get(&key) {
            Some(&known) => known,
            None => {
                let symmetries = found.stabiliser_generators().iter().map(|fixer| {
                    // Take the symmetry of the input to the canonical numbering.
                    let mut images = vec![0; open];
                    for leg in 0..open {
                        images[target(leg)] = target(leg_at[fixer.labels[points[leg]]]);
                    }
                    (images, fixer.negative)
                });
                let node = self.combine(left, right, &key, &numbers, symmetries.collect())?;
                let number = self.add(node)?;
                self.canonical.insert(key, number);
                number
            }
        };
        Ok(Placement {
            node,
            legs,
            negative: found.transporter().negative,
        })
    }

    /// Restricts the symmetries of a canonical join to its open legs.
    fn combine(
        &self,
        left: &Node,
        right: &Node,
        key: &JoinKey,
        numbers: &[u32],
        symmetries: Vec<(Vec<usize>, bool)>,
    ) -> Result<Node, ComponentError> {
        let open: Vec<_> = (0..numbers.len())
            .filter(|&leg| numbers[leg] != NONE)
            .collect();
        let joined: Vec<_> = (0..numbers.len())
            .filter(|&leg| numbers[leg] == NONE)
            .collect();
        let mut place = vec![0; numbers.len()];
        for list in [&open, &joined] {
            for (index, &leg) in list.iter().enumerate() {
                place[leg] = index;
            }
        }
        // The joined legs take the role of the ports, so that the group on the
        // open legs and its kernel come out of one chain.
        let shape = Shape {
            occurrences: 0,
            ports: joined.len(),
            legs: open.len(),
        };
        let restrict = |images: &[usize], list: &[usize]| {
            let images = list.iter().map(|&leg| place[images[leg]]).collect();
            Permutation::new(images).expect("symmetries preserve the open legs")
        };
        let moves: Vec<_> = symmetries
            .iter()
            .map(|(images, negative)| Move {
                occurrences: Permutation::identity(0),
                ports: restrict(images, &joined),
                legs: restrict(images, &open),
                negative: *negative,
            })
            .collect();
        let group = BoundaryGroup::generate(shape, &moves).map_err(OpenError::from)?;
        let vanishing =
            left.vanishing || right.vanishing || matches!(group.sign(), BoundarySign::Vanishing(_));
        let generators = group
            .image_lifts()
            .map(|lift| {
                let images = lift.legs().images().iter().copied().enumerate();
                LegSymmetry {
                    legs: images.filter(|(leg, image)| leg != image).collect(),
                    negative: lift.negative() && !vanishing,
                }
            })
            .collect();
        let mut kernel: SymbolicOrder = group.kernel_order_factors().iter().copied().collect();
        kernel.multiply(&left.kernel, 1);
        kernel.multiply(&right.kernel, 1);
        let types = open.iter().map(|&leg| {
            let right_leg = leg.checked_sub(left.types.len());
            right_leg.map_or_else(|| left.types[leg], |leg| right.types[leg])
        });
        let mut size = left.size;
        for (total, more) in size.iter_mut().zip(right.size) {
            *total = total.checked_add(more).ok_or(ComponentError::TooLarge)?;
        }
        Ok(Node {
            source: Source::Join(key.0, key.1, key.2.clone()),
            types: types.collect(),
            generators,
            image: group.image_order_factors().iter().copied().collect(),
            kernel,
            bare: left.bare || right.bare,
            vanishing,
            size,
        })
    }

    /// Writes out the whole network. Leg `i` of the part becomes leg `i`.
    ///
    /// Each leaf is written as the first leaf of its class that was analysed.
    /// The flag tells whether the result is minus the part. It is false for a
    /// vanishing part.
    ///
    /// If the part has several leaves, every factor is marked with its leaf.
    /// All cuts can be read off from these marks, so the symmetries are those
    /// of the part. Use [`Assembly::forget_marks`] to forget the cuts.
    ///
    /// # Errors
    /// Returns an error if the network has more than `limit` leaves, factors or
    /// ports, or if the part belongs to another composer.
    pub fn expand(&self, part: &Part, limit: usize) -> Result<(Assembly, bool), ComponentError> {
        if part.composer != self.catalogue.id {
            return Err(ComponentError::ForeignPart);
        }
        if part.size().iter().any(|&size| size > limit as u128) {
            return Err(ComponentError::TooLarge);
        }
        enum Step {
            Visit(u32),
            Join(u32),
        }
        let several = part.size()[0] > 1;
        let mut result = Assembly::new(Vec::new(), Boundary::Free)?;
        result.declare_all(self.kinds.values())?;
        let mut used = 0;
        let mut negative = part.negative;
        // The ports of the legs of all finished parts that wait for a join.
        let mut finished: Vec<Vec<u32>> = Vec::new();
        let mut steps = vec![Step::Visit(part.number)];
        while let Some(step) = steps.pop() {
            let (Step::Visit(number) | Step::Join(number)) = step;
            match (&self.nodes[number as usize].source, step) {
                (Source::Leaf(network, ports, sign), _) => {
                    negative ^= sign;
                    let first = result.port_count() as u32;
                    if several {
                        let mut marks: Vec<_> = (0..network.factor_count())
                            .map(|factor| network.factor_mark(factor))
                            .collect();
                        marks.sort_unstable();
                        marks.dedup();
                        result.append(network, |mark| {
                            let rank = marks.partition_point(|&other| other < mark);
                            Some(used + 1 + rank as u64)
                        })?;
                        used += marks.len() as u64;
                    } else {
                        result.append(network, Some)?;
                    }
                    finished.push(ports.iter().map(|port| port + first).collect());
                }
                (&Source::Join(left, right, _), Step::Visit(_)) => {
                    steps.extend([Step::Join(number), Step::Visit(right), Step::Visit(left)]);
                }
                (Source::Join(_, _, partners), Step::Join(_)) => {
                    let right = finished.pop().expect("the right part is finished");
                    let left = finished.pop().expect("the left part is finished");
                    let mut open = Vec::new();
                    let mut joined = vec![false; right.len()];
                    for (&port, &partner) in left.iter().zip(partners) {
                        if partner == NONE {
                            open.push(port);
                        } else {
                            joined[partner as usize] = true;
                            let mate = right[partner as usize];
                            result.join(result.port_at(port), result.port_at(mate))?;
                        }
                    }
                    let rest = right.iter().zip(joined).filter(|(_, joined)| !joined);
                    open.extend(rest.map(|(&port, _)| port));
                    finished.push(open);
                }
            }
        }
        let ports = finished.pop().expect("the part is finished");
        let legs = part.legs.iter().map(|&leg| ports[leg as usize]);
        result.rename_legs(legs.collect());
        Ok((result, negative && !part.node.vanishing))
    }
}
