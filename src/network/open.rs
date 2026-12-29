//! Open networks up to relabelling, with the transports between them.
//!
//! An open network is a [`Network`] whose external labels are boundary legs.
//! Slots and legs are typed, and a wire joins dual types. [`OpenNetwork::analyse`]
//! returns a canonical representative, a move to it, and the group of all
//! symmetries acting on the legs. Two open networks are related by exactly the
//! moves in [`Transports`].

use std::collections::BTreeMap;
use std::fmt;

use super::boundary::BoundaryGroup;
use super::moves::{Move, Shape, transposition};
use super::{CompiledNetwork, FactorKind, Network, NetworkError, Port, SlotGenerator, Wire};
use crate::Generator;
use crate::coset::{self, CosetError, SearchStats};
use crate::group::{Permutation, PermutationError};
use crate::order::Order;

/// Whether a type is its own dual or one of a dual pair.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Variance {
    /// Contracts with the same type.
    SelfDual,
    /// Contracts with [`Variance::Upper`].
    Lower,
    /// Contracts with [`Variance::Lower`].
    Upper,
}

/// The type of a slot and of the leg attached to it.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PortType {
    /// Name of the index space or field.
    pub space: String,
    /// Side of the dual pairing.
    pub variance: Variance,
}

impl PortType {
    /// A type that contracts with itself.
    pub fn self_dual(space: impl Into<String>) -> Self {
        Self::new(space, Variance::SelfDual)
    }

    /// The lower member of a dual pair.
    pub fn lower(space: impl Into<String>) -> Self {
        Self::new(space, Variance::Lower)
    }

    /// The upper member of a dual pair.
    pub fn upper(space: impl Into<String>) -> Self {
        Self::new(space, Variance::Upper)
    }

    fn new(space: impl Into<String>, variance: Variance) -> Self {
        Self {
            space: space.into(),
            variance,
        }
    }

    /// Returns the type with which this one contracts.
    pub fn dual(&self) -> Self {
        Self::new(self.space.clone(), self.dual_variance())
    }

    /// Whether a wire may connect these two types.
    pub fn pairs_with(&self, other: &Self) -> bool {
        self.dual_variance() == other.variance && self.space == other.space
    }

    fn dual_variance(&self) -> Variance {
        match self.variance {
            Variance::SelfDual => Variance::SelfDual,
            Variance::Lower => Variance::Upper,
            Variance::Upper => Variance::Lower,
        }
    }
}

/// A factor kind with a type for each slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OpenKind {
    /// Unique name of the kind.
    pub name: String,
    /// Type of each slot, in slot order.
    pub slots: Vec<PortType>,
    /// Signed slot permutations. Each must preserve the slot types.
    pub slot_generators: Vec<SlotGenerator>,
    /// Whether occurrences of the kind can be exchanged.
    pub exchange: super::Exchange,
}

/// Invalid open networks and failed analyses.
#[derive(Debug)]
pub enum OpenError {
    /// The untyped layout or wiring is invalid.
    Network(NetworkError),
    /// A slot generator maps a slot to one of another type.
    SlotTypeMismatch {
        kind: String,
        generator: usize,
        slot: usize,
    },
    /// A wire joins two ports whose types are not dual.
    WireTypeMismatch { left: Port, right: Port },
    /// Two pieces declare different kinds under one name.
    KindConflict { name: String },
    /// A gluing refers to a leg outside a boundary.
    InvalidLeg {
        side: Side,
        leg: usize,
        leg_count: usize,
    },
    /// A gluing uses one leg more than once.
    ReusedLeg { side: Side, leg: usize },
    /// A gluing joins two legs whose types are not dual.
    LegTypeMismatch { left: usize, right: usize },
    /// The boundaries admit no gluing of the requested size.
    NoGluing,
    /// The canonical search failed or exhausted its budget.
    Search(CosetError),
    /// Moves of different shapes were combined.
    Shape(PermutationError),
}

/// One of the two distinguished sides of a gluing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Side {
    Left,
    Right,
}

impl fmt::Display for Side {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Left => "left",
            Self::Right => "right",
        })
    }
}

impl fmt::Display for OpenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Network(error) => error.fmt(f),
            Self::SlotTypeMismatch {
                kind,
                generator,
                slot,
            } => write!(
                f,
                "slot generator {generator} of kind {kind:?} changes the type of slot {slot}"
            ),
            Self::WireTypeMismatch { left, right } => {
                write!(f, "wire joins {left} to {right}, whose types are not dual")
            }
            Self::KindConflict { name } => {
                write!(f, "the pieces declare different kinds named {name:?}")
            }
            Self::InvalidLeg {
                side,
                leg,
                leg_count,
            } => write!(f, "{side} leg {leg} is outside 0..{leg_count}"),
            Self::ReusedLeg { side, leg } => write!(f, "{side} leg {leg} is glued twice"),
            Self::LegTypeMismatch { left, right } => write!(
                f,
                "left leg {left} and right leg {right} do not have dual types"
            ),
            Self::NoGluing => f.write_str("the boundary types admit no such gluing"),
            Self::Search(error) => error.fmt(f),
            Self::Shape(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for OpenError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Network(error) => Some(error),
            Self::Search(error) => Some(error),
            Self::Shape(error) => Some(error),
            _ => None,
        }
    }
}

impl From<NetworkError> for OpenError {
    fn from(error: NetworkError) -> Self {
        Self::Network(error)
    }
}

impl From<CosetError> for OpenError {
    fn from(error: CosetError) -> Self {
        Self::Search(error)
    }
}

impl From<PermutationError> for OpenError {
    fn from(error: PermutationError) -> Self {
        Self::Shape(error)
    }
}

/// Which relabellings of the boundary an analysis permits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Boundary {
    /// Every leg keeps its name.
    Pinned,
    /// Legs of the same type can be permuted, with positive sign.
    Free,
}

/// A typed network with numbered boundary legs.
#[derive(Clone, Debug)]
pub struct OpenNetwork {
    pub(super) network: Network,
    pub(super) kinds: BTreeMap<String, OpenKind>,
    leg_types: Vec<PortType>,
    // Compiled port of each leg.
    pub(super) leg_ports: Vec<usize>,
}

impl OpenNetwork {
    /// Builds an open network. The arguments have the same meaning as in
    /// [`Network::new`], with external label `j` read as boundary leg `j`.
    /// A leg takes the type of its slot.
    ///
    /// # Errors
    /// Rejects the errors of [`Network::new`], slot generators that change a
    /// type, and wires between types that are not dual.
    pub fn new(
        kinds: Vec<OpenKind>,
        factor_kinds: &[&str],
        leg_count: usize,
        wires: &[Wire],
    ) -> Result<Self, OpenError> {
        let untyped = kinds
            .iter()
            .map(|kind| FactorKind {
                name: kind.name.clone(),
                arity: kind.slots.len(),
                slot_generators: kind.slot_generators.clone(),
                exchange: kind.exchange,
            })
            .collect();
        let network = Network::new(untyped, factor_kinds, leg_count, wires)?;
        for kind in &kinds {
            for (generator, moved) in kind.slot_generators.iter().enumerate() {
                for (slot, &image) in moved.pushforward.iter().enumerate() {
                    if kind.slots[slot] != kind.slots[image] {
                        return Err(OpenError::SlotTypeMismatch {
                            kind: kind.name.clone(),
                            generator,
                            slot,
                        });
                    }
                }
            }
        }
        let kinds: BTreeMap<_, _> = kinds.into_iter().map(|k| (k.name.clone(), k)).collect();
        let mut port_types = Vec::with_capacity(network.word.len());
        for factor in &network.layout.factors {
            let name = &network.layout.kinds[factor.kind].name;
            port_types.extend(kinds[name].slots.iter().cloned());
        }
        for &wire in wires {
            if let Wire::Internal(left, right) = wire {
                let of = |port| &port_types[network.port_index(port).expect("wires were checked")];
                if !of(left).pairs_with(of(right)) {
                    return Err(OpenError::WireTypeMismatch { left, right });
                }
            }
        }
        let mut leg_ports = vec![0; leg_count];
        for (port, &label) in network.word.iter().enumerate() {
            if let Some(leg) = label.checked_sub(network.word.len()) {
                leg_ports[leg] = port;
            }
        }
        Ok(Self {
            network,
            kinds,
            leg_types: leg_ports.iter().map(|&p| port_types[p].clone()).collect(),
            leg_ports,
        })
    }

    /// Returns the untyped network.
    pub fn network(&self) -> &Network {
        &self.network
    }

    /// Returns the mate word. Entry `n + j` denotes leg `j`, where `n` is the
    /// number of ports.
    pub fn word(&self) -> &[usize] {
        &self.network.word
    }

    /// Returns the sizes of the occurrence, port and leg sets.
    pub fn shape(&self) -> Shape {
        self.network.shape()
    }

    /// Returns the kind of an input factor.
    pub fn factor_kind(&self, factor: usize) -> Option<&OpenKind> {
        let layout = &self.network.layout;
        let occurrence = self.network.occurrence_index(factor)?;
        self.kinds
            .get(&layout.kinds[layout.factors[occurrence].kind].name)
    }

    /// Returns the type of each boundary leg.
    pub fn leg_types(&self) -> &[PortType] {
        &self.leg_types
    }

    /// Returns the generating moves. Local moves and factor exchanges come
    /// first and fix the legs. With a free boundary, exchanges of consecutive
    /// legs of one type follow.
    pub fn moves(&self, boundary: Boundary) -> Vec<Move> {
        let shape = self.shape();
        let mut moves = self.network.moves();
        if boundary == Boundary::Free {
            let mut last = BTreeMap::new();
            for (leg, port_type) in self.leg_types.iter().enumerate() {
                if let Some(earlier) = last.insert(port_type, leg) {
                    moves.push(Move {
                        legs: transposition(shape.legs, earlier, leg),
                        ..Move::identity(shape)
                    });
                }
            }
        }
        moves
    }

    /// Groups the legs that can be exchanged. Classes are numbered by their
    /// first leg.
    fn leg_classes(&self, boundary: Boundary) -> Vec<Vec<usize>> {
        let mut classes: Vec<Vec<usize>> = Vec::new();
        for (leg, port_type) in self.leg_types.iter().enumerate() {
            let known = classes
                .iter_mut()
                .find(|class| boundary == Boundary::Free && self.leg_types[class[0]] == *port_type);
            match known {
                Some(class) => class.push(leg),
                None => classes.push(vec![leg]),
            }
        }
        classes
    }

    /// Returns the word action used by [`Self::analyse`].
    ///
    /// Labels are ports, then classes of interchangeable legs, then factor
    /// occurrences. Only the generators of [`Network::moves`] appear. With a
    /// free boundary each leg is replaced by its type. A move of the ports that
    /// fixes this word extends to the legs in exactly one way, so exchanges of
    /// legs need no search.
    pub fn compile(&self, boundary: Boundary) -> CompiledNetwork {
        let shape = self.shape();
        let classes = self.leg_classes(boundary);
        let mut word = self.network.word.clone();
        for (class, legs) in classes.iter().enumerate() {
            for &leg in legs {
                word[self.leg_ports[leg]] = shape.ports + class;
            }
        }
        let moves = self.network.moves();
        CompiledNetwork {
            word,
            label_count: shape.ports + classes.len() + shape.occurrences,
            generators: moves.iter().map(|g| g.generator(classes.len())).collect(),
        }
    }

    /// Applies a move. The result has the same layout and types.
    ///
    /// The move must preserve port and leg types and send occurrences to
    /// occurrences of the same kind. Every product of [`Self::moves`] does.
    ///
    /// # Errors
    /// Returns an error if the shapes differ.
    pub fn apply(&self, element: &Move) -> Result<Self, OpenError> {
        let shape = self.shape();
        if element.shape() != shape {
            return Err(PermutationError::DegreeMismatch {
                expected: shape.ports,
                actual: element.ports.degree(),
            }
            .into());
        }
        let mut result = self.clone();
        for (port, &label) in self.network.word.iter().enumerate() {
            let image = match label.checked_sub(shape.ports) {
                Some(leg) => shape.ports + element.legs.images()[leg],
                None => element.ports.images()[label],
            };
            result.network.word[element.ports.images()[port]] = image;
        }
        for (leg, &port) in self.leg_ports.iter().enumerate() {
            result.leg_ports[element.legs.images()[leg]] = element.ports.images()[port];
        }
        Ok(result)
    }

    /// Finds a canonical representative, a move to it, and all symmetries.
    ///
    /// The representative has the least word of [`Self::compile`]. Legs that can
    /// be exchanged are numbered in port order. If legs of one type are
    /// consecutive, or the boundary is pinned, its mate word is the least one.
    ///
    /// `node_budget` bounds the cosets visited by [`coset::canonicalise`].
    ///
    /// # Errors
    /// Returns an error if the search fails or exceeds the budget.
    pub fn analyse(
        &self,
        boundary: Boundary,
        node_budget: usize,
    ) -> Result<OpenAnalysis, OpenError> {
        let shape = self.shape();
        let action = self.compile(boundary);
        let result = coset::canonicalise(
            &action.word,
            action.label_count,
            &action.generators,
            node_budget,
        )?;
        let classes = self.leg_classes(boundary);
        // The leg at each port, for the input and for the least word.
        let mut input_legs = vec![usize::MAX; shape.ports];
        for (leg, &port) in self.leg_ports.iter().enumerate() {
            input_legs[port] = leg;
        }
        let mut least_legs = vec![usize::MAX; shape.ports];
        for (class, legs) in classes.iter().enumerate() {
            let label = shape.ports + class;
            let ports = (0..shape.ports).filter(|&port| result.word()[port] == label);
            for (port, &leg) in ports.zip(legs) {
                least_legs[port] = leg;
            }
        }
        // The ports determine the legs, given the leg at each target port.
        let extend = |generator: &Generator, target: &[usize]| {
            Move::from_generator(generator, classes.len(), |ports| {
                let images = self.leg_ports.iter().map(|&p| target[ports.images()[p]]);
                Permutation::new(images.collect()).expect("the move preserves the leg classes")
            })
        };
        let transport = extend(result.transporter(), &least_legs)?;
        let mut symmetries = Vec::with_capacity(result.stabiliser_generators().len());
        for generator in result.stabiliser_generators() {
            symmetries.push(extend(generator, &input_legs)?);
        }
        let mut group_order_factors = result.group_chain().order_factors().to_vec();
        group_order_factors.extend(classes.iter().flat_map(|class| 1..=class.len()));
        Ok(OpenAnalysis {
            boundary,
            canonical: self.apply(&transport)?,
            network: self.clone(),
            transport,
            symmetry: BoundaryGroup::generate(shape, &symmetries)?,
            group_order_factors,
            stats: result.stats(),
        })
    }

    /// Whether moves between the two networks are defined. The occurrences
    /// must have the same kinds in the same compiled order, and the legs the
    /// same types.
    fn same_frame(&self, other: &Self) -> bool {
        let kinds = |open: &Self| -> Vec<OpenKind> {
            let layout = &open.network.layout;
            layout
                .factors
                .iter()
                .map(|factor| open.kinds[&layout.kinds[factor.kind].name].clone())
                .collect()
        };
        self.leg_types == other.leg_types && kinds(self) == kinds(other)
    }
}

/// A canonical open network, a move to it, and the symmetries of the input.
#[derive(Clone, Debug)]
pub struct OpenAnalysis {
    boundary: Boundary,
    network: OpenNetwork,
    canonical: OpenNetwork,
    transport: Move,
    symmetry: BoundaryGroup,
    group_order_factors: Vec<usize>,
    stats: SearchStats,
}

impl OpenAnalysis {
    /// Boundary convention used to compute this representative and its symmetries.
    pub fn boundary(&self) -> Boundary {
        self.boundary
    }

    /// Returns the input network.
    pub fn network(&self) -> &OpenNetwork {
        &self.network
    }

    /// Returns the representative with the least mate word.
    pub fn canonical(&self) -> &OpenNetwork {
        &self.canonical
    }

    /// Returns a move from the input to the representative.
    pub fn transport(&self) -> &Move {
        &self.transport
    }

    /// Returns all symmetries of the input. With a pinned boundary this is
    /// the kernel of the group obtained with a free boundary.
    pub fn symmetry(&self) -> &BoundaryGroup {
        &self.symmetry
    }

    /// Returns the order of the group of permitted moves.
    pub fn group_order(&self) -> Order {
        self.group_order_factors.iter().copied().product()
    }

    /// Returns the number of distinct relabellings of the input.
    pub fn orbit_len(&self) -> Order {
        let mut order = self.group_order();
        for &factor in self.symmetry.order_factors() {
            order.div_exact_assign(factor);
        }
        order
    }

    /// Returns the counts from the coset search.
    pub fn stats(&self) -> SearchStats {
        self.stats
    }

    /// Returns the input as a piece that can be glued.
    pub fn piece(&self) -> Piece {
        Piece {
            network: self.network.clone(),
            symmetry: self.symmetry.clone(),
        }
    }

    /// Returns the canonical representative as a piece that can be glued. Its
    /// symmetries are the conjugates of the input symmetries by the transport.
    ///
    /// # Errors
    /// Returns an error only if a group operation fails.
    pub fn canonical_piece(&self) -> Result<Piece, OpenError> {
        Ok(Piece {
            network: self.canonical.clone(),
            symmetry: conjugate(&self.symmetry, &self.transport)?,
        })
    }

    /// Returns all moves from this input to `other`, or `None` if there are
    /// none. Both analyses must use the same boundary convention.
    pub fn transports_to(&self, other: &Self) -> Option<Transports> {
        if self.boundary != other.boundary
            || !self.network.same_frame(&other.network)
            || self.canonical.word() != other.canonical.word()
        {
            return None;
        }
        let base = self
            .transport
            .then(&other.transport.inverse())
            .expect("networks in one frame have one shape");
        Some(Transports {
            base,
            symmetry: self.symmetry.clone(),
        })
    }
}

fn conjugate(group: &BoundaryGroup, by: &Move) -> Result<BoundaryGroup, PermutationError> {
    let back = by.inverse();
    let generators = group
        .generators()
        .map(|g| back.then(&g)?.then(by))
        .collect::<Result<Vec<_>, _>>()?;
    BoundaryGroup::generate(group.shape(), &generators)
}

/// The complete set of moves between two isomorphic open networks.
///
/// If `t` is one move from `x` to `y`, the others are `s t` for symmetries `s`
/// of `x`. The symmetries of `x` and of `y` both act freely and transitively.
#[derive(Clone, Debug)]
pub struct Transports {
    base: Move,
    symmetry: BoundaryGroup,
}

impl Transports {
    /// Returns the chosen move.
    pub fn base(&self) -> &Move {
        &self.base
    }

    /// Returns the number of moves.
    pub fn order(&self) -> Order {
        self.symmetry.order()
    }

    /// Returns whether a move takes the first network to the second.
    pub fn contains(&self, element: &Move) -> bool {
        element
            .then(&self.base.inverse())
            .is_ok_and(|symmetry| self.symmetry.contains(&symmetry))
    }

    /// Returns a move with the given effect on the legs.
    ///
    /// All such moves have the same sign unless the symmetry group reports
    /// [`super::boundary::BoundarySign::Vanishing`]. Take the identity to
    /// compare two networks whose legs carry the same names.
    pub fn with_legs(&self, legs: &Permutation) -> Option<Move> {
        let needed = legs.then(&self.base.legs.inverse()).ok()?;
        let symmetry = self.symmetry.lift(&needed)?;
        symmetry.then(&self.base).ok()
    }
}

/// An open network with a group of its symmetries.
///
/// The group can be a proper subgroup. A piece obtained by gluing keeps only
/// the symmetries that preserve the cut and its two sides. Use
/// [`Self::forget_cut`] to recover the full group.
#[derive(Clone, Debug)]
pub struct Piece {
    pub(super) network: OpenNetwork,
    pub(super) symmetry: BoundaryGroup,
}

impl Piece {
    /// Returns the underlying open network.
    pub fn network(&self) -> &OpenNetwork {
        &self.network
    }

    /// Returns the recorded symmetries.
    pub fn symmetry(&self) -> &BoundaryGroup {
        &self.symmetry
    }

    /// Analyses the network with every permitted move and a free boundary.
    ///
    /// The recorded group is a subgroup of the resulting symmetries.
    ///
    /// # Errors
    /// Returns an error if the search fails or exceeds the budget.
    pub fn forget_cut(&self, node_budget: usize) -> Result<OpenAnalysis, OpenError> {
        self.network.analyse(Boundary::Free, node_budget)
    }
}
