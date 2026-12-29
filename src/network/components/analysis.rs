//! The canonical form, orders, signs and symmetries of a whole network.

use std::collections::HashMap;
use std::fmt;
use std::sync::Arc;

use super::assembly::{Assembly, Group};
use super::catalogue::Class;
use super::count::SymbolicOrder;
use super::moves::SparseMove;
use super::search::Found;
use crate::group::Permutation;
use crate::network::moves::{Move, Shape};
use crate::network::open::Boundary;

/// The result of [`Assembly::analyse`].
///
/// Symmetries are signed moves as in [`Move`]. Two moves that differ only in
/// their sign count separately, and each move has a single sign for the whole
/// network. Orders therefore agree with
/// [`BoundaryGroup::order`](crate::network::boundary::BoundaryGroup::order).
#[derive(Clone, Copy, Debug)]
pub struct Analysis<'a> {
    assembly: &'a Assembly,
}

/// Components of one class that can be exchanged.
#[derive(Clone, Copy, Debug)]
pub struct ClassUse<'a> {
    group: &'a Group,
}

impl<'a> ClassUse<'a> {
    /// Returns the class.
    pub fn class(&self) -> &'a Arc<Class> {
        &self.group.class
    }

    /// Returns the number of components.
    pub fn copies(&self) -> usize {
        self.group.members.len()
    }

    /// Number of the class in its catalogue.
    pub(super) fn number(&self) -> u32 {
        self.group.key.0
    }

    pub(super) fn members(&self) -> &'a [u32] {
        &self.group.members
    }

    /// Returns the marks, identities and leg names of these components, which
    /// the class leaves out. The list is empty for unmarked components without
    /// distinct factors or pinned legs.
    pub fn names(&self) -> &'a [u64] {
        &self.group.key.1
    }
}

/// How the sign of a symmetry depends on its effect on the legs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComponentSign {
    /// Every symmetry is positive.
    Trivial,
    /// The supplied symmetry is odd, and every odd symmetry moves a leg.
    Alternating(SparseMove),
    /// The supplied symmetry is odd and fixes every leg. The network is zero.
    Vanishing(SparseMove),
}

/// A complete invariant of a network under its permitted moves.
///
/// Two networks with the same factors and leg types are equivalent exactly if
/// their forms are equal. Marked and unmarked networks always differ.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalForm {
    entries: Vec<(Arc<Class>, Box<[u64]>, usize)>,
}

impl CanonicalForm {
    /// Returns each class with its names and number of components.
    pub fn entries(&self) -> impl ExactSizeIterator<Item = (&Class, &[u64], usize)> {
        self.entries
            .iter()
            .map(|(class, names, copies)| (&**class, &**names, *copies))
    }
}

impl fmt::Display for CanonicalForm {
    /// Lists the classes as `copies x word`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, (class, _, copies)) in self.entries().enumerate() {
            if index > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{copies} x {:?}", class.word())?;
        }
        Ok(())
    }
}

type Moves<'a> = Box<dyn Iterator<Item = SparseMove> + 'a>;

impl<'a> Analysis<'a> {
    pub(super) fn new(assembly: &'a Assembly) -> Self {
        Self { assembly }
    }

    /// Returns the analysed network.
    pub fn assembly(&self) -> &'a Assembly {
        self.assembly
    }

    fn groups(&self) -> impl Iterator<Item = &'a Group> + 'a {
        let groups = self.assembly.groups.iter();
        groups.filter(|group| !group.members.is_empty())
    }

    /// Returns the groups of exchangeable components in canonical order.
    pub fn classes(&self) -> Vec<ClassUse<'a>> {
        let mut classes: Vec<_> = self.groups().map(|group| ClassUse { group }).collect();
        classes.sort_unstable_by(|a, b| {
            let names = || a.names().cmp(b.names());
            if a.group.key.0 == b.group.key.0 {
                names()
            } else {
                a.class().compare(b.class()).then_with(names)
            }
        });
        classes
    }

    /// Returns the number of connected components.
    pub fn component_count(&self) -> usize {
        self.groups().map(|group| group.members.len()).sum()
    }

    /// Returns the canonical form.
    pub fn form(&self) -> CanonicalForm {
        let entry = |class: &ClassUse| {
            (
                Arc::clone(class.class()),
                class.names().into(),
                class.copies(),
            )
        };
        CanonicalForm {
            entries: self.classes().iter().map(entry).collect(),
        }
    }

    /// Whether the negative move that fixes every point is permitted.
    pub fn has_bare_sign(&self) -> bool {
        self.groups().any(|group| group.class.has_bare_sign())
    }

    fn sign_factor(&self) -> SymbolicOrder {
        [1 + usize::from(self.has_bare_sign())]
            .into_iter()
            .collect()
    }

    /// Returns the number of symmetries.
    ///
    /// If a class has `m` components with `u` unsigned symmetries each, it
    /// contributes `uᵐ m!`. A permitted bare sign contributes one factor two for
    /// the whole network.
    pub fn order(&self) -> SymbolicOrder {
        let mut order = self.sign_factor();
        for group in self.groups() {
            let copies = group.members.len();
            order.multiply(&group.class.order(), copies as u128);
            order.multiply_factorial(copies, 1);
        }
        order
    }

    /// Returns the number of symmetries that fix every leg. Components with
    /// open legs then stay in place.
    pub fn kernel_order(&self) -> SymbolicOrder {
        let mut order = self.sign_factor();
        for group in self.groups() {
            let copies = group.members.len();
            order.multiply(&group.class.kernel_order(), copies as u128);
            if !group.class.is_open() {
                order.multiply_factorial(copies, 1);
            }
        }
        order
    }

    /// Returns the order of the group induced on the legs.
    pub fn image_order(&self) -> SymbolicOrder {
        let mut order = SymbolicOrder::one();
        for group in self.groups() {
            if group.class.is_open() {
                let copies = group.members.len();
                order.multiply(&group.class.image_order(), copies as u128);
                order.multiply_factorial(copies, 1);
            }
        }
        order
    }

    /// Returns the number of permitted moves. They preserve the marks of the
    /// factors, but need not preserve the wires.
    pub fn group_order(&self) -> SymbolicOrder {
        let assembly = self.assembly;
        let mut order = self.sign_factor();
        for entry in &assembly.kinds {
            for factor in entry.kind.slots.order_factors() {
                order.multiply_power(factor, u128::from(entry.count));
            }
        }
        let mut marked: HashMap<_, usize> = HashMap::new();
        for (factor, &kind) in assembly.factor_kinds.iter().enumerate() {
            if !assembly.kinds[kind as usize].kind.is_distinct() {
                *marked
                    .entry((kind, assembly.factor_mark(factor)))
                    .or_default() += 1;
            }
        }
        for count in marked.into_values() {
            order.multiply_factorial(count, 1);
        }
        if assembly.boundary == Boundary::Free {
            let mut legs = vec![0; assembly.types.len()];
            for (_, port) in assembly.open_legs() {
                legs[assembly.type_of(port) as usize] += 1;
            }
            for count in legs {
                order.multiply_factorial(count, 1);
            }
        }
        order
    }

    /// Returns the number of distinct networks reached by permitted moves.
    ///
    /// # Panics
    /// Panics if the order of the symmetries does not divide that of the
    /// permitted moves. This would mean that an order is wrong.
    pub fn orbit_len(&self) -> SymbolicOrder {
        self.group_order()
            .divide(&self.order())
            .expect("the order of a subgroup divides that of the group")
    }

    /// Describes the signs of the symmetries, with a negative witness if any.
    pub fn sign(&self) -> ComponentSign {
        if self.has_bare_sign() {
            return ComponentSign::Vanishing(self.bare());
        }
        let mut alternating = None;
        for group in self.groups() {
            let class = &group.class;
            if let Some(odd) = class.odd(class.leg_levels()) {
                return ComponentSign::Vanishing(self.local(group.members[0], odd));
            }
            let exchange = class.exchange_is_odd() && group.members.len() > 1;
            if exchange && !class.is_open() {
                return ComponentSign::Vanishing(self.exchange(group, 0, 1));
            }
            if alternating.is_none() {
                alternating = if exchange {
                    Some(self.exchange(group, 0, 1))
                } else {
                    class.odd(0).map(|odd| self.local(group.members[0], odd))
                };
            }
        }
        alternating.map_or(ComponentSign::Trivial, ComponentSign::Alternating)
    }

    /// Returns generators of all symmetries.
    ///
    /// Each class supplies the symmetries of its first component and exchanges
    /// of consecutive components. Conjugation gives those of the others. Moves
    /// are built one at a time.
    pub fn generators(&self) -> impl Iterator<Item = SparseMove> + 'a {
        let this = *self;
        let bare = self.has_bare_sign().then(|| self.bare());
        self.groups()
            .flat_map(move |group| -> Moves<'a> {
                let first = this.locals(group.members[0], &group.class, 0);
                Box::new(first.chain(this.exchanges(group)))
            })
            .chain(bare)
    }

    /// Returns generators of the symmetries that fix every leg.
    pub fn kernel_generators(&self) -> impl Iterator<Item = SparseMove> + 'a {
        let this = *self;
        let bare = self.has_bare_sign().then(|| self.bare());
        self.groups()
            .flat_map(move |group| -> Moves<'a> {
                let class = &group.class;
                if class.is_open() {
                    // An exchange would move legs, so list every component.
                    let level = class.leg_levels();
                    let members = group.members.iter();
                    Box::new(members.flat_map(move |&member| this.locals(member, class, level)))
                } else {
                    let first = this.locals(group.members[0], class, 0);
                    Box::new(first.chain(this.exchanges(group)))
                }
            })
            .chain(bare)
    }

    fn bare(&self) -> SparseMove {
        SparseMove {
            negative: true,
            ..SparseMove::default()
        }
    }

    /// Symmetries of one component that fix the ports chosen above `level`.
    fn locals(
        self,
        component: u32,
        class: &'a Class,
        level: usize,
    ) -> impl Iterator<Item = SparseMove> + use<'a> {
        let this = self;
        let mut ports = None;
        class
            .symmetries
            .iter()
            .filter(move |found| found.level as usize >= level)
            .map(move |found| {
                let ports = ports.get_or_insert_with(|| this.ports(component));
                this.moved(found.ports.iter().copied(), ports, ports, found.negative)
            })
    }

    fn local(&self, component: u32, found: &Found) -> SparseMove {
        let ports = self.ports(component);
        self.moved(found.ports.iter().copied(), &ports, &ports, found.negative)
    }

    fn exchanges(&self, group: &'a Group) -> impl Iterator<Item = SparseMove> + 'a {
        let this = *self;
        (1..group.members.len()).map(move |second| this.exchange(group, second - 1, second))
    }

    /// Exchanges two components of a group.
    fn exchange(&self, group: &Group, first: usize, second: usize) -> SparseMove {
        let [first, second] = [first, second].map(|index| group.members[index]);
        let [a, b] = [first, second].map(|component| self.ports(component));
        let points = 0..a.len() as u32;
        let mut result = self.moved(points.clone().map(|p| (p, p)), &a, &b, false);
        let back = self.moved(points.map(|p| (p, p)), &b, &a, false);
        result.occurrences.extend(back.occurrences);
        result.ports.extend(back.ports);
        result.legs.extend(back.legs);
        if a.is_empty() {
            // A factor without slots leaves no trace in the ports.
            let [a, b] = [first, second].map(|c| self.assembly.members_of(c)[0] as usize);
            result.occurrences.extend([(a, b), (b, a)]);
        }
        for list in [&mut result.occurrences, &mut result.ports, &mut result.legs] {
            list.sort_unstable();
        }
        result.negative = group.class.exchange_is_odd();
        result
    }

    /// The network factor at each canonical occurrence, with a free entry.
    pub(super) fn factors(&self, component: u32) -> Vec<(u32, usize)> {
        let assembly = self.assembly;
        let entry = &assembly.components[component as usize];
        let presentation = entry
            .presentation
            .as_ref()
            .expect("the analysis is complete");
        let members = assembly.members_of(component);
        let mut result = vec![(0, 0); members.len()];
        for (&factor, &place) in members.iter().zip(&presentation.occurrences) {
            result[place as usize].0 = factor;
        }
        result
    }

    /// The network port at each canonical port of a component.
    pub(super) fn ports(&self, component: u32) -> Vec<u32> {
        let assembly = self.assembly;
        let entry = &assembly.components[component as usize];
        let presentation = entry
            .presentation
            .as_ref()
            .expect("the analysis is complete");
        let mut result = vec![0; presentation.ports.len()];
        let mut next = 0;
        for &factor in assembly.members_of(component) {
            for port in assembly.starts[factor as usize]..assembly.starts[factor as usize + 1] {
                result[presentation.ports[next] as usize] = port;
                next += 1;
            }
        }
        result
    }

    /// Translates images of canonical ports to the network.
    fn moved(
        &self,
        pairs: impl Iterator<Item = (u32, u32)>,
        sources: &[u32],
        targets: &[u32],
        negative: bool,
    ) -> SparseMove {
        let assembly = self.assembly;
        let mut result = SparseMove {
            negative,
            ..SparseMove::default()
        };
        for (point, image) in pairs {
            let (port, image) = (sources[point as usize], targets[image as usize]);
            if port == image {
                continue;
            }
            result.ports.push((port as usize, image as usize));
            if let (Some(leg), Some(image)) = (assembly.leg_at(port), assembly.leg_at(image)) {
                result.legs.push((leg, image));
            }
            let [factor, image] = [port, image].map(|p| assembly.owners[p as usize] as usize);
            if factor != image {
                result.occurrences.push((factor, image));
            }
        }
        for list in [&mut result.occurrences, &mut result.ports, &mut result.legs] {
            list.sort_unstable();
            list.dedup();
        }
        result
    }

    /// Returns a symmetry with the given effect on the legs, if there is one.
    /// `moved` lists the names of the moved legs with their images. The other
    /// such symmetries differ by symmetries that fix every leg.
    pub fn lift(&self, moved: &[(usize, usize)]) -> Option<SparseMove> {
        let assembly = self.assembly;
        let images: HashMap<_, _> = moved.iter().copied().collect();
        let mut sources: Vec<_> = moved.iter().map(|pair| pair.0).collect();
        let mut targets: Vec<_> = moved.iter().map(|pair| pair.1).collect();
        sources.sort_unstable();
        targets.sort_unstable();
        sources.dedup();
        if sources != targets || sources.len() != moved.len() {
            return None;
        }
        let port_of = |leg: usize| {
            let port = assembly.leg_port(leg)?;
            Some(assembly.starts[port.factor] + port.slot as u32)
        };
        let component = |port: u32| assembly.component_of[assembly.owners[port as usize] as usize];
        let mut touched = Vec::with_capacity(sources.len());
        for &leg in &sources {
            touched.push(component(port_of(leg)?));
        }
        touched.sort_unstable();
        touched.dedup();
        let mut result = SparseMove::default();
        let mut next = HashMap::new();
        for &source in &touched {
            let group = assembly.components[source as usize].group;
            let class = &assembly.groups[group as usize].class;
            let ports = self.ports(source);
            // Images of the canonical ports that have a leg.
            let mut wanted = Vec::with_capacity(class.legs());
            for (point, &port) in ports.iter().enumerate() {
                if let Some(leg) = assembly.leg_at(port) {
                    let image = images.get(&leg).copied().unwrap_or(leg);
                    wanted.push((point as u32, port_of(image)?));
                }
            }
            let target = component(wanted[0].1);
            if assembly.components[target as usize].group != group
                || wanted.iter().any(|&(_, port)| component(port) != target)
            {
                return None;
            }
            let others = self.ports(target);
            let points: HashMap<_, _> = others.iter().zip(0u32..).map(|(&p, i)| (p, i)).collect();
            for (_, port) in &mut wanted {
                *port = points[port];
            }
            let (images, negative) = class.lift(&wanted)?;
            let part = self.moved((0..).zip(images), &ports, &others, negative);
            result.occurrences.extend(part.occurrences);
            result.ports.extend(part.ports);
            result.legs.extend(part.legs);
            result.negative ^= negative;
            next.insert(source, (target, class.exchange_is_odd()));
        }
        // Every even cycle of components with odd exchanges gives a sign.
        for &start in &touched {
            let mut at = start;
            while let Some((target, odd)) = next.remove(&at) {
                result.negative ^= odd && target != start;
                at = target;
            }
        }
        for list in [&mut result.occurrences, &mut result.ports, &mut result.legs] {
            list.sort_unstable();
        }
        Some(result)
    }

    /// Returns a move to the canonical network.
    ///
    /// The canonical network lists the components in the order of
    /// [`Self::classes`]. Their factors take the first free places of the same
    /// kind and mark, and exchangeable legs are numbered in port order. Legs are
    /// counted by increasing name. Two equivalent networks with the same factors
    /// are moved to the same network. The move has one entry for every point.
    pub fn transport(&self) -> Move {
        let assembly = self.assembly;
        let names: Vec<_> = assembly.open_legs().collect();
        let shape = Shape {
            occurrences: assembly.factor_count(),
            ports: assembly.port_count(),
            legs: names.len(),
        };
        let mut places: HashMap<_, Vec<u32>> = HashMap::new();
        for (factor, &kind) in assembly.factor_kinds.iter().enumerate().rev() {
            let key = (kind, assembly.factor_mark(factor));
            places.entry(key).or_default().push(factor as u32);
        }
        let mut occurrences = vec![0; shape.occurrences];
        let mut ports = vec![0; shape.ports];
        let mut negative = false;
        for class in self.classes() {
            for &component in &class.group.members {
                let members = assembly.members_of(component);
                let entry = &assembly.components[component as usize];
                let presentation = entry
                    .presentation
                    .as_ref()
                    .expect("the analysis is complete");
                negative ^= presentation.negative;
                // The factor of the network at each canonical occurrence.
                let mut order = vec![0; members.len()];
                for (&factor, &place) in members.iter().zip(&presentation.occurrences) {
                    order[place as usize] = factor as usize;
                }
                for &factor in &order {
                    let kind = assembly.factor_kinds[factor];
                    occurrences[factor] = if assembly.kinds[kind as usize].kind.is_distinct() {
                        factor
                    } else {
                        let key = (kind, assembly.factor_mark(factor));
                        let place = places.get_mut(&key).and_then(Vec::pop);
                        place.expect("places are counted by kind and mark") as usize
                    };
                }
                let mut next = 0;
                for (&factor, &place) in members.iter().zip(&presentation.occurrences) {
                    let factor = factor as usize;
                    let canonical = class.class().slots(place as usize).start as u32;
                    for port in assembly.starts[factor]..assembly.starts[factor + 1] {
                        let slot = presentation.ports[next] - canonical;
                        ports[port as usize] =
                            (assembly.starts[occurrences[factor]] + slot) as usize;
                        next += 1;
                    }
                }
            }
        }
        // Count the cycles of odd factors.
        let mut seen = vec![false; shape.occurrences];
        for start in 0..shape.occurrences {
            if !assembly.kinds[assembly.factor_kinds[start] as usize]
                .kind
                .is_odd()
            {
                continue;
            }
            let mut factor = start;
            while !std::mem::replace(&mut seen[factor], true) {
                factor = occurrences[factor];
                negative ^= factor != start;
            }
        }
        let legs = if assembly.boundary == Boundary::Pinned {
            (0..shape.legs).collect()
        } else {
            // Legs of one type take their numbers in the order of the ports.
            let mut numbers: Vec<Vec<usize>> = vec![Vec::new(); assembly.types.len()];
            for (number, &(_, port)) in names.iter().enumerate().rev() {
                numbers[assembly.type_of(port) as usize].push(number);
            }
            let mut ends: Vec<_> = names
                .iter()
                .enumerate()
                .map(|(number, &(_, port))| (ports[port as usize], number, port))
                .collect();
            ends.sort_unstable();
            let mut legs = vec![0; shape.legs];
            for (_, number, port) in ends {
                let free = &mut numbers[assembly.type_of(port) as usize];
                legs[number] = free.pop().expect("legs are counted by type");
            }
            legs
        };
        let permutation = |images| Permutation::new(images).expect("each place is used once");
        Move {
            occurrences: permutation(occurrences),
            ports: permutation(ports),
            legs: permutation(legs),
            negative,
        }
    }
}
