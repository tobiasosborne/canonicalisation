//! A network that can be edited one wire at a time.
//!
//! Edits only mark components as changed. The next analysis finds the new
//! components among the changed ones and looks them up in the catalogue. All
//! other components keep their class and transport.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Arc;

use super::analysis::Analysis;
use super::catalogue::{Catalogue, Class, Form, Presentation};
use super::kinds::Kind;
use super::{ComponentError, Cut};
use crate::network::open::{Boundary, OpenError, OpenKind, OpenNetwork, PortType, Side};
use crate::network::{Port, Wire};

const NONE: u32 = u32::MAX;
/// Set in a port's link if the port has an open leg. The rest is its name.
const OPEN: u32 = 1 << 31;

/// A kind used by an assembly.
#[derive(Clone, Debug)]
pub(super) struct KindUse {
    pub kind: Arc<Kind>,
    /// Number of the type of each slot.
    pub types: Vec<u32>,
    /// Number of occurrences.
    pub count: u32,
}

/// A connected component. Its members are listed in the order of its form.
#[derive(Clone, Debug)]
pub(super) struct Component {
    start: u32,
    len: u32,
    pub group: u32,
    /// Position in the member list of the group.
    place: u32,
    pub presentation: Option<Arc<Presentation>>,
}

/// Components of one class with equal names. They can be exchanged.
#[derive(Clone, Debug)]
pub(super) struct Group {
    pub class: Arc<Class>,
    pub key: (u32, Box<[u64]>),
    pub members: Vec<u32>,
}

/// A typed open network, stored without any dense table.
///
/// Factors are numbered in order of insertion, or in compiled order if the
/// assembly was made from an [`OpenNetwork`]. Every port without a wire has an
/// open leg, whose name stays the same until a wire is attached.
///
/// Factors and wire ends can carry marks. A symmetry has to preserve them. An
/// assembly made by [`Self::glue`] is marked, and stays so until
/// [`Self::forget_marks`] is called.
#[derive(Clone, Debug)]
pub struct Assembly {
    pub(super) boundary: Boundary,
    /// In order of their names, as in the forms of the catalogue.
    pub(super) kinds: Vec<KindUse>,
    by_name: HashMap<String, u32>,
    pub(super) types: Vec<PortType>,
    pub(super) duals: Vec<u32>,

    pub(super) factor_kinds: Vec<u32>,
    /// Number of each factor within its kind.
    identities: Vec<u32>,
    pub(super) starts: Vec<u32>,
    pub(super) owners: Vec<u32>,
    links: Vec<u32>,
    leg_ports: Vec<u32>,
    /// Marks of the factors and wire ends, or nothing if all are zero.
    pub(super) marks: Vec<u64>,
    ends: Vec<u64>,

    /// Catalogue that the numbers below refer to, and its number of each kind.
    catalogue: u64,
    catalogue_kinds: Vec<u32>,
    pub(super) component_of: Vec<u32>,
    pub(super) components: Vec<Component>,
    unused: Vec<u32>,
    changed: BTreeSet<u32>,
    members: Vec<u32>,
    pub(super) groups: Vec<Group>,
    by_key: HashMap<(u32, Box<[u64]>), u32>,
    /// Scratch space for the first port of a factor within its component.
    local: Vec<u32>,
}

fn index(value: usize) -> Result<u32, ComponentError> {
    match u32::try_from(value) {
        Ok(value) if value < OPEN => Ok(value),
        _ => Err(ComponentError::TooLarge),
    }
}

impl Assembly {
    /// Returns an assembly without factors.
    ///
    /// # Errors
    /// Rejects repeated names and invalid slot moves, as [`OpenNetwork::new`].
    pub fn new(kinds: Vec<OpenKind>, boundary: Boundary) -> Result<Self, ComponentError> {
        let empty = OpenNetwork::new(kinds, &[], 0, &[])?;
        Self::from_network(&empty, boundary)
    }

    /// Copies a network. Factor `i` of the assembly is occurrence `i` of the
    /// network, and leg names are kept.
    ///
    /// # Errors
    /// Returns an error if the network has 2³¹ or more ports.
    pub fn from_network(network: &OpenNetwork, boundary: Boundary) -> Result<Self, ComponentError> {
        let shape = network.shape();
        index(shape.ports)?;
        index(shape.occurrences)?;
        let mut result = Self {
            boundary,
            kinds: Vec::new(),
            by_name: HashMap::new(),
            types: Vec::new(),
            duals: Vec::new(),
            factor_kinds: Vec::with_capacity(shape.occurrences),
            identities: Vec::with_capacity(shape.occurrences),
            starts: Vec::with_capacity(shape.occurrences + 1),
            owners: Vec::with_capacity(shape.ports),
            links: Vec::with_capacity(shape.ports),
            leg_ports: network.leg_ports.iter().map(|&port| port as u32).collect(),
            marks: Vec::new(),
            ends: Vec::new(),
            catalogue: 0,
            catalogue_kinds: Vec::new(),
            component_of: Vec::with_capacity(shape.occurrences),
            components: Vec::new(),
            unused: Vec::new(),
            changed: BTreeSet::new(),
            members: Vec::new(),
            groups: Vec::new(),
            by_key: HashMap::new(),
            local: Vec::new(),
        };
        result.starts.push(0);
        for kind in network.kinds.values() {
            result.declare(&Arc::new(Kind::new(kind)))?;
        }
        let layout = &network.network.layout;
        let names: Vec<_> = layout
            .kinds
            .iter()
            .map(|kind| result.by_name[&kind.name])
            .collect();
        for factor in &layout.factors {
            result.push(names[factor.kind]);
        }
        for &label in network.word() {
            result.links.push(match label.checked_sub(shape.ports) {
                Some(leg) => OPEN | leg as u32,
                None => label as u32,
            });
        }
        Ok(result)
    }

    /// Returns the number of a kind and adds it if it is new. Rejects a
    /// different declaration under a known name.
    fn declare(&mut self, kind: &Arc<Kind>) -> Result<u32, ComponentError> {
        let declaration = &kind.declaration;
        if let Some(&known) = self.by_name.get(&declaration.name) {
            if self.kinds[known as usize].kind.declaration == *declaration {
                return Ok(known);
            }
            return Err(OpenError::KindConflict {
                name: declaration.name.clone(),
            }
            .into());
        }
        let slots = declaration.slots.iter();
        let types = slots.map(|slot| self.intern_type(slot)).collect();
        let number = self.kinds.len() as u32;
        self.by_name.insert(declaration.name.clone(), number);
        self.kinds.push(KindUse {
            kind: Arc::clone(kind),
            types,
            count: 0,
        });
        // A new kind has no number in the catalogue yet.
        self.catalogue_kinds.clear();
        Ok(number)
    }

    fn intern_type(&mut self, port_type: &PortType) -> u32 {
        if let Some(known) = self.types.iter().position(|other| other == port_type) {
            return known as u32;
        }
        let number = self.types.len() as u32;
        let dual = port_type.dual();
        self.types.push(port_type.clone());
        self.duals.push(number);
        if dual != *port_type {
            self.types.push(dual);
            self.duals[number as usize] = number + 1;
            self.duals.push(number);
        }
        number
    }

    /// Appends a factor without links. It forms a changed component.
    fn push(&mut self, kind: u32) {
        let occurrence = self.factor_kinds.len() as u32;
        let entry = &mut self.kinds[kind as usize];
        self.identities.push(entry.count);
        entry.count += 1;
        let arity = entry.types.len();
        self.factor_kinds.push(kind);
        self.owners.resize(self.owners.len() + arity, occurrence);
        self.starts.push(self.owners.len() as u32);
        if !self.marks.is_empty() {
            self.marks.push(0);
        }
        let component = self.insert_component(&[occurrence]);
        self.component_of.push(component);
    }

    /// Adds a factor with an open leg at every slot. Returns its number.
    ///
    /// # Errors
    /// Rejects unknown kinds and assemblies with too many ports.
    pub fn add(&mut self, kind: &str) -> Result<usize, ComponentError> {
        let factor = self.factor_kinds.len();
        let Some(&number) = self.by_name.get(kind) else {
            return Err(ComponentError::UnknownKind { name: kind.into() });
        };
        let arity = self.kinds[number as usize].types.len();
        index(self.leg_ports.len() + arity)?;
        index(self.links.len() + arity)?;
        index(factor + 1)?;
        self.push(number);
        for _ in 0..arity {
            let port = self.links.len() as u32;
            self.links.push(OPEN | self.leg_ports.len() as u32);
            self.leg_ports.push(port);
        }
        if !self.ends.is_empty() {
            self.ends.resize(self.links.len(), 0);
        }
        Ok(factor)
    }

    fn port(&self, port: Port) -> Result<u32, ComponentError> {
        let range = port.factor.checked_add(1).and_then(|next| {
            let start = *self.starts.get(port.factor)?;
            Some((start as usize, *self.starts.get(next)? as usize))
        });
        match range {
            Some((start, end)) if port.slot < end - start => Ok((start + port.slot) as u32),
            _ => Err(ComponentError::InvalidPort { port }),
        }
    }

    pub(super) fn port_at(&self, port: u32) -> Port {
        let owner = self.owners[port as usize];
        Port::new(
            owner as usize,
            (port - self.starts[owner as usize]) as usize,
        )
    }

    /// The number of the type of a port.
    pub(super) fn type_of(&self, port: u32) -> u32 {
        let owner = self.owners[port as usize] as usize;
        let slot = port - self.starts[owner];
        self.kinds[self.factor_kinds[owner] as usize].types[slot as usize]
    }

    /// Joins two open ports. Their legs disappear.
    ///
    /// # Errors
    /// Rejects invalid, equal or occupied ports, and types that are not dual.
    pub fn join(&mut self, a: Port, b: Port) -> Result<(), ComponentError> {
        self.attach(a, b).map(|_| ())
    }

    /// Joins two open ports and marks the wire. Symmetries preserve the cut and
    /// the direction of its wires. One name can be used for several wires.
    ///
    /// # Errors
    /// Returns the errors of [`Self::join`].
    pub fn join_marked(&mut self, left: Port, right: Port, cut: Cut) -> Result<(), ComponentError> {
        let [left, right] = self.attach(left, right)?;
        self.ends.resize(self.links.len(), 0);
        self.ends[left as usize] = 2 * u64::from(cut.0) + 1;
        self.ends[right as usize] = 2 * u64::from(cut.0) + 2;
        Ok(())
    }

    fn attach(&mut self, a: Port, b: Port) -> Result<[u32; 2], ComponentError> {
        let ends = [self.port(a)?, self.port(b)?];
        if ends[0] == ends[1] {
            return Err(ComponentError::NotOpen { port: a });
        }
        for (port, end) in [(a, ends[0]), (b, ends[1])] {
            if self.links[end as usize] & OPEN == 0 {
                return Err(ComponentError::NotOpen { port });
            }
        }
        if self.duals[self.type_of(ends[0]) as usize] != self.type_of(ends[1]) {
            return Err(OpenError::WireTypeMismatch { left: a, right: b }.into());
        }
        for (end, mate) in [(ends[0], ends[1]), (ends[1], ends[0])] {
            self.leg_ports[(self.links[end as usize] & !OPEN) as usize] = NONE;
            self.links[end as usize] = mate;
            self.touch(end);
        }
        Ok(ends)
    }

    /// Removes the wire at a port, with its marks. Returns the names of the new
    /// legs at this port and at the other end.
    ///
    /// # Errors
    /// Rejects an invalid port or one with an open leg.
    pub fn cut(&mut self, port: Port) -> Result<[usize; 2], ComponentError> {
        let end = self.port(port)?;
        let mate = self.links[end as usize];
        if mate & OPEN != 0 {
            return Err(ComponentError::NotJoined { port });
        }
        index(self.leg_ports.len() + 2)?;
        let first = self.leg_ports.len();
        for end in [end, mate] {
            self.links[end as usize] = OPEN | self.leg_ports.len() as u32;
            self.leg_ports.push(end);
            if let Some(mark) = self.ends.get_mut(end as usize) {
                *mark = 0;
            }
            self.touch(end);
        }
        Ok([first, first + 1])
    }

    fn touch(&mut self, port: u32) {
        let owner = self.owners[port as usize];
        self.changed.insert(self.component_of[owner as usize]);
    }

    /// Marks a factor. Symmetries preserve marks. Zero removes the mark.
    ///
    /// # Errors
    /// Rejects an invalid factor.
    pub fn mark(&mut self, factor: usize, mark: u64) -> Result<(), ComponentError> {
        let Some(&component) = self.component_of.get(factor) else {
            return Err(ComponentError::InvalidFactor { factor });
        };
        self.marks.resize(self.factor_kinds.len(), 0);
        self.marks[factor] = mark;
        self.changed.insert(component);
        Ok(())
    }

    /// Returns whether any factor or wire carries a mark.
    pub fn is_marked(&self) -> bool {
        self.marks.iter().chain(&self.ends).any(|&mark| mark != 0)
    }

    /// Removes all marks. Factors on different sides of a cut can then be
    /// exchanged, and the symmetry group can grow.
    pub fn forget_marks(&mut self) {
        for (factor, &mark) in self.marks.iter().enumerate() {
            if mark != 0 {
                self.changed.insert(self.component_of[factor]);
            }
        }
        for (port, &mark) in self.ends.iter().enumerate() {
            if mark != 0 {
                let owner = self.owners[port] as usize;
                self.changed.insert(self.component_of[owner]);
            }
        }
        self.marks = Vec::new();
        self.ends = Vec::new();
    }

    /// Joins two networks along pairs of a left and a right leg, and marks every
    /// factor with its side.
    ///
    /// The factors of the left network come first. Leg `j` of the left network
    /// keeps its name. Leg `j` of the right network is renamed to
    /// [`leg_bound`](Self::leg_bound) of the left network plus `j`. A factor
    /// with mark `m` gets `2m + 1` on the left and `2m + 2` on the right, so
    /// earlier cuts stay marked. The boundary is that of the left network.
    ///
    /// # Errors
    /// Rejects missing or repeated legs, types that are not dual, conflicting
    /// kinds and more than 62 nested cuts.
    pub fn glue(
        left: &Self,
        right: &Self,
        pairs: &[(usize, usize)],
    ) -> Result<Self, ComponentError> {
        let mut result = Self::from_parts(left, right)?;
        let names = [0, left.leg_ports.len()];
        for &(a, b) in pairs {
            let mut ends = [0; 2];
            for (side, leg) in [(0, a), (1, b)] {
                let assembly = [left, right][side];
                let name = [Side::Left, Side::Right][side];
                if assembly.leg_port(leg).is_none() {
                    return Err(OpenError::InvalidLeg {
                        side: name,
                        leg,
                        leg_count: assembly.leg_ports.len(),
                    }
                    .into());
                }
                ends[side] = result.leg_ports[names[side] + leg];
                if ends[side] == NONE {
                    return Err(OpenError::ReusedLeg { side: name, leg }.into());
                }
            }
            if result.duals[result.type_of(ends[0]) as usize] != result.type_of(ends[1]) {
                return Err(OpenError::LegTypeMismatch { left: a, right: b }.into());
            }
            result.join(result.port_at(ends[0]), result.port_at(ends[1]))?;
        }
        Ok(result)
    }

    /// Puts two networks side by side with marked factors.
    fn from_parts(left: &Self, right: &Self) -> Result<Self, ComponentError> {
        let mut result = Self::new(Vec::new(), left.boundary)?;
        result.declare_all(
            left.kinds
                .iter()
                .chain(&right.kinds)
                .map(|entry| &entry.kind),
        )?;
        for (assembly, side) in [(left, 1), (right, 2)] {
            result.append(assembly, |mark| mark.checked_mul(2)?.checked_add(side))?;
        }
        Ok(result)
    }

    /// Declares kinds in the order of their names. The assembly must be empty.
    pub(super) fn declare_all<'a>(
        &mut self,
        kinds: impl Iterator<Item = &'a Arc<Kind>>,
    ) -> Result<(), ComponentError> {
        let mut kinds: Vec<_> = kinds.collect();
        kinds.sort_by_key(|kind| &kind.declaration.name);
        for kind in kinds {
            self.declare(kind)?;
        }
        Ok(())
    }

    /// Adds all factors, wires and legs of another network, with new marks for
    /// its factors. Its leg `j` gets the name `leg_bound() + j`.
    pub(super) fn append(
        &mut self,
        other: &Self,
        mark: impl Fn(u64) -> Option<u64>,
    ) -> Result<(), ComponentError> {
        index(self.links.len() + other.links.len())?;
        index(self.leg_ports.len() + other.leg_ports.len())?;
        index(self.factor_kinds.len() + other.factor_kinds.len())?;
        let kinds: Vec<_> = other
            .kinds
            .iter()
            .map(|entry| self.declare(&entry.kind))
            .collect::<Result<_, _>>()?;
        for factor in 0..other.factor_kinds.len() {
            let mark = mark(other.factor_mark(factor)).ok_or(ComponentError::TooManyCuts)?;
            let place = self.factor_kinds.len();
            self.push(kinds[other.factor_kinds[factor] as usize]);
            if mark != 0 {
                self.marks.resize(place + 1, 0);
                self.marks[place] = mark;
            }
        }
        let (ports, legs) = (self.links.len() as u32, self.leg_ports.len() as u32);
        self.links.extend(other.links.iter().map(|&link| {
            if link & OPEN == 0 {
                link + ports
            } else {
                link + legs
            }
        }));
        let shifted = other.leg_ports.iter().map(|&port| match port {
            NONE => NONE,
            port => port + ports,
        });
        self.leg_ports.extend(shifted);
        if !other.ends.is_empty() || !self.ends.is_empty() {
            self.ends.resize(ports as usize, 0);
            self.ends.extend_from_slice(&other.ends);
            self.ends.resize(self.links.len(), 0);
        }
        Ok(())
    }

    /// Returns the number of factors.
    pub fn factor_count(&self) -> usize {
        self.factor_kinds.len()
    }

    /// Returns the number of ports.
    pub fn port_count(&self) -> usize {
        self.links.len()
    }

    /// Returns which moves of the legs are permitted.
    pub fn boundary(&self) -> Boundary {
        self.boundary
    }

    /// Returns the kind of a factor.
    pub fn factor_kind(&self, factor: usize) -> Option<&OpenKind> {
        let &kind = self.factor_kinds.get(factor)?;
        Some(&self.kinds[kind as usize].kind.declaration)
    }

    /// Returns the mark of a factor, or zero.
    pub fn factor_mark(&self, factor: usize) -> u64 {
        self.marks.get(factor).copied().unwrap_or(0)
    }

    /// Returns the port joined to this one, or `None` if it has an open leg.
    ///
    /// # Errors
    /// Rejects an invalid port.
    pub fn mate(&self, port: Port) -> Result<Option<Port>, ComponentError> {
        let link = self.links[self.port(port)? as usize];
        Ok((link & OPEN == 0).then(|| self.port_at(link)))
    }

    /// Returns the names of the open legs with their ports, by increasing name.
    pub fn legs(&self) -> impl Iterator<Item = (usize, Port)> + '_ {
        self.open_legs()
            .map(|(leg, port)| (leg, self.port_at(port)))
    }

    pub(super) fn open_legs(&self) -> impl Iterator<Item = (usize, u32)> + '_ {
        let ports = self.leg_ports.iter().copied().enumerate();
        ports.filter(|&(_, port)| port != NONE)
    }

    /// Returns the port of an open leg.
    pub fn leg_port(&self, leg: usize) -> Option<Port> {
        match self.leg_ports.get(leg) {
            None | Some(&NONE) => None,
            Some(&port) => Some(self.port_at(port)),
        }
    }

    /// Returns a number above every leg name used so far.
    pub fn leg_bound(&self) -> usize {
        self.leg_ports.len()
    }

    pub(super) fn end_mark(&self, port: u32) -> u64 {
        self.ends.get(port as usize).copied().unwrap_or(0)
    }

    /// Replaces the names of all legs by their positions in a list of ports.
    pub(super) fn rename_legs(&mut self, ports: Vec<u32>) {
        for (leg, &port) in ports.iter().enumerate() {
            self.links[port as usize] = OPEN | leg as u32;
            self.touch(port);
        }
        self.leg_ports = ports;
    }

    pub(super) fn set_ends(&mut self, marks: &BTreeMap<usize, u64>) {
        for (&port, &mark) in marks {
            self.ends.resize(self.links.len(), 0);
            self.ends[port] = mark;
            self.touch(port as u32);
        }
    }

    /// The port joined to one without a leg.
    pub(super) fn link(&self, port: u32) -> u32 {
        self.links[port as usize]
    }

    pub(super) fn leg_at(&self, port: u32) -> Option<usize> {
        let link = self.links[port as usize];
        (link & OPEN != 0).then_some((link & !OPEN) as usize)
    }

    /// Builds the same network without marks as an [`OpenNetwork`]. Its input
    /// factor `i` is factor `i`, and its legs are the open legs by increasing
    /// name, which are also returned.
    ///
    /// # Errors
    /// Returns an error only if the kinds are rejected.
    pub fn to_network(&self) -> Result<(OpenNetwork, Vec<usize>), ComponentError> {
        let kinds = self
            .kinds
            .iter()
            .map(|entry| entry.kind.declaration.clone());
        let factors: Vec<_> = self
            .factor_kinds
            .iter()
            .map(|&kind| self.kinds[kind as usize].kind.declaration.name.as_str())
            .collect();
        let mut wires = Vec::new();
        for (port, &link) in self.links.iter().enumerate() {
            if link & OPEN == 0 && port < link as usize {
                wires.push(Wire::Internal(
                    self.port_at(port as u32),
                    self.port_at(link),
                ));
            }
        }
        let mut names = Vec::new();
        for (leg, port) in self.legs() {
            wires.push(Wire::External {
                port,
                label: names.len(),
            });
            names.push(leg);
        }
        let network = OpenNetwork::new(kinds.collect(), &factors, names.len(), &wires)?;
        Ok((network, names))
    }

    /// Finds the canonical form and the symmetries.
    ///
    /// Only components changed since the last analysis are looked up. A
    /// component needs a search only if `catalogue` has not seen its numbering.
    /// `budget` bounds the nodes of each search.
    ///
    /// # Errors
    /// Returns an error if a search exceeds the budget. Components finished
    /// before that are kept, so a call with a larger budget continues.
    pub fn analyse(
        &mut self,
        catalogue: &mut Catalogue,
        budget: usize,
    ) -> Result<Analysis<'_>, ComponentError> {
        if self.catalogue != catalogue.id {
            self.reset();
            self.catalogue = catalogue.id;
        }
        if self.catalogue_kinds.len() != self.kinds.len() {
            let kinds = self.kinds.iter();
            self.catalogue_kinds = kinds
                .map(|entry| catalogue.kinds.intern(&entry.kind))
                .collect();
        }
        self.reconnect();
        while let Some(&component) = self.changed.last() {
            let (form, names) = self.form(component, catalogue);
            let presentation = catalogue.find(form, budget)?;
            self.enlist(component, presentation, names);
            self.changed.remove(&component);
        }
        Ok(Analysis::new(self))
    }

    /// Forgets all numbers from another catalogue.
    fn reset(&mut self) {
        self.catalogue_kinds.clear();
        self.groups.clear();
        self.by_key.clear();
        for (index, component) in self.components.iter_mut().enumerate() {
            if component.len > 0 {
                component.presentation = None;
                self.changed.insert(index as u32);
            }
        }
    }

    pub(super) fn members_of(&self, component: u32) -> &[u32] {
        let component = &self.components[component as usize];
        &self.members[component.start as usize..][..component.len as usize]
    }

    fn insert_component(&mut self, members: &[u32]) -> u32 {
        let component = Component {
            start: self.members.len() as u32,
            len: members.len() as u32,
            group: NONE,
            place: 0,
            presentation: None,
        };
        self.members.extend_from_slice(members);
        let number = match self.unused.pop() {
            Some(number) => {
                self.components[number as usize] = component;
                number
            }
            None => {
                self.components.push(component);
                self.components.len() as u32 - 1
            }
        };
        self.changed.insert(number);
        number
    }

    /// Replaces the changed components by the connected components of their
    /// factors.
    fn reconnect(&mut self) {
        let changed = std::mem::take(&mut self.changed);
        let mut factors = Vec::new();
        for &number in &changed {
            factors.extend_from_slice(self.members_of(number));
            self.remove_from_group(number);
            self.components[number as usize].len = 0;
            self.components[number as usize].presentation = None;
            self.unused.push(number);
        }
        let kept = self.factor_kinds.len() - factors.len();
        if kept == 0 {
            self.components.clear();
            self.unused.clear();
            self.members.clear();
            self.groups.clear();
            self.by_key.clear();
        }
        if self.members.len() > 2 * kept + 16 {
            let mut members = Vec::with_capacity(self.factor_kinds.len());
            for component in &mut self.components {
                let old = component.start as usize..(component.start + component.len) as usize;
                component.start = members.len() as u32;
                members.extend_from_slice(&self.members[old]);
            }
            self.members = members;
        }
        if self.groups.len() > 2 * (self.components.len() - self.unused.len()) + 16 {
            self.drop_empty_groups();
        }
        for &factor in &factors {
            self.component_of[factor as usize] = NONE;
        }
        let mut found = Vec::new();
        for &factor in &factors {
            if self.component_of[factor as usize] != NONE {
                continue;
            }
            let number = self.insert_component(&[]);
            self.component_of[factor as usize] = number;
            found.clear();
            found.push(factor);
            let mut next = 0;
            while let Some(&factor) = found.get(next) {
                next += 1;
                let ports = self.starts[factor as usize]..self.starts[factor as usize + 1];
                for port in ports {
                    let link = self.links[port as usize];
                    if link & OPEN == 0 {
                        let other = self.owners[link as usize];
                        if self.component_of[other as usize] == NONE {
                            self.component_of[other as usize] = number;
                            found.push(other);
                        }
                    }
                }
            }
            self.components[number as usize].start = self.members.len() as u32;
            self.components[number as usize].len = found.len() as u32;
            self.members.extend_from_slice(&found);
        }
    }

    fn drop_empty_groups(&mut self) {
        self.groups.retain(|group| !group.members.is_empty());
        self.by_key.clear();
        for (index, group) in self.groups.iter().enumerate() {
            self.by_key.insert(group.key.clone(), index as u32);
            for &member in &group.members {
                self.components[member as usize].group = index as u32;
            }
        }
    }

    fn remove_from_group(&mut self, number: u32) {
        let Component { group, place, .. } = self.components[number as usize];
        if group == NONE || self.components[number as usize].presentation.is_none() {
            return;
        }
        let members = &mut self.groups[group as usize].members;
        members.swap_remove(place as usize);
        if let Some(&moved) = members.get(place as usize) {
            self.components[moved as usize].place = place;
        }
    }

    fn enlist(&mut self, number: u32, presentation: Arc<Presentation>, names: Box<[u64]>) {
        let key = (presentation.number, names);
        let group = match self.by_key.get(&key) {
            Some(&group) => group,
            None => {
                let group = self.groups.len() as u32;
                self.groups.push(Group {
                    class: Arc::clone(&presentation.class),
                    key: key.clone(),
                    members: Vec::new(),
                });
                self.by_key.insert(key, group);
                group
            }
        };
        let members = &mut self.groups[group as usize].members;
        let component = &mut self.components[number as usize];
        component.group = group;
        component.place = members.len() as u32;
        component.presentation = Some(presentation);
        members.push(number);
    }

    /// Writes a component in its own numbering, with the names that the
    /// numbering leaves out. Sorts its members accordingly.
    fn form(&mut self, number: u32, catalogue: &Catalogue) -> (Form, Box<[u64]>) {
        let Component { start, len, .. } = self.components[number as usize];
        let range = start as usize..(start + len) as usize;
        let mut members = std::mem::take(&mut self.members);
        let mut local = std::mem::take(&mut self.local);
        local.resize(self.factor_kinds.len(), 0);
        let list = &mut members[range];
        let frame = |&factor: &u32| {
            let kind = self.factor_kinds[factor as usize];
            let identity = if self.kinds[kind as usize].kind.is_distinct() {
                u64::from(self.identities[factor as usize]) + 1
            } else {
                0
            };
            let mark = self.marks.get(factor as usize).copied().unwrap_or(0);
            let number = self.catalogue_kinds[kind as usize];
            (catalogue.kinds.rank(number), number, identity, mark)
        };
        list.sort_unstable_by_key(|factor| (frame(factor), *factor));

        let mut names = Vec::new();
        let mut kinds = Vec::with_capacity(list.len());
        let mut frames = Vec::with_capacity(list.len());
        let mut ports = 0u32;
        let mut named = false;
        for (position, group) in list.chunk_by(|a, b| frame(a) == frame(b)).enumerate() {
            let (_, kind, identity, mark) = frame(&group[0]);
            names.extend([identity, mark]);
            named |= identity != 0 || mark != 0;
            for &factor in group {
                kinds.push(kind);
                frames.push(position as u32);
                local[factor as usize] = ports;
                ports += self.starts[factor as usize + 1] - self.starts[factor as usize];
            }
        }
        if !named {
            names.clear();
        }
        let mut word = Vec::with_capacity(ports as usize);
        let mut legs = Vec::new();
        let mut marks = Vec::new();
        for &factor in list.iter() {
            for port in self.starts[factor as usize]..self.starts[factor as usize + 1] {
                let link = self.links[port as usize];
                if link & OPEN == 0 {
                    let owner = self.owners[link as usize] as usize;
                    word.push(local[owner] + link - self.starts[owner]);
                } else {
                    word.push(ports);
                    if self.boundary == Boundary::Pinned {
                        legs.push((link & !OPEN, word.len() - 1));
                    }
                }
                if let Some(&mark) = self.ends.get(port as usize) {
                    marks.push(mark);
                }
            }
        }
        legs.sort_unstable();
        for (rank, &(leg, port)) in legs.iter().enumerate() {
            word[port] = ports + rank as u32;
            names.push(u64::from(leg));
        }
        let mut ends = Vec::new();
        if marks.iter().any(|&mark| mark != 0) {
            let mut distinct = marks.clone();
            distinct.sort_unstable();
            distinct.dedup();
            let rank =
                |mark: &u64| distinct.binary_search(mark).expect("the mark is listed") as u32;
            ends = marks.iter().map(rank).collect();
            names.extend_from_slice(&distinct);
        }
        self.members = members;
        self.local = local;
        let form = Form {
            kinds: kinds.into(),
            frames: frames.into(),
            word: word.into(),
            ends: ends.into(),
        };
        (form, names.into())
    }
}
