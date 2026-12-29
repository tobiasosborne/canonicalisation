//! Canonical labelling and symmetries of one connected component.
//!
//! The search individualises one port at a time and refines. A leaf numbers all
//! ports. Its label is the mate word written in that numbering, with the slots
//! of every factor arranged by a permitted move. Two leaves with equal traces
//! and equal words differ by a symmetry, and all symmetries arise this way.
//!
//! Levels of the first path are finished from the deepest upwards, so the
//! symmetries found at level `i` fix all ports chosen above it. The orbit
//! lengths of the chosen ports multiply to the group order. Ports with open
//! legs are chosen first. The deeper levels then describe the symmetries that
//! fix every leg.

use std::cmp::Ordering;
use std::rc::Rc;
use std::sync::Arc;

use super::kinds::Kind;
use super::refine::{Graph, Partition, Watch};
use super::slots::{Links, Patterns};
use crate::coset::CosetError;

const NONE: u32 = u32::MAX;

/// A symmetry given by the ports that it moves, in increasing order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Found {
    /// The first path above this level is fixed.
    pub level: u32,
    pub ports: Vec<(u32, u32)>,
    pub negative: bool,
}

/// One chosen port on the first path.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Level {
    pub port: u32,
    /// Number of images of the port under symmetries fixing the earlier ones.
    pub orbit: u32,
    /// Whether the port has an open leg.
    pub leg: bool,
}

/// The result of a complete search.
#[derive(Debug)]
pub(super) struct Labelling {
    /// Destination of each occurrence and port.
    pub occurrences: Vec<u32>,
    pub ports: Vec<u32>,
    /// Combined sign of the slot moves. Exchanges are not included.
    pub negative: bool,
    /// Mates and marks after the move.
    pub word: Vec<u32>,
    pub ends: Vec<u32>,
    pub levels: Vec<Level>,
    pub symmetries: Vec<Found>,
    pub nodes: usize,
}

/// Finds the canonical labelling and generators of the symmetry group.
///
/// Every occurrence of the graph needs a port, unless there is just one.
/// `budget` bounds the number of refinements, including the first.
pub(super) fn label(
    graph: &Graph,
    kinds: &[Arc<Kind>],
    patterns: &mut Patterns,
    budget: usize,
) -> Result<Labelling, CosetError> {
    Search::new(Partition::new(graph, kinds, patterns, budget), budget).run()
}

/// A path to a leaf, together with what is needed to recognise its images.
#[derive(Clone, Default)]
struct Path {
    ports: Vec<u32>,
    cells: Vec<u32>,
    traces: Vec<Vec<u64>>,
    /// Cells changed at each level.
    changes: Vec<Vec<u32>>,
    /// Ports in cell order at the leaf. A cell of an earlier level occupies the
    /// same interval as it did there.
    leaf: Vec<u32>,
    /// The mate word of the leaf, followed by the marks.
    word: Vec<u32>,
}

/// A node below the first path whose children are being visited.
struct Frame {
    cell: u32,
    /// Ports of the target cell in increasing order.
    candidates: Vec<u32>,
    next: usize,
    /// Candidates joined by known symmetries that fix the node.
    links: Links,
    /// Number of symmetries already used for `links`.
    applied: usize,
    first: bool,
    order: Ordering,
}

struct Search<'a> {
    partition: Partition<'a>,
    budget: usize,
    nodes: usize,
    /// The level of the first path whose alternatives are being visited.
    level: usize,
    /// The current path. Its leaf and word are unused.
    path: Path,
    /// Length of the trail above each level.
    marks: Vec<usize>,
    /// Orbits of the symmetries found so far.
    orbits: Orbits,
    symmetries: Vec<Found>,
    /// Symmetries that move each port.
    moved_by: Vec<Vec<u32>>,
    /// Number of ports on the current path that each symmetry moves.
    moves_path: Vec<u32>,
    on_path: Vec<bool>,
    // Scratch space for candidate symmetries.
    images: Vec<u32>,
    sources: Vec<u32>,
    seen: Vec<u32>,
    targets: Vec<(u32, u32)>,
    clock: u32,
}

impl<'a> Search<'a> {
    fn new(partition: Partition<'a>, budget: usize) -> Self {
        let ports = partition.graph.ports();
        let occurrences = partition.graph.kinds.len();
        Self {
            partition,
            budget,
            nodes: 0,
            level: 0,
            path: Path::default(),
            marks: Vec::new(),
            orbits: Orbits::new(ports),
            symmetries: Vec::new(),
            moved_by: vec![Vec::new(); ports],
            moves_path: Vec::new(),
            on_path: vec![false; ports],
            images: vec![NONE; ports],
            sources: vec![NONE; ports],
            seen: vec![0; ports],
            targets: vec![(0, 0); occurrences],
            clock: 0,
        }
    }

    fn run(mut self) -> Result<Labelling, CosetError> {
        self.count_node()?;
        self.partition.refine(&mut Watch::open())?;
        let mut from = 0;
        while let Some(cell) = self.partition.target(from) {
            let port = self.partition.members(cell)[0];
            self.descend(port, cell, Watch::open())?;
            from = cell;
        }
        let first = Rc::new(self.leaf()?);
        let mut best = Rc::clone(&first);
        let mut levels = Vec::with_capacity(first.ports.len());
        for level in (0..first.ports.len()).rev() {
            self.level = level;
            self.ascend(level);
            let (cell, port) = (first.cells[level], first.ports[level]);
            let candidates = self.partition.members(cell);
            let size = candidates.len() as u32;
            let other = candidates.iter().copied().find(|&other| other != port);
            self.orbits.start_level();
            self.orbits.visit(port);
            // One image often completes the orbit. Copy a large cell only if
            // there is more to do.
            if let Some(candidate) = other.filter(|&other| self.orbits.visit(other)) {
                self.explore(level, candidate, &first, &mut best)?;
            }
            if self.orbits.size(port) < size {
                self.ascend(level);
                for candidate in self.partition.members(cell).to_vec() {
                    if self.orbits.visit(candidate) {
                        self.explore(level, candidate, &first, &mut best)?;
                    }
                }
            }
            let mate = self.partition.graph.mates[port as usize] as usize;
            levels.push(Level {
                port,
                orbit: self.orbits.size(port),
                leg: mate >= self.partition.graph.ports(),
            });
        }
        levels.reverse();
        let placement = self.place(&best.leaf)?;
        let (word, ends) = best.word.split_at(self.partition.graph.ports());
        Ok(Labelling {
            occurrences: placement.occurrences,
            ports: placement.ports,
            negative: placement.negative,
            word: word.to_vec(),
            ends: ends.to_vec(),
            levels,
            symmetries: self.symmetries,
            nodes: self.nodes,
        })
    }

    fn count_node(&mut self) -> Result<(), CosetError> {
        if self.nodes == self.budget {
            return Err(CosetError::NodeBudgetExceeded {
                node_budget: self.budget,
            });
        }
        self.nodes += 1;
        Ok(())
    }

    /// Individualises a port. Returns the comparison with the two references,
    /// or `None` if the child was rejected and undone.
    fn descend(
        &mut self,
        port: u32,
        cell: u32,
        mut watch: Watch,
    ) -> Result<Option<(bool, Ordering)>, CosetError> {
        self.count_node()?;
        let mark = self.partition.mark();
        if !self.partition.individualise(port, &mut watch)? {
            self.partition.undo(mark);
            return Ok(None);
        }
        self.marks.push(mark);
        self.path.ports.push(port);
        self.on_path[port as usize] = true;
        self.path.cells.push(cell);
        self.path.traces.push(watch.trace);
        self.path.changes.push(self.partition.changed_since(mark));
        for &symmetry in &self.moved_by[port as usize] {
            self.moves_path[symmetry as usize] += 1;
        }
        Ok(Some((watch.first.is_some(), watch.order)))
    }

    /// Returns to the node with `level` chosen ports.
    fn ascend(&mut self, level: usize) {
        while self.path.ports.len() > level {
            let port = self
                .path
                .ports
                .pop()
                .expect("the path is longer than the level");
            self.on_path[port as usize] = false;
            self.path.cells.pop();
            self.path.traces.pop();
            self.path.changes.pop();
            for &symmetry in &self.moved_by[port as usize] {
                self.moves_path[symmetry as usize] -= 1;
            }
        }
        if let Some(&mark) = self.marks.get(level) {
            self.partition.undo(mark);
            self.marks.truncate(level);
        }
    }

    /// Records the current path as a reference. The node must be a leaf.
    fn leaf(&mut self) -> Result<Path, CosetError> {
        let mut path = self.path.clone();
        path.leaf.clone_from(&self.partition.elements);
        path.word = self.word(&path.leaf)?;
        Ok(path)
    }

    /// Visits the subtree of one candidate at a level of the first path.
    ///
    /// Stops at the first image of the first leaf. If there is none, updates
    /// `best` with the least leaf.
    fn explore(
        &mut self,
        level: usize,
        port: u32,
        first: &Rc<Path>,
        best: &mut Rc<Path>,
    ) -> Result<(), CosetError> {
        let mut frames = vec![Frame {
            cell: first.cells[level],
            candidates: vec![port],
            next: 0,
            links: Links::new(1),
            applied: self.symmetries.len(),
            first: true,
            order: Ordering::Equal,
        }];
        while !frames.is_empty() {
            let depth = level + frames.len() - 1;
            self.ascend(depth);
            let frame = frames.last_mut().expect("the stack is not empty");
            let Some(port) = self.next_candidate(frame) else {
                frames.pop();
                continue;
            };
            let cell = frame.cell;
            let reference = Rc::clone(best);
            // Paths are ordered by their traces, and a path that ends comes
            // before one that continues. This makes the order on leaves total,
            // even if traces of different shapes agree by a coincidence.
            let (trace, order) = match reference.traces.get(depth) {
                Some(trace) => (&trace[..], frame.order),
                None => (&[][..], frame.order.then(Ordering::Greater)),
            };
            let watch = Watch::new(
                (frame.first && depth < first.ports.len()).then(|| &first.traces[depth][..]),
                trace,
                order,
            );
            let Some((on_first, order)) = self.descend(port, cell, watch)? else {
                continue;
            };
            if on_first && self.recognise(first, level) {
                return Ok(());
            }
            let discrete = self.partition.is_discrete();
            if order == Ordering::Equal && !Rc::ptr_eq(best, first) {
                let common = self.path.ports.iter().zip(&best.ports);
                let common = common.take_while(|(a, b)| a == b).count();
                if self.recognise(best, common) {
                    frames.truncate(common - level + 1);
                    continue;
                }
            }
            if discrete {
                let better = match order {
                    Ordering::Less => true,
                    Ordering::Greater => false,
                    Ordering::Equal if self.path.ports.len() < best.ports.len() => true,
                    Ordering::Equal => self.word(&self.partition.elements.clone())? < best.word,
                };
                if better {
                    *best = Rc::new(self.leaf()?);
                    // The reference now runs through every open frame.
                    for frame in &mut frames {
                        frame.order = Ordering::Equal;
                    }
                }
                continue;
            }
            let cell = self.partition.target(cell).expect("the node is not a leaf");
            let mut candidates = self.partition.members(cell).to_vec();
            candidates.sort_unstable();
            frames.push(Frame {
                cell,
                links: Links::new(candidates.len()),
                candidates,
                next: 0,
                applied: 0,
                first: on_first,
                order,
            });
        }
        Ok(())
    }

    /// The next candidate that no known symmetry of the node maps to an earlier
    /// one. Earlier candidates have smaller indices, and a set of [`Links`] is
    /// named by its least index.
    fn next_candidate(&mut self, frame: &mut Frame) -> Option<u32> {
        loop {
            let index = frame.next;
            let &port = frame.candidates.get(index)?;
            frame.next += 1;
            if index == 0 {
                return Some(port);
            }
            if frame.applied == 0 {
                for (index, &port) in frame.candidates.iter().enumerate() {
                    for &symmetry in &self.moved_by[port as usize] {
                        if self.moves_path[symmetry as usize] == 0 {
                            let image = image(&self.symmetries[symmetry as usize].ports, port);
                            join(&mut frame.links, &frame.candidates, index, image);
                        }
                    }
                }
            } else {
                for symmetry in frame.applied..self.symmetries.len() {
                    if self.moves_path[symmetry] == 0 {
                        for &(port, image) in &self.symmetries[symmetry].ports {
                            if let Ok(index) = frame.candidates.binary_search(&port) {
                                join(&mut frame.links, &frame.candidates, index, image);
                            }
                        }
                    }
                }
            }
            frame.applied = self.symmetries.len();
            if frame.links.root(index) == index {
                return Some(port);
            }
        }
    }

    /// Looks for a symmetry from the reference to the current path. The two
    /// share their first `common` ports and have equal traces.
    ///
    /// Cells with one port determine images. Every other port is fixed if
    /// possible. A chain of images that does not close is closed up. The result
    /// is only a guess, except at a leaf, and is therefore checked.
    fn recognise(&mut self, reference: &Path, common: usize) -> bool {
        let depth = self.path.ports.len();
        let distance = depth - common;
        if distance > 4 && !distance.is_power_of_two() && !self.partition.is_discrete() {
            return false;
        }
        let mut support = Vec::new();
        for &start in self.path.changes[common..].iter().flatten() {
            if self.partition.length[start as usize] == 1 {
                let source = reference.leaf[start as usize];
                let image = self.partition.elements[start as usize];
                if source != image && self.images[source as usize] == NONE {
                    self.images[source as usize] = image;
                    self.sources[image as usize] = source;
                    support.push(source);
                }
            }
        }
        for index in 0..support.len() {
            let mut start = support[index];
            let end = self.images[start as usize];
            if self.images[end as usize] != NONE {
                continue;
            }
            while self.sources[start as usize] != NONE {
                start = self.sources[start as usize];
            }
            self.images[end as usize] = start;
            self.sources[start as usize] = end;
            support.push(end);
        }
        debug_assert!(!support.is_empty(), "the paths differ in one port");
        support.sort_unstable();
        let sign = self.check(&support);
        if let Some(negative) = sign {
            let ports: Vec<_> = support
                .iter()
                .map(|&port| (port, self.images[port as usize]))
                .collect();
            let name = self.symmetries.len() as u32;
            for &(port, image) in &ports {
                self.orbits.join(port, image);
                self.moved_by[port as usize].push(name);
            }
            let chosen = support.iter().filter(|&&port| self.on_path[port as usize]);
            self.moves_path.push(chosen.count() as u32);
            self.symmetries.push(Found {
                level: self.level as u32,
                ports,
                negative,
            });
        }
        for port in support {
            self.images[port as usize] = NONE;
            self.sources[port as usize] = NONE;
        }
        sign.is_some()
    }

    /// Checks a permutation given by its sorted support and `images`. Returns
    /// its sign if it is a symmetry.
    fn check(&mut self, support: &[u32]) -> Option<bool> {
        let graph = self.partition.graph;
        let n = graph.ports();
        let read = |images: &[u32], port: u32| match images[port as usize] {
            NONE => port,
            image => image,
        };
        for &port in support {
            let image = self.images[port as usize];
            if self.partition.initial[port as usize] != self.partition.initial[image as usize] {
                return None;
            }
            let mate = graph.mates[port as usize];
            let expected = if (mate as usize) < n {
                read(&self.images, mate)
            } else {
                mate
            };
            if graph.mates[image as usize] != expected {
                return None;
            }
        }
        self.clock += 1;
        let clock = self.clock;
        let owner = |port: u32| graph.owners[port as usize];
        let mut negative = false;
        for run in support.chunk_by(|&a, &b| owner(a) == owner(b)) {
            let source = owner(run[0]);
            let target = owner(self.images[run[0] as usize]);
            let slots = graph.slots(source as usize);
            if run
                .iter()
                .any(|&port| owner(self.images[port as usize]) != target)
                || (source != target && run.len() != slots.len())
            {
                return None;
            }
            self.targets[source as usize] = (clock, target);
            let group = &self.partition.kinds[graph.kinds[source as usize] as usize].slots;
            let image = |slot: u32| graph.slot(read(&self.images, slots.start as u32 + slot));
            if !group.is_symmetric() {
                let images: Vec<_> = (0..slots.len() as u32).map(image).collect();
                negative ^= group.sign_of(&images)?;
                continue;
            }
            // Equal initial colours already imply equal orbits.
            for &port in run {
                if !group.swap_is_odd(graph.slot(port) as usize) {
                    continue;
                }
                let start = graph.slot(port);
                let mut slot = start;
                while self.seen[slots.start + slot as usize] != clock {
                    self.seen[slots.start + slot as usize] = clock;
                    slot = image(slot);
                    negative ^= slot != start;
                }
            }
        }
        // Each cycle of even length on odd factors gives a sign.
        for run in support.chunk_by(|&a, &b| owner(a) == owner(b)) {
            let start = owner(run[0]);
            let odd = self.partition.kinds[graph.kinds[start as usize] as usize].is_odd();
            let mut occurrence = start;
            while odd && self.targets[occurrence as usize].0 == clock {
                let next = self.targets[occurrence as usize].1;
                self.targets[occurrence as usize].0 = 0;
                occurrence = next;
                negative ^= occurrence != start;
            }
        }
        Some(negative)
    }

    /// Orders the occurrences and their slots by the colours at a leaf.
    fn place(&mut self, leaf: &[u32]) -> Result<Placement, CosetError> {
        let graph = self.partition.graph;
        let mut colours = vec![0; graph.ports()];
        for (colour, &port) in leaf.iter().enumerate() {
            colours[port as usize] = colour as u32;
        }
        let mut negative = false;
        let mut targets = vec![0; graph.ports()];
        let mut keys = Vec::with_capacity(graph.kinds.len());
        for (occurrence, &kind) in graph.kinds.iter().enumerate() {
            let slots = graph.slots(occurrence);
            let group = &self.partition.kinds[kind as usize].slots;
            let found = group.arrange(
                kind,
                &colours[slots.clone()],
                self.partition.patterns,
                self.budget,
            )?;
            negative ^= found.negative;
            let head = found.target.iter().position(|&target| target == 0);
            let head = head.map_or(0, |slot| colours[slots.start + slot]);
            keys.push((graph.frames[occurrence], head, occurrence as u32));
            targets[slots].copy_from_slice(&found.target);
        }
        // Occurrences in one frame have one arity. Their places are the
        // occurrence numbers of that frame, so all port intervals are kept.
        keys.sort_unstable();
        let mut occurrences = vec![0; keys.len()];
        for (place, &(_, _, occurrence)) in keys.iter().enumerate() {
            occurrences[occurrence as usize] = place as u32;
            let start = graph.starts[place];
            for port in graph.slots(occurrence as usize) {
                targets[port] += start;
            }
        }
        Ok(Placement {
            occurrences,
            ports: targets,
            negative,
        })
    }

    /// The mate word and the marks after the move given by a leaf.
    fn word(&mut self, leaf: &[u32]) -> Result<Vec<u32>, CosetError> {
        let ports = self.place(leaf)?.ports;
        let graph = self.partition.graph;
        let mut word = vec![0; ports.len() + graph.ends.len()];
        for (port, &mate) in graph.mates.iter().enumerate() {
            word[ports[port] as usize] = ports.get(mate as usize).copied().unwrap_or(mate);
        }
        for (port, &mark) in graph.ends.iter().enumerate() {
            word[ports.len() + ports[port] as usize] = mark;
        }
        Ok(word)
    }
}

/// A move of the component to a leaf numbering.
struct Placement {
    occurrences: Vec<u32>,
    ports: Vec<u32>,
    negative: bool,
}

/// The image of a port under a symmetry listed by its moved ports.
pub(super) fn image(ports: &[(u32, u32)], port: u32) -> u32 {
    match ports.binary_search_by_key(&port, |pair| pair.0) {
        Ok(index) => ports[index].1,
        Err(_) => port,
    }
}

fn join(links: &mut Links, candidates: &[u32], index: usize, image: u32) {
    // A symmetry that fixes a node preserves its target cell.
    let other = candidates
        .binary_search(&image)
        .expect("symmetries of a node preserve its cells");
    links.join(index, other);
}

/// Orbits of ports with their sizes and a flag for orbits already visited.
struct Orbits {
    parents: Vec<u32>,
    sizes: Vec<u32>,
    visited: Vec<u32>,
    level: u32,
}

impl Orbits {
    fn new(len: usize) -> Self {
        Self {
            parents: (0..len as u32).collect(),
            sizes: vec![1; len],
            visited: vec![0; len],
            level: 0,
        }
    }

    fn root(&mut self, mut point: u32) -> u32 {
        while self.parents[point as usize] != point {
            let next = self.parents[self.parents[point as usize] as usize];
            self.parents[point as usize] = next;
            point = next;
        }
        point
    }

    fn size(&mut self, point: u32) -> u32 {
        let root = self.root(point);
        self.sizes[root as usize]
    }

    fn start_level(&mut self) {
        self.level += 1;
    }

    /// Marks an orbit. Returns whether it is new at this level.
    fn visit(&mut self, point: u32) -> bool {
        let root = self.root(point) as usize;
        let new = self.visited[root] != self.level;
        self.visited[root] = self.level;
        new
    }

    fn join(&mut self, a: u32, b: u32) {
        let (a, b) = (self.root(a), self.root(b));
        if a == b {
            return;
        }
        let (large, small) = if self.sizes[a as usize] < self.sizes[b as usize] {
            (b as usize, a as usize)
        } else {
            (a as usize, b as usize)
        };
        self.parents[small] = large as u32;
        self.sizes[large] += self.sizes[small];
        self.visited[large] = self.visited[large].max(self.visited[small]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::network::open::{OpenKind, PortType};
    use crate::network::{Exchange, SlotGenerator};

    /// Numbers the vertices and slots of a graph at random.
    fn scrambled(vertices: usize, edges: &[(usize, usize)], seed: &mut u64) -> Graph {
        let mut below = |bound: usize| {
            *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            ((*seed >> 33) % bound as u64) as usize
        };
        let degree = 2 * edges.len() / vertices;
        let mut slots: Vec<Vec<u32>> = vec![(0..degree as u32).collect(); vertices];
        let mut names: Vec<_> = (0..vertices).collect();
        for last in (1..vertices).rev() {
            names.swap(last, below(last + 1));
        }
        let mut mates = vec![0; 2 * edges.len()];
        let mut port = |vertex: usize| {
            let free = &mut slots[names[vertex]];
            let slot = free.swap_remove(below(free.len()));
            (names[vertex] * degree) as u32 + slot
        };
        for &(a, b) in edges {
            let (a, b) = (port(a), port(b));
            mates[a as usize] = b;
            mates[b as usize] = a;
        }
        Graph {
            kinds: vec![0; vertices],
            frames: vec![0; vertices],
            starts: (0..=vertices).map(|v| (v * degree) as u32).collect(),
            owners: (0..mates.len())
                .map(|port| (port / degree) as u32)
                .collect(),
            mates,
            ends: Vec::new(),
        }
    }

    /// Without hashes many different leaves have equal traces. Their words then
    /// decide, and the result still must not depend on the numbering.
    #[test]
    fn exactness_does_not_rest_on_hashes() {
        let mut seed = 0x5eed_0508;
        let swaps = vec![vec![1, 0, 2, 3], vec![0, 2, 1, 3], vec![0, 1, 3, 2]];
        // The second kind allows only rotations of its slots.
        for generators in [swaps, vec![vec![1, 2, 3, 0]]] {
            let kind = Kind::new(&OpenKind {
                name: "v".into(),
                slots: vec![PortType::self_dual("x"); 4],
                slot_generators: generators
                    .into_iter()
                    .map(|pushforward| SlotGenerator {
                        pushforward,
                        negative: false,
                    })
                    .collect(),
                exchange: Exchange::Exchangeable { negative: false },
            });
            let kinds = [Arc::new(kind)];
            for vertices in 5..=9 {
                let ring = (0..vertices).map(|v| (v, (v + 1) % vertices));
                let chords = (0..vertices).map(|v| (v, (v * v + 2) % vertices));
                let mut degrees = vec![2; vertices];
                let mut edges: Vec<_> = ring.collect();
                // Pair the vertices that still need lines.
                for (a, b) in chords.chain((0..vertices).flat_map(|a| (0..a).map(move |b| (a, b))))
                {
                    if a != b && degrees[a] < 4 && degrees[b] < 4 {
                        edges.push((a, b));
                        degrees[a] += 1;
                        degrees[b] += 1;
                    }
                }
                if edges.len() != 2 * vertices {
                    continue;
                }
                for hashes in [true, false] {
                    let mut known: Option<(Vec<u32>, u64)> = None;
                    for _ in 0..12 {
                        let mut graph = scrambled(vertices, &edges, &mut seed);
                        if kinds[0].slots.order_factors() == [4] {
                            // Slot order matters here, so keep it.
                            graph = rotated(&edges, vertices, &mut seed);
                        }
                        let mut patterns = Patterns::new();
                        let mut partition = Partition::new(&graph, &kinds, &mut patterns, 1_000);
                        partition.hashes = hashes;
                        let found = Search::new(partition, 1_000_000).run().unwrap();
                        let order = found.levels.iter().map(|l| u64::from(l.orbit)).product();
                        let result = (found.word, order);
                        assert!(known.as_ref().is_none_or(|known| *known == result));
                        known = Some(result);
                    }
                }
            }
        }
    }

    /// Numbers the vertices at random and rotates their slots.
    fn rotated(edges: &[(usize, usize)], vertices: usize, seed: &mut u64) -> Graph {
        let mut graph = scrambled(vertices, edges, &mut 1);
        let mut below = |bound: usize| {
            *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            ((*seed >> 33) % bound as u64) as usize
        };
        let mut names: Vec<_> = (0..vertices).collect();
        for last in (1..vertices).rev() {
            names.swap(last, below(last + 1));
        }
        let turns: Vec<_> = (0..vertices).map(|_| below(4)).collect();
        let image = |port: u32| {
            let (vertex, slot) = (port as usize / 4, port as usize % 4);
            (4 * names[vertex] + (slot + turns[vertex]) % 4) as u32
        };
        let old = graph.mates.clone();
        for (port, &mate) in old.iter().enumerate() {
            graph.mates[image(port as u32) as usize] = image(mate);
        }
        graph
    }
}
