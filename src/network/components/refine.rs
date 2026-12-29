//! Coloured partitions of the ports of one component, refined in place.
//!
//! A cell is an interval of [`Partition::elements`] and its colour is the start
//! of that interval. Refinement separates ports whose wires lead to different
//! cells, and ports whose factors carry different colours up to a slot move.
//! Every decision uses colours only, so an isomorphism of components carries
//! one refined partition to the other. Undoing a split merges two neighbouring
//! cells. The cost of a refinement is therefore paid only where it acts.

use std::cmp::Ordering;
use std::collections::VecDeque;
use std::sync::Arc;

use super::kinds::Kind;
use super::slots::Patterns;
use crate::coset::CosetError;

/// A component with ports numbered consecutively by occurrence.
#[derive(Debug)]
pub(super) struct Graph {
    /// Catalogue number of the kind of each occurrence.
    pub kinds: Vec<u32>,
    /// Occurrences can be exchanged only within one frame. Frames are
    /// numbered in increasing order along the occurrences.
    pub frames: Vec<u32>,
    /// First port of each occurrence, then the number of ports.
    pub starts: Vec<u32>,
    /// Occurrence of each port.
    pub owners: Vec<u32>,
    /// The joined port, or the number of ports plus the class of an open leg.
    pub mates: Vec<u32>,
    /// Mark at each port, or nothing if there are no marks.
    pub ends: Vec<u32>,
}

impl Graph {
    pub fn ports(&self) -> usize {
        self.mates.len()
    }

    pub fn slots(&self, occurrence: usize) -> std::ops::Range<usize> {
        self.starts[occurrence] as usize..self.starts[occurrence + 1] as usize
    }

    pub fn slot(&self, port: u32) -> u32 {
        port - self.starts[self.owners[port as usize] as usize]
    }
}

/// Compares a trace with the traces of two reference paths as it grows.
///
/// Traces are invariants of a node. A node can only matter if its trace equals
/// that of the first path or does not exceed that of the best path.
pub(super) struct Watch<'a> {
    pub first: Option<&'a [u64]>,
    best: &'a [u64],
    pub order: Ordering,
    pub trace: Vec<u64>,
}

impl<'a> Watch<'a> {
    /// `order` compares the levels above. A reference is `None` if the path
    /// has left it.
    pub fn new(first: Option<&'a [u64]>, best: &'a [u64], order: Ordering) -> Self {
        Self {
            first,
            best,
            order,
            trace: Vec::new(),
        }
    }

    /// Accepts every trace.
    pub fn open() -> Self {
        Self::new(None, &[], Ordering::Less)
    }

    fn push(&mut self, value: u64) -> bool {
        let at = self.trace.len();
        if self
            .first
            .is_some_and(|first| first.get(at) != Some(&value))
        {
            self.first = None;
        }
        if self.order == Ordering::Equal {
            self.order = match self.best.get(at) {
                Some(best) => value.cmp(best),
                None => Ordering::Greater,
            };
        }
        self.trace.push(value);
        self.first.is_some() || self.order != Ordering::Greater
    }

    /// Accounts for references that continue. Returns whether to go on.
    fn finish(&mut self) -> bool {
        let len = self.trace.len();
        if self.first.is_some_and(|first| first.len() != len) {
            self.first = None;
        }
        if self.order == Ordering::Equal && self.best.len() != len {
            self.order = Ordering::Less;
        }
        self.first.is_some() || self.order != Ordering::Greater
    }
}

pub(super) struct Partition<'a> {
    pub graph: &'a Graph,
    pub kinds: &'a [Arc<Kind>],
    pub patterns: &'a mut Patterns,
    budget: usize,
    /// Whether traces record hashes of colours besides the sizes of cells. This
    /// separates more nodes and is not needed for exactness.
    pub hashes: bool,
    /// Ports listed cell by cell.
    pub elements: Vec<u32>,
    position: Vec<u32>,
    /// Colour of each port.
    pub cell: Vec<u32>,
    /// Length of the cell at each start.
    pub length: Vec<u32>,
    /// Colours before the first refinement.
    pub initial: Vec<u32>,
    cells: usize,
    /// Splits in order, as the new start and the cell it came from.
    trail: Vec<(u32, u32)>,
    queue: VecDeque<u32>,
    queued: Vec<bool>,
    // Scratch space.
    members: Vec<u32>,
    touched: Vec<(u32, u64, u32)>,
    owners: Vec<u32>,
    stamps: Vec<u32>,
    clock: u32,
    colours: Vec<u32>,
    labels: Vec<u32>,
    entries: Vec<(u32, u32, u32)>,
    fragments: Vec<(u32, u32)>,
}

impl<'a> Partition<'a> {
    /// Sorts the ports by kind, marks, slot orbit and leg. Open legs come first.
    pub fn new(
        graph: &'a Graph,
        kinds: &'a [Arc<Kind>],
        patterns: &'a mut Patterns,
        budget: usize,
    ) -> Self {
        let n = graph.ports();
        let key = |&port: &u32| {
            let owner = graph.owners[port as usize] as usize;
            let mate = graph.mates[port as usize];
            let slot = graph.slot(port) as usize;
            (
                (mate as usize) < n,
                graph.frames[owner],
                kinds[graph.kinds[owner] as usize].slots.orbit(slot),
                if (mate as usize) < n { 0 } else { mate },
                graph.ends.get(port as usize).copied().unwrap_or(0),
            )
        };
        let mut elements: Vec<_> = (0..n as u32).collect();
        elements.sort_unstable_by_key(key);
        let mut position = vec![0; n];
        let mut cell = vec![0; n];
        let mut length = vec![0; n];
        let mut queue = VecDeque::new();
        let mut queued = vec![false; n];
        let mut start = 0;
        for index in 0..n {
            let port = elements[index];
            if index == 0 || key(&port) != key(&elements[index - 1]) {
                start = index;
                queue.push_back(start as u32);
                queued[start] = true;
            }
            position[port as usize] = index as u32;
            cell[port as usize] = start as u32;
            length[start] += 1;
        }
        Self {
            graph,
            kinds,
            patterns,
            budget,
            hashes: true,
            elements,
            position,
            initial: cell.clone(),
            cell,
            length,
            cells: queue.len(),
            trail: Vec::new(),
            queue,
            queued,
            members: Vec::new(),
            touched: Vec::new(),
            owners: Vec::new(),
            stamps: vec![0; graph.kinds.len()],
            clock: 0,
            colours: Vec::new(),
            labels: Vec::new(),
            entries: Vec::new(),
            fragments: Vec::new(),
        }
    }

    pub fn is_discrete(&self) -> bool {
        self.cells == self.elements.len()
    }

    /// The first cell at or after `start` with more than one port.
    pub fn target(&self, start: u32) -> Option<u32> {
        (start..self.elements.len() as u32).find(|&start| self.length[start as usize] > 1)
    }

    pub fn members(&self, start: u32) -> &[u32] {
        &self.elements[start as usize..][..self.length[start as usize] as usize]
    }

    /// A position in the list of splits.
    pub fn mark(&self) -> usize {
        self.trail.len()
    }

    /// Cells created or shortened since `mark`.
    pub fn changed_since(&self, mark: usize) -> Vec<u32> {
        let mut starts: Vec<_> = self.trail[mark..]
            .iter()
            .flat_map(|&(a, b)| [a, b])
            .collect();
        starts.sort_unstable();
        starts.dedup();
        starts
    }

    /// Merges the cells split since `mark`.
    pub fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let (start, parent) = self.trail.pop().expect("the trail is longer than the mark");
            let len = self.length[start as usize];
            for &port in &self.elements[start as usize..][..len as usize] {
                self.cell[port as usize] = parent;
            }
            self.length[parent as usize] += len;
            self.cells -= 1;
        }
    }

    /// Gives one port of a larger cell a cell of its own and refines.
    ///
    /// Returns whether the watch accepts the result. If not, some splits remain
    /// and the caller has to undo them.
    pub fn individualise(&mut self, port: u32, watch: &mut Watch) -> Result<bool, CosetError> {
        let parent = self.cell[port as usize];
        let last = parent + self.length[parent as usize] - 1;
        self.place(port, last);
        self.cell[port as usize] = last;
        self.length[last as usize] = 1;
        self.length[parent as usize] -= 1;
        self.cells += 1;
        self.trail.push((last, parent));
        self.enqueue(last);
        self.refine(watch)
    }

    fn place(&mut self, port: u32, target: u32) {
        let source = self.position[port as usize];
        let other = self.elements[target as usize];
        self.elements.swap(source as usize, target as usize);
        self.position[port as usize] = target;
        self.position[other as usize] = source;
    }

    fn enqueue(&mut self, start: u32) {
        self.queued[start as usize] = true;
        self.queue.push_back(start);
    }

    /// Splits cells until neither wires nor factors separate any further.
    pub fn refine(&mut self, watch: &mut Watch) -> Result<bool, CosetError> {
        let mut alive = true;
        while let Some(start) = self.queue.pop_front() {
            self.queued[start as usize] = false;
            if alive && !self.is_discrete() {
                alive = self.propagate(start, watch)?;
            }
        }
        Ok(alive && watch.finish())
    }

    /// Uses one cell to split others.
    fn propagate(&mut self, start: u32, watch: &mut Watch) -> Result<bool, CosetError> {
        let n = self.elements.len();
        let mut members = std::mem::take(&mut self.members);
        members.clear();
        members.extend_from_slice(self.members(start));
        let mut alive = watch.push(pair(start, members.len() as u32));

        // Mates of the cell.
        self.touched.clear();
        let mut sum = 0u64;
        for &port in &members {
            let mate = self.graph.mates[port as usize];
            if (mate as usize) < n {
                let cell = self.cell[mate as usize];
                sum = sum.wrapping_add(mix(u64::from(cell)));
                if self.length[cell as usize] > 1 {
                    self.touched.push((cell, 0, mate));
                }
            }
        }
        alive = alive && watch.push(self.digest(sum)) && self.split(watch);

        // Factors with a slot in the cell.
        if alive {
            self.clock += 1;
            self.owners.clear();
            for &port in &members {
                let owner = self.graph.owners[port as usize];
                if self.stamps[owner as usize] != self.clock {
                    self.stamps[owner as usize] = self.clock;
                    self.owners.push(owner);
                }
            }
            let sum = self.arrange_owners()?;
            alive = watch.push(self.digest(sum)) && self.split(watch);
        }
        self.members = members;
        Ok(alive)
    }

    fn digest(&self, sum: u64) -> u64 {
        if self.hashes { sum } else { 0 }
    }

    /// Ranks the listed factors by their arranged colours and lists their ports
    /// for splitting. Returns a hash of all arrangements.
    fn arrange_owners(&mut self) -> Result<u64, CosetError> {
        self.touched.clear();
        self.entries.clear();
        self.colours.clear();
        self.labels.clear();
        for index in 0..self.owners.len() {
            let owner = self.owners[index];
            let slots = self.graph.slots(owner as usize);
            if slots.len() == 1 {
                continue;
            }
            let kind = self.graph.kinds[owner as usize];
            let from = self.colours.len();
            let group = &self.kinds[kind as usize].slots;
            if group.is_symmetric() {
                // The colours determine the orbits, so sorting all of them
                // together gives a complete invariant.
                self.colours.extend_from_slice(&self.cell[slots.clone()]);
                self.colours[from..].sort_unstable();
                self.labels.resize(self.colours.len(), 0);
            } else {
                let colours = &self.cell[slots.clone()];
                let found = group.arrange(kind, colours, self.patterns, self.budget)?;
                self.colours.resize(from + slots.len(), 0);
                for (slot, &target) in found.target.iter().enumerate() {
                    self.colours[from + target as usize] = colours[slot];
                }
                self.labels.extend_from_slice(&found.label);
            }
            self.entries
                .push((from as u32, self.colours.len() as u32, owner));
        }
        let colours = &self.colours;
        let read = |&(from, to, _): &(u32, u32, u32)| &colours[from as usize..to as usize];
        self.entries.sort_unstable_by(|a, b| read(a).cmp(read(b)));
        let mut sum = 0u64;
        let mut rank = 0u64;
        for index in 0..self.entries.len() {
            let entry = self.entries[index];
            if index > 0 && read(&self.entries[index - 1]) != read(&entry) {
                rank += 1;
            }
            let hash = read(&entry)
                .iter()
                .fold(rank, |hash, &colour| mix(hash ^ u64::from(colour)));
            sum = sum.wrapping_add(hash);
            let (from, _, owner) = entry;
            for (slot, port) in self.graph.slots(owner as usize).enumerate() {
                let cell = self.cell[port];
                if self.length[cell as usize] > 1 {
                    let label = self.labels[from as usize + slot];
                    self.touched
                        .push((cell, rank << 32 | u64::from(label), port as u32));
                }
            }
        }
        Ok(sum)
    }

    /// Splits every cell by the keys of its touched ports. Untouched ports come
    /// first, then the keys in increasing order.
    fn split(&mut self, watch: &mut Watch) -> bool {
        let mut touched = std::mem::take(&mut self.touched);
        touched.sort_unstable();
        let mut alive = true;
        for group in touched.chunk_by(|a, b| a.0 == b.0) {
            let start = group[0].0;
            let len = self.length[start as usize];
            let whole = group.len() == len as usize;
            if whole && group[0].1 == group[group.len() - 1].1 {
                continue;
            }
            // Fill the cell from its end, so the largest key comes last.
            self.fragments.clear();
            let mut end = start + len;
            for fragment in group.chunk_by(|a, b| a.1 == b.1).rev() {
                for &(_, _, port) in fragment {
                    end -= 1;
                    self.place(port, end);
                }
                if end > start {
                    for &(_, _, port) in fragment {
                        self.cell[port as usize] = end;
                    }
                    self.length[end as usize] = fragment.len() as u32;
                    self.length[start as usize] -= fragment.len() as u32;
                    self.trail.push((end, start));
                    self.cells += 1;
                    self.fragments.push((end, fragment.len() as u32));
                }
            }
            self.fragments.push((start, self.length[start as usize]));
            self.fragments.reverse();
            for index in 0..self.fragments.len() {
                let (start, len) = self.fragments[index];
                alive = alive && watch.push(pair(start, len));
            }
            // One fragment can be left out if the whole cell was used before.
            let skipped = if self.queued[start as usize] {
                start
            } else {
                let longest = self.fragments.iter().map(|f| f.1).max();
                let first = self.fragments.iter().find(|f| Some(f.1) == longest);
                first.expect("a split cell has fragments").0
            };
            for index in 0..self.fragments.len() {
                let (start, _) = self.fragments[index];
                if start != skipped {
                    self.enqueue(start);
                }
            }
            if !alive {
                break;
            }
        }
        self.touched = touched;
        alive
    }
}

fn pair(a: u32, b: u32) -> u64 {
    u64::from(a) << 32 | u64::from(b)
}

/// A fixed bijection of 64-bit words with good diffusion (SplitMix64).
fn mix(value: u64) -> u64 {
    let mut z = value.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
