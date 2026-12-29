//! Connected components up to isomorphism, kept for reuse.

use std::collections::HashMap;
use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::count::SymbolicOrder;
use super::kinds::{Kind, Kinds};
use super::refine::Graph;
use super::search::{self, Found, Level};
use super::slots::Patterns;
use crate::coset::CosetError;

/// A connected component with its own numbering.
///
/// Occurrences are ordered by frame. Marks and names of legs appear only
/// through their order, so components that differ in names share a form.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Form {
    /// Catalogue number of each occurrence's kind.
    pub kinds: Box<[u32]>,
    /// Occurrences can be exchanged only within one frame.
    pub frames: Box<[u32]>,
    /// Mate port, or the number of ports plus the class of an open leg.
    pub word: Box<[u32]>,
    /// Mark at each port, or nothing if there are none.
    pub ends: Box<[u32]>,
}

impl Form {
    fn graph(&self, kinds: &[Arc<Kind>]) -> Graph {
        let mut starts = Vec::with_capacity(self.kinds.len() + 1);
        let mut owners = Vec::with_capacity(self.word.len());
        starts.push(0);
        for (occurrence, &kind) in self.kinds.iter().enumerate() {
            let arity = kinds[kind as usize].slots.arity();
            owners.resize(owners.len() + arity, occurrence as u32);
            starts.push(owners.len() as u32);
        }
        Graph {
            kinds: self.kinds.to_vec(),
            frames: self.frames.to_vec(),
            starts,
            owners,
            mates: self.word.to_vec(),
            ends: self.ends.to_vec(),
        }
    }
}

/// One isomorphism class of connected components, with its symmetries.
///
/// Isomorphisms use the declared slot moves and exchanges, and preserve marks,
/// distinct factors and the names of pinned legs up to a common renaming.
/// Equality compares canonical forms and kind declarations.
#[derive(Debug)]
pub struct Class {
    pub(super) form: Form,
    /// The kinds in order of occurrences, each with its multiplicity.
    pub(super) kinds: Vec<(Arc<Kind>, usize)>,
    pub(super) starts: Vec<u32>,
    pub(super) levels: Vec<Level>,
    pub(super) symmetries: Vec<Found>,
    leg_levels: usize,
    legs: usize,
    bare: bool,
    swap_negative: bool,
    nodes: usize,
}

impl Class {
    /// Returns the number of factors.
    pub fn occurrences(&self) -> usize {
        self.form.kinds.len()
    }

    /// Returns the number of factor ports.
    pub fn ports(&self) -> usize {
        self.form.word.len()
    }

    /// Returns the number of open legs.
    pub fn legs(&self) -> usize {
        self.legs
    }

    /// Returns whether the component has an open leg.
    pub fn is_open(&self) -> bool {
        self.legs > 0
    }

    /// Returns the canonical mate word. An entry `n + j`, where `n` is the
    /// number of ports, is an open leg. Legs that can be exchanged share `j`.
    pub fn word(&self) -> &[u32] {
        &self.form.word
    }

    /// Returns the number of unsigned symmetries, counting the sign of a move
    /// only through [`Self::has_bare_sign`].
    pub fn order(&self) -> SymbolicOrder {
        orbits(&self.levels)
    }

    /// Returns the number of unsigned symmetries that fix every leg.
    pub fn kernel_order(&self) -> SymbolicOrder {
        orbits(&self.levels[self.leg_levels..])
    }

    /// Returns the order of the group induced on the legs.
    pub fn image_order(&self) -> SymbolicOrder {
        orbits(&self.levels[..self.leg_levels])
    }

    /// Returns whether the negative move that fixes every point is permitted.
    /// The slot group of one of the factors then contains it.
    pub fn has_bare_sign(&self) -> bool {
        self.bare
    }

    /// Returns whether an odd symmetry fixes every leg.
    pub fn has_odd_kernel(&self) -> bool {
        self.bare || self.odd(self.leg_levels).is_some()
    }

    /// Returns whether an odd symmetry exists.
    pub fn has_odd_symmetry(&self) -> bool {
        self.bare || self.odd(0).is_some()
    }

    /// Returns whether an exchange of two copies is odd. This holds if the
    /// number of factors with odd exchanges is odd.
    pub fn exchange_is_odd(&self) -> bool {
        self.swap_negative
    }

    /// Returns the number of nodes visited to find this class.
    pub fn nodes(&self) -> usize {
        self.nodes
    }

    /// The first negative generator that fixes the ports chosen above `level`.
    pub(super) fn odd(&self, level: usize) -> Option<&Found> {
        self.symmetries
            .iter()
            .find(|found| found.negative && found.level as usize >= level)
    }

    pub(super) fn leg_levels(&self) -> usize {
        self.leg_levels
    }

    pub(super) fn slots(&self, occurrence: usize) -> std::ops::Range<usize> {
        self.starts[occurrence] as usize..self.starts[occurrence + 1] as usize
    }

    /// Finds a symmetry with the given images of the ports with open legs.
    /// `images` lists them by increasing port. Returns all port images and the
    /// sign.
    pub(super) fn lift(&self, images: &[(u32, u32)]) -> Option<(Vec<u32>, bool)> {
        let n = self.ports();
        let mut result: Vec<_> = (0..n as u32).collect();
        let mut sources = result.clone();
        let mut negative = false;
        for (index, level) in self.levels[..self.leg_levels].iter().enumerate() {
            let wanted = search::image(images, level.port);
            let point = sources[wanted as usize];
            if point == level.port {
                continue;
            }
            // Breadth-first search for a product taking the base to `point`.
            let generators: Vec<_> = self
                .symmetries
                .iter()
                .filter(|found| found.level as usize >= index)
                .collect();
            let mut reached = HashMap::from([(level.port, (level.port, usize::MAX))]);
            let mut queue = vec![level.port];
            let mut next = 0;
            while !reached.contains_key(&point) {
                let &from = queue.get(next)?;
                next += 1;
                for (name, found) in generators.iter().enumerate() {
                    let to = search::image(&found.ports, from);
                    reached.entry(to).or_insert_with(|| {
                        queue.push(to);
                        (from, name)
                    });
                }
            }
            // Put the word in front of the product found so far.
            let mut at = point;
            while at != level.port {
                let (from, name) = reached[&at];
                let before: Vec<_> = generators[name]
                    .ports
                    .iter()
                    .map(|&(a, b)| (a, result[b as usize]))
                    .collect();
                for (a, b) in before {
                    result[a as usize] = b;
                    sources[b as usize] = a;
                }
                negative ^= generators[name].negative;
                at = from;
            }
        }
        images
            .iter()
            .all(|&(port, image)| result[port as usize] == image)
            .then_some((result, negative))
    }
}

fn orbits(levels: &[Level]) -> SymbolicOrder {
    levels.iter().map(|level| level.orbit as usize).collect()
}

impl Class {
    /// Compares canonical forms by their kind names, frames, wires and marks.
    /// The order is meaningful for components of one network.
    pub(super) fn compare(&self, other: &Self) -> std::cmp::Ordering {
        fn key<'a>(entry: &'a (Arc<Kind>, usize)) -> (&'a str, usize) {
            (&entry.0.declaration.name, entry.1)
        }
        let kinds = self.kinds.iter().map(key);
        kinds
            .cmp(other.kinds.iter().map(key))
            .then_with(|| self.form.frames.cmp(&other.form.frames))
            .then_with(|| self.form.word.cmp(&other.form.word))
            .then_with(|| self.form.ends.cmp(&other.form.ends))
    }
}

impl PartialEq for Class {
    fn eq(&self, other: &Self) -> bool {
        let same_kinds = |a: &(Arc<Kind>, usize), b: &(Arc<Kind>, usize)| {
            a.1 == b.1 && (Arc::ptr_eq(&a.0, &b.0) || a.0.declaration == b.0.declaration)
        };
        std::ptr::eq(self, other)
            || (self.form.word == other.form.word
                && self.form.frames == other.form.frames
                && self.form.ends == other.form.ends
                && self.kinds.len() == other.kinds.len()
                && self
                    .kinds
                    .iter()
                    .zip(&other.kinds)
                    .all(|(a, b)| same_kinds(a, b)))
    }
}

impl Eq for Class {}

/// A component in some numbering, with a move to its class.
#[derive(Debug)]
pub(super) struct Presentation {
    pub class: Arc<Class>,
    /// Number of the class in its catalogue.
    pub number: u32,
    pub occurrences: Box<[u32]>,
    pub ports: Box<[u32]>,
    /// Combined sign of the slot moves, without exchanges.
    pub negative: bool,
}

/// Counts of the work done by a [`Catalogue`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CatalogueStats {
    /// Components whose numbering had been seen before.
    pub reused: usize,
    /// Components that needed a search.
    pub searched: usize,
    /// Nodes visited in all searches.
    pub nodes: usize,
}

/// Canonical forms of connected components, shared by many networks.
///
/// A component is searched only if no earlier one had the same numbering. A
/// result never depends on what the catalogue contains.
pub struct Catalogue {
    /// Tells apart the numbers issued by different catalogues.
    pub(super) id: u64,
    pub(super) kinds: Kinds,
    patterns: Patterns,
    classes: Vec<Arc<Class>>,
    by_form: HashMap<Form, u32>,
    presentations: HashMap<Form, Arc<Presentation>>,
    limit: usize,
    stats: CatalogueStats,
}

impl Default for Catalogue {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for Catalogue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Catalogue")
            .field("classes", &self.classes.len())
            .field("presentations", &self.presentations.len())
            .field("stats", &self.stats)
            .finish_non_exhaustive()
    }
}

impl Catalogue {
    /// Returns an empty catalogue that remembers up to 65,536 numberings.
    pub fn new() -> Self {
        Self::with_limit(1 << 16)
    }

    /// Returns an empty catalogue that remembers up to `limit` numberings of
    /// components. Classes are always remembered.
    pub fn with_limit(limit: usize) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        Self {
            id: NEXT.fetch_add(1, Ordering::Relaxed),
            kinds: Kinds::default(),
            patterns: Patterns::new(),
            classes: Vec::new(),
            by_form: HashMap::new(),
            presentations: HashMap::new(),
            limit,
            stats: CatalogueStats::default(),
        }
    }

    /// Returns the classes in order of discovery.
    pub fn classes(&self) -> &[Arc<Class>] {
        &self.classes
    }

    /// Returns the counts since the catalogue was created.
    pub fn stats(&self) -> CatalogueStats {
        self.stats
    }

    /// Finds the class of a component and a move to its canonical form.
    pub(super) fn find(
        &mut self,
        form: Form,
        budget: usize,
    ) -> Result<Arc<Presentation>, CosetError> {
        if let Some(known) = self.presentations.get(&form) {
            self.stats.reused += 1;
            return Ok(Arc::clone(known));
        }
        let graph = form.graph(self.kinds.list());
        let found = search::label(&graph, self.kinds.list(), &mut self.patterns, budget)?;
        self.stats.searched += 1;
        self.stats.nodes += found.nodes;
        let canonical = Form {
            kinds: form.kinds.clone(),
            frames: form.frames.clone(),
            word: found.word.into(),
            ends: found.ends.into(),
        };
        let number = match self.by_form.get(&canonical) {
            Some(&number) => {
                debug_assert_eq!(
                    self.classes[number as usize].order(),
                    orbits(&found.levels),
                    "isomorphic components have symmetry groups of one order"
                );
                number
            }
            None => {
                let number = u32::try_from(self.classes.len()).expect("too many classes");
                self.classes.push(Arc::new(self.class(
                    canonical.clone(),
                    graph,
                    &found.ports,
                    found.levels,
                    found.symmetries,
                    found.nodes,
                )));
                self.by_form.insert(canonical, number);
                number
            }
        };
        let presentation = Arc::new(Presentation {
            class: Arc::clone(&self.classes[number as usize]),
            number,
            occurrences: found.occurrences.into(),
            ports: found.ports.into(),
            negative: found.negative,
        });
        if self.presentations.len() < self.limit {
            self.presentations.insert(form, Arc::clone(&presentation));
        }
        Ok(presentation)
    }

    /// Moves the symmetries of a component to its canonical form.
    fn class(
        &self,
        form: Form,
        graph: Graph,
        target: &[u32],
        mut levels: Vec<Level>,
        mut symmetries: Vec<Found>,
        nodes: usize,
    ) -> Class {
        let list = self.kinds.list();
        let mut kinds: Vec<(Arc<Kind>, usize)> = Vec::new();
        for group in form.kinds.chunk_by(|a, b| a == b) {
            kinds.push((Arc::clone(&list[group[0] as usize]), group.len()));
        }
        let bare = kinds.iter().any(|(kind, _)| kind.slots.bare());
        let odd = kinds.iter().filter(|(kind, _)| kind.is_odd());
        for level in &mut levels {
            level.port = target[level.port as usize];
        }
        for found in &mut symmetries {
            for (port, image) in &mut found.ports {
                *port = target[*port as usize];
                *image = target[*image as usize];
            }
            found.ports.sort_unstable();
            // With a bare sign both signs occur. Keep the positive move.
            found.negative &= !bare;
        }
        Class {
            leg_levels: levels.iter().take_while(|level| level.leg).count(),
            legs: form
                .word
                .iter()
                .filter(|&&m| m as usize >= form.word.len())
                .count(),
            swap_negative: odd.map(|(_, count)| count).sum::<usize>() % 2 == 1,
            starts: graph.starts,
            form,
            kinds,
            levels,
            symmetries,
            bare,
            nodes,
        }
    }
}
