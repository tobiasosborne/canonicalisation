//! Depth-first search for the least word modulo the symmetries found so far.
//!
//! A node `(d, t)` stands for the transports `t J_d`, where `J_d` fixes the
//! first `d` base points. The base follows the incumbent word: first output
//! position 0, then the label there, then position 1, and so on. A greedy
//! descent fixes an incumbent. The levels are then settled from the deepest
//! one outwards. Every alternative child is excluded by its lower bound, by a
//! symmetry of the input that maps it to a settled child, or by its own search.
//! A better word replaces the incumbent and the affected levels start again.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;

use super::chain::{Chain, Images, identity, inverse, then, then_inverse};
use super::{CosetError, SearchStats};

type Word = Rc<[u32]>;

/// The orbits of a residual group on positions and labels.
struct Residual {
    /// The least point in the orbit of each point.
    minima: Vec<u32>,
    moved: Vec<bool>,
    /// Output positions below this index have fixed sources and, except
    /// possibly for the last one, fixed labels. Bounds there are attained.
    exact: usize,
}

/// A nontrivial level used by the search.
struct Stage {
    /// Index of the base point in the chain's order.
    at: usize,
    /// Twice the position, plus one if the base point is the label there.
    layer: usize,
}

/// The incumbent's coset at one depth.
#[derive(Clone)]
struct Vertex {
    transport: Rc<Images>,
    word: Word,
}

/// How a subtree excludes every word below the incumbent.
#[derive(Debug)]
pub(super) enum Proof {
    /// The residual group fixes the image, which is above the incumbent.
    Leaf,
    /// The same image occurred at an earlier vertex on this depth.
    Reuse(usize),
    /// Children by orbit entry, and symmetries that cover further entries.
    Split(Split),
}

#[derive(Debug, Default)]
pub(super) struct Split {
    pub(super) children: Vec<(usize, usize)>,
    pub(super) edges: Vec<(usize, usize)>,
}

enum Outcome {
    /// Every word is above the incumbent. The index refers to the proof.
    Worse(usize),
    /// A transport to the incumbent word. It yields a symmetry of the input.
    Equal(Images),
    /// A smaller word occurs below the last vertex. Vertices run upwards.
    Better(Vec<Vertex>),
}

enum Bound {
    Above,
    Open,
    /// The coset is certain to contain a smaller word.
    Below,
}

pub(super) struct Search {
    pub(super) chain: Chain,
    input: Word,
    stages: Vec<Stage>,
    residuals: Vec<Residual>,
    pub(super) best: Vec<u32>,
    path: Vec<Vertex>,
    /// Lengths of the symmetry orbits along the incumbent's path.
    pub(super) fixed_lengths: Vec<usize>,
    /// Symmetries of the input word.
    pub(super) fixers: Vec<Images>,
    pub(super) proofs: Vec<Proof>,
    /// Excluded children that needed a search, for each level on the path.
    settled: Vec<Vec<(usize, usize)>>,
    known: HashMap<(usize, Word), usize>,
    known_log: Vec<(usize, Word)>,
    pub(super) stats: SearchStats,
    budget: usize,
    // Scratch space for the least label at each position orbit.
    least: Vec<u32>,
}

impl Search {
    pub(super) fn new(input: &[usize], chain: Chain, budget: usize) -> Self {
        let input: Word = input.iter().map(|&label| label as u32).collect();
        let root = Vertex {
            transport: Rc::new(identity(chain.degree())),
            word: Rc::clone(&input),
        };
        let mut search = Self {
            stages: Vec::new(),
            residuals: Vec::new(),
            best: input.to_vec(),
            path: vec![root],
            fixed_lengths: Vec::new(),
            fixers: Vec::new(),
            proofs: Vec::new(),
            settled: Vec::new(),
            known: HashMap::new(),
            known_log: Vec::new(),
            stats: SearchStats::default(),
            budget,
            least: vec![u32::MAX; input.len()],
            chain,
            input,
        };
        search.residuals.push(search.residual(0));
        search
    }

    /// The depth at which the residual group fixes the incumbent word.
    fn leaf(&self) -> usize {
        self.path.len() - 1
    }

    /// The incumbent transport.
    pub(super) fn transport(&self) -> &Images {
        &self.path[self.leaf()].transport
    }

    pub(super) fn run(&mut self) -> Result<(), CosetError> {
        self.visit()?;
        self.descend()?;
        self.settle()
    }

    /// Repeats the search on a chain whose base already follows the minimum.
    ///
    /// `transport` is a known route to the least word, so this pass visits
    /// just the vertices needed to exclude everything else.
    pub(super) fn retrace(
        &mut self,
        best: &[u32],
        transport: &[u32],
        fixers: Vec<Images>,
    ) -> Result<(), CosetError> {
        self.best = best.to_vec();
        self.fixers = fixers;
        self.visit()?;
        let back = inverse(transport);
        while !self.fixes(self.leaf(), &self.path[self.leaf()].word) {
            let depth = self.leaf();
            assert!(self.ensure_stage(depth), "an unfixed word has a next level");
            let vertex = self.path[depth].clone();
            // The incumbent lies in t J_d. Its base preimage selects a child.
            let base = self.base(depth);
            let point = vertex.transport[back[base as usize] as usize];
            let entry = self
                .orbit(depth)
                .position(point)
                .expect("the transport lies in this coset");
            self.visit()?;
            let child = self.child(&vertex, depth, entry);
            self.stats.expanded += 1;
            self.path.push(child);
        }
        self.finish_descent();
        self.settle()
    }

    fn visit(&mut self) -> Result<(), CosetError> {
        if self.stats.visited == self.budget {
            return Err(CosetError::NodeBudgetExceeded {
                node_budget: self.budget,
            });
        }
        self.stats.visited += 1;
        Ok(())
    }

    fn base(&self, depth: usize) -> u32 {
        self.chain.order[self.stages[depth].at]
    }

    fn orbit(&self, depth: usize) -> &super::chain::Orbit {
        self.chain.orbits[self.stages[depth].at]
            .as_ref()
            .expect("a stage has a nontrivial orbit")
    }

    /// The first index in the base order available at a depth.
    fn start(&self, depth: usize) -> usize {
        depth.checked_sub(1).map_or(0, |d| self.stages[d].at + 1)
    }

    fn residual(&self, depth: usize) -> Residual {
        let point_count = self.chain.degree() - 2;
        let mut roots: Vec<u32> = (0..point_count as u32).collect();
        let mut moved = vec![false; point_count];
        for images in self.chain.residual(self.start(depth)) {
            for (point, &image) in images[..point_count].iter().enumerate() {
                if image != point as u32 {
                    moved[point] = true;
                    join(&mut roots, point as u32, image);
                }
            }
        }
        // A root is the least point of its orbit, so one pass flattens them.
        for point in 0..point_count {
            roots[point] = roots[roots[point] as usize];
        }
        Residual {
            minima: roots,
            moved,
            exact: 0,
        }
    }

    /// Makes the residual group and its bounds available at this depth.
    /// Returns false if it fixes all positions and the incumbent's labels.
    fn ensure_stage(&mut self, depth: usize) -> bool {
        if depth < self.stages.len() {
            return true;
        }
        if self.residuals[depth].exact == self.best.len() {
            return false;
        }
        let word = std::mem::take(&mut self.best);
        let found = self.next_stage(depth, &word);
        self.best = word;
        found
    }

    /// Chooses the next base point that the residual group moves, following
    /// the positions and labels of `word`. Points it fixes need no level.
    fn next_stage(&mut self, depth: usize, word: &[u32]) -> bool {
        let n = word.len();
        let mut at = self.start(depth);
        let first = depth.checked_sub(1).map_or(0, |d| self.stages[d].layer + 1);
        for layer in first..2 * n {
            let position = layer / 2;
            let residual = &self.residuals[depth];
            let point = if layer % 2 == 0 {
                position as u32
            } else {
                residual.minima[n + word[position] as usize]
            };
            let moved = residual.moved[point as usize];
            if self.chain.rank(point) < at {
                // A repeated label was already fixed.
                continue;
            }
            self.chain.promote(at, point);
            if moved {
                self.residuals[depth].exact = layer.div_ceil(2);
                self.stages.push(Stage { at, layer });
                let next = self.residual(depth + 1);
                self.residuals.push(next);
                return true;
            }
            at += 1;
        }
        self.residuals[depth].exact = n;
        false
    }

    /// Follows least bounds from the last vertex until its image is fixed.
    fn descend(&mut self) -> Result<(), CosetError> {
        loop {
            let depth = self.leaf();
            let vertex = self.path[depth].clone();
            if self.fixes(depth, &vertex.word) {
                self.best = vertex.word.to_vec();
                self.finish_descent();
                return Ok(());
            }
            assert!(
                self.next_stage(depth, &vertex.word),
                "an unfixed word has a next level"
            );
            self.stats.expanded += 1;
            let Stage { layer, .. } = self.stages[depth];
            let n = self.input.len();
            let position = layer / 2;
            let entry = if layer % 2 == 1 {
                self.visit()?;
                let label = n as u32 + vertex.word[position];
                self.orbit(depth)
                    .position(label)
                    .expect("the base is the least label in this orbit")
            } else {
                // Compare the attained labels first. Only ties need a word.
                let labels: Vec<_> = (0..self.orbit(depth).len())
                    .map(|entry| self.attained(&vertex.word, depth, entry))
                    .collect();
                let least = labels.iter().min().copied();
                let mut best: Option<(Vec<u32>, u32, usize)> = None;
                for (entry, _) in labels
                    .iter()
                    .enumerate()
                    .filter(|&(_, &label)| Some(label) == least)
                {
                    self.visit()?;
                    let word = self.child_word(&vertex.word, depth, entry);
                    let bound = self.bound(depth + 1, &word);
                    let candidate = (bound, self.orbit(depth).points[entry], entry);
                    if best.as_ref().is_none_or(|best| candidate < *best) {
                        self.stats.pruned += usize::from(best.is_some());
                        best = Some(candidate);
                    } else {
                        self.stats.pruned += 1;
                    }
                }
                best.expect("an orbit contains its base point").2
            };
            let child = self.child(&vertex, depth, entry);
            self.path.push(child);
        }
    }

    /// Records the incumbent leaf and the residual symmetries there.
    fn finish_descent(&mut self) {
        self.stats.leaves += 1;
        let leaf = self.leaf();
        let transport = Rc::clone(&self.path[leaf].transport);
        let back = inverse(&transport);
        let start = self.start(leaf);
        for index in 0..self.chain.strong.len() {
            let strong = &self.chain.strong[index];
            if strong.depth >= start {
                let fixer = then(&then(&transport, &strong.images), &back);
                self.retain(fixer);
            }
        }
        self.fixed_lengths = vec![1; leaf];
        self.settled = (0..leaf).map(|_| Vec::new()).collect();
        self.proofs.clear();
        self.known.clear();
        self.known_log.clear();
    }

    fn retain(&mut self, fixer: Images) {
        if !self.fixers.contains(&fixer) {
            self.fixers.push(fixer);
        }
    }

    fn settle(&mut self) -> Result<(), CosetError> {
        let mut depth = self.leaf();
        while let Some(level) = depth.checked_sub(1) {
            if let Some(mut better) = self.settle_level(level)? {
                self.path.truncate(level + 1);
                while let Some(vertex) = better.pop() {
                    self.path.push(vertex);
                }
                let depth = self.leaf();
                self.stages.truncate(depth);
                self.residuals.truncate(depth + 1);
                self.descend()?;
            } else {
                depth = level;
                continue;
            }
            depth = self.leaf();
        }
        Ok(())
    }

    /// Excludes every child other than the incumbent's at one level of the path.
    fn settle_level(&mut self, depth: usize) -> Result<Option<Vec<Vertex>>, CosetError> {
        let vertex = self.path[depth].clone();
        let back = inverse(&vertex.transport);
        let active = self.active(depth, &back);
        let mut classes = self.classes(depth, &vertex.transport, &back, &active);
        let chosen = self.chosen(depth);

        if self.stages[depth].layer % 2 == 0 {
            let mut done = vec![false; self.orbit(depth).len()];
            for entry in 0..self.orbit(depth).len() {
                let class = root(&mut classes, entry as u32) as usize;
                if class == root(&mut classes, chosen as u32) as usize || done[class] {
                    continue;
                }
                let Some(child) = self.open_child(&vertex, depth, entry)? else {
                    done[class] = true;
                    continue;
                };
                let (child, below) = child;
                let outcome = if below {
                    Outcome::Better(vec![child])
                } else {
                    self.probe(depth + 1, child)?
                };
                match outcome {
                    Outcome::Worse(proof) => {
                        done[class] = true;
                        self.settled[depth].push((entry, proof));
                    }
                    Outcome::Equal(fixer) => {
                        for (from, &point) in self.orbit(depth).points.iter().enumerate() {
                            let image =
                                vertex.transport[fixer[back[point as usize] as usize] as usize];
                            let to = self
                                .orbit(depth)
                                .position(image)
                                .expect("the symmetry preserves this coset");
                            let (a, b) = (
                                root(&mut classes, from as u32) as usize,
                                root(&mut classes, to as u32) as usize,
                            );
                            let finished = done[a] || done[b];
                            join(&mut classes, from as u32, to as u32);
                            done[a.min(b)] = finished;
                        }
                        self.retain(fixer);
                    }
                    Outcome::Better(vertices) => return Ok(Some(vertices)),
                }
            }
        }
        let class = root(&mut classes, chosen as u32);
        self.fixed_lengths[depth] = (0..self.orbit(depth).len())
            .filter(|&entry| root(&mut classes, entry as u32) == class)
            .count();
        Ok(None)
    }

    /// Searches below a vertex that is not on the incumbent's path.
    fn probe(&mut self, depth: usize, vertex: Vertex) -> Result<Outcome, CosetError> {
        if let Some(known) = self
            .path
            .get(depth)
            .filter(|known| known.word == vertex.word)
        {
            self.stats.reused += 1;
            return Ok(Outcome::Equal(then_inverse(
                &vertex.transport,
                &known.transport,
            )));
        }
        if let Some(&proof) = self.known.get(&(depth, Rc::clone(&vertex.word))) {
            self.stats.reused += 1;
            self.proofs.push(Proof::Reuse(proof));
            return Ok(Outcome::Worse(self.proofs.len() - 1));
        }
        if self.fixes(depth, &vertex.word) {
            let order = vertex.word[..].cmp(&self.best);
            if order == Ordering::Less {
                // It becomes the incumbent and is counted there.
                return Ok(Outcome::Better(vec![vertex]));
            }
            self.stats.leaves += 1;
            return Ok(if order == Ordering::Equal {
                Outcome::Equal(then_inverse(&vertex.transport, self.transport()))
            } else {
                self.exclude(depth, vertex.word, Proof::Leaf)
            });
        }

        self.stats.expanded += 1;
        assert!(
            self.ensure_stage(depth),
            "a word with no movable entry is a leaf"
        );
        let mark = (self.known_log.len(), self.proofs.len());
        let mut split = Split::default();
        if self.stages[depth].layer % 2 == 1 {
            // The residual group fixes this position, so a single child gives
            // it the incumbent's label. All others exceed it there.
            let position = self.stages[depth].layer / 2;
            let label = self.input.len() as u32 + vertex.word[position];
            let entry = self
                .orbit(depth)
                .position(label)
                .expect("an open vertex can attain the incumbent's label");
            if let Some((child, below)) = self.open_child(&vertex, depth, entry)? {
                let outcome = if below {
                    Outcome::Better(vec![child])
                } else {
                    self.probe(depth + 1, child)?
                };
                match outcome {
                    Outcome::Worse(proof) => split.children.push((entry, proof)),
                    other => return Ok(self.abandon(mark, vertex, other)),
                }
            }
        } else {
            let back = inverse(&vertex.transport);
            let active = self.active(depth, &back);
            let mut classes = self.classes(depth, &vertex.transport, &back, &active);
            let mut open = Vec::new();
            for entry in 0..self.orbit(depth).len() {
                if root(&mut classes, entry as u32) as usize != entry {
                    continue;
                }
                match self.open_child(&vertex, depth, entry)? {
                    Some((child, true)) => {
                        return Ok(self.abandon(mark, vertex, Outcome::Better(vec![child])));
                    }
                    Some((child, false)) => {
                        let bound = self.bound(depth + 1, &child.word);
                        open.push((bound, entry, child));
                    }
                    None => {}
                }
            }
            open.sort_unstable_by(|a, b| (&a.0, a.1).cmp(&(&b.0, b.1)));
            for (_, entry, child) in open {
                match self.probe(depth + 1, child)? {
                    Outcome::Worse(proof) => split.children.push((entry, proof)),
                    other => return Ok(self.abandon(mark, vertex, other)),
                }
            }
            split.edges = self.cover(depth, &vertex.transport, &back, &active, &split.children);
        }
        Ok(self.exclude(depth, vertex.word, Proof::Split(split)))
    }

    fn exclude(&mut self, depth: usize, word: Word, proof: Proof) -> Outcome {
        let index = self.proofs.len();
        self.proofs.push(proof);
        self.known.insert((depth, Rc::clone(&word)), index);
        self.known_log.push((depth, word));
        Outcome::Worse(index)
    }

    /// Forgets subtrees finished below a vertex that will not be excluded.
    fn abandon(&mut self, mark: (usize, usize), vertex: Vertex, outcome: Outcome) -> Outcome {
        for key in self.known_log.drain(mark.0..) {
            self.known.remove(&key);
        }
        self.proofs.truncate(mark.1);
        match outcome {
            Outcome::Better(mut vertices) => {
                vertices.push(vertex);
                Outcome::Better(vertices)
            }
            other => other,
        }
    }

    /// Builds a child unless its lower bound exceeds the incumbent. The flag
    /// is set if a smaller word is certain to occur below it.
    fn open_child(
        &mut self,
        vertex: &Vertex,
        depth: usize,
        entry: usize,
    ) -> Result<Option<(Vertex, bool)>, CosetError> {
        self.visit()?;
        let Stage { layer, .. } = self.stages[depth];
        // At a position level the child has a definite least label there.
        if layer % 2 == 0 && self.attained(&vertex.word, depth, entry) > self.best[layer / 2] {
            self.stats.pruned += 1;
            return Ok(None);
        }
        self.ensure_stage(depth + 1);
        let word = self.child_word(&vertex.word, depth, entry);
        let below = match self.compare(depth + 1, &word) {
            Bound::Above => {
                self.stats.pruned += 1;
                return Ok(None);
            }
            Bound::Open => false,
            Bound::Below => true,
        };
        let child = Vertex {
            transport: Rc::new(then(&vertex.transport, self.orbit(depth).inverse(entry))),
            word,
        };
        Ok(Some((child, below)))
    }

    fn child(&self, vertex: &Vertex, depth: usize, entry: usize) -> Vertex {
        Vertex {
            transport: Rc::new(then(&vertex.transport, self.orbit(depth).inverse(entry))),
            word: self.child_word(&vertex.word, depth, entry),
        }
    }

    fn child_word(&self, word: &[u32], depth: usize, entry: usize) -> Word {
        let step = self.orbit(depth).inverse(entry);
        let n = word.len();
        let mut result = vec![0; n];
        for (source, &label) in word.iter().enumerate() {
            result[step[source] as usize] = step[n + label as usize] - n as u32;
        }
        result.into()
    }

    /// The least label a child at a position level can give that position.
    fn attained(&self, word: &[u32], depth: usize, entry: usize) -> u32 {
        let n = word.len();
        let orbit = self.orbit(depth);
        let label = word[orbit.points[entry] as usize] as usize;
        let image = orbit.inverse(entry)[n + label];
        self.residuals[depth + 1].minima[image as usize] - n as u32
    }

    /// Fills the least label available to each position orbit.
    fn fill_least(&mut self, depth: usize, word: &[u32]) {
        let minima = &self.residuals[depth].minima;
        let n = word.len();
        self.least.fill(u32::MAX);
        for (position, &label) in word.iter().enumerate() {
            let least = &mut self.least[minima[position] as usize];
            *least = (*least).min(minima[n + label as usize] - n as u32);
        }
    }

    fn bound(&mut self, depth: usize, word: &[u32]) -> Vec<u32> {
        self.fill_least(depth, word);
        self.residuals[depth].minima[..word.len()]
            .iter()
            .map(|&orbit| self.least[orbit as usize])
            .collect()
    }

    fn compare(&mut self, depth: usize, word: &[u32]) -> Bound {
        self.fill_least(depth, word);
        let residual = &self.residuals[depth];
        for (position, &best) in self.best.iter().enumerate() {
            match self.least[residual.minima[position] as usize].cmp(&best) {
                Ordering::Equal => {}
                Ordering::Greater => return Bound::Above,
                Ordering::Less if position < residual.exact => return Bound::Below,
                Ordering::Less => return Bound::Open,
            }
        }
        Bound::Open
    }

    fn fixes(&self, depth: usize, word: &[u32]) -> bool {
        let n = word.len();
        self.chain.residual(self.start(depth)).all(|images| {
            word.iter().enumerate().all(|(source, &label)| {
                images[n + label as usize] == n as u32 + word[images[source] as usize]
            })
        })
    }

    /// Symmetries that preserve the coset at this depth. `back` is the
    /// inverse of its transport.
    fn active(&self, depth: usize, back: &[u32]) -> Vec<usize> {
        (0..self.fixers.len())
            .filter(|&index| {
                (0..depth).all(|d| {
                    let point = back[self.base(d) as usize];
                    self.fixers[index][point as usize] == point
                })
            })
            .collect()
    }

    /// Joins the orbit entries exchanged by symmetries of the coset.
    fn classes(&self, depth: usize, transport: &[u32], back: &[u32], active: &[usize]) -> Vec<u32> {
        let orbit = self.orbit(depth);
        let mut classes: Vec<u32> = (0..orbit.len() as u32).collect();
        for &index in active {
            let fixer = &self.fixers[index];
            for (from, &point) in orbit.points.iter().enumerate() {
                let image = transport[fixer[back[point as usize] as usize] as usize];
                let to = orbit
                    .position(image)
                    .expect("the symmetry preserves this coset");
                join(&mut classes, from as u32, to as u32);
            }
        }
        classes
    }

    /// Reaches further orbit entries from the children by listed symmetries.
    fn cover(
        &self,
        depth: usize,
        transport: &[u32],
        back: &[u32],
        active: &[usize],
        children: &[(usize, usize)],
    ) -> Vec<(usize, usize)> {
        let orbit = self.orbit(depth);
        let mut seen = vec![false; orbit.len()];
        let mut reached: Vec<_> = children.iter().map(|&(entry, _)| entry).collect();
        for &entry in &reached {
            seen[entry] = true;
        }
        let mut edges = Vec::new();
        let mut from = 0;
        while from < reached.len() {
            let source = back[orbit.points[reached[from]] as usize];
            for &index in active {
                let image = transport[self.fixers[index][source as usize] as usize];
                let to = orbit
                    .position(image)
                    .expect("the symmetry preserves this coset");
                if !std::mem::replace(&mut seen[to], true) {
                    reached.push(to);
                    edges.push((from, index));
                }
            }
            from += 1;
        }
        edges
    }

    /// The splits along the incumbent's path. The first child of each is the
    /// next vertex on the path, whose proof index is therefore meaningless.
    pub(super) fn path_splits(&self) -> Vec<Split> {
        (0..self.leaf())
            .map(|depth| {
                let transport = &self.path[depth].transport;
                let back = inverse(transport);
                let mut children = vec![(self.chosen(depth), usize::MAX)];
                children.extend(&self.settled[depth]);
                let active = self.active(depth, &back);
                let edges = self.cover(depth, transport, &back, &active, &children);
                Split { children, edges }
            })
            .collect()
    }

    /// The orbit entry that the incumbent's child takes to the base.
    fn chosen(&self, depth: usize) -> usize {
        let next = inverse(&self.path[depth + 1].transport);
        let point = self.path[depth].transport[next[self.base(depth) as usize] as usize];
        self.orbit(depth)
            .position(point)
            .expect("the path stays in the orbit")
    }

    /// Adds the levels after the leaf, up to the last one an excluded branch
    /// could need. Afterwards the base order is final.
    pub(super) fn complete_base(&mut self) {
        while self.ensure_stage(self.stages.len()) {}
    }

    /// The stabiliser's orbit length at each base point pulled back by the
    /// incumbent transport. The leaf's residual group belongs to it entirely.
    pub(super) fn stabiliser_lengths(&self) -> Vec<usize> {
        let mut lengths = self.chain.orbit_lengths();
        for (stage, &length) in self.stages.iter().zip(&self.fixed_lengths) {
            lengths[stage.at] = length;
        }
        lengths
    }

    pub(super) fn input_word(&self) -> Vec<usize> {
        self.input.iter().map(|&label| label as usize).collect()
    }

    /// Base points in level order, as seen from the input word.
    pub(super) fn pulled_back_order(&self) -> Vec<u32> {
        let back = inverse(self.transport());
        self.chain
            .order
            .iter()
            .map(|&point| back[point as usize])
            .collect()
    }
}

pub(super) fn root(roots: &mut [u32], mut point: u32) -> u32 {
    while roots[point as usize] != point {
        roots[point as usize] = roots[roots[point as usize] as usize];
        point = roots[point as usize];
    }
    point
}

/// Joins two classes, keeping the smaller root.
pub(super) fn join(roots: &mut [u32], a: u32, b: u32) {
    let a = root(roots, a);
    let b = root(roots, b);
    roots[a.max(b) as usize] = a.min(b);
}
