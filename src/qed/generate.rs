//! Connected first-contact search. Reserve one block of consecutive vertices
//! on first entering a fermion component. A new circle begins at the touched
//! vertex. A new line is determined by its length and the offset touched.
//! No component names, circle rotations, orbit tables or visited set.

use super::{Cycles, Filter, Graph, Process, Size, canonicalise};
use std::ops::ControlFlow;

pub(super) const FRAME_SIZE: usize = size_of::<Frame<Vec<u64>>>();

/// Unlabelled boundary except the root. The first `size.core` vertices are
/// present, external values already use the final offset `size.n`.
pub(super) struct Core<'a> {
    pub graph: &'a mut Graph,
    pub ends: &'a [usize],
    pub cycles: &'a mut [usize],
    pub strand: &'a mut [Option<usize>],
    pub one_pi: bool,
    pub order: usize,
}

pub(super) fn cores<B>(
    process: Process,
    filter: Filter,
    size: Size,
    emit: impl FnMut(Core<'_>) -> ControlFlow<B>,
) -> ControlFlow<B> {
    if size.core <= 64 {
        Search::<u64>::new(process, filter, size).run(emit)
    } else {
        Search::<Vec<u64>>::new(process, filter, size).run(emit)
    }
}

struct Search<M> {
    process: Process,
    filter: Filter,
    size: Size,
    graph: Graph,
    // Prefix arrays. Each new block overwrites only the suffix, so popping
    // the frame restores all live entries without an undo log.
    route: Vec<M>,
    ends: Vec<usize>,
    strand: Vec<Option<usize>>,
    lengths: Vec<usize>,
}

#[derive(Clone)]
struct State<M> {
    built: usize,
    lines: usize,
    circles: usize,
    odd: usize,
    free: M,
    bridges: M,
}

/// The pending alternatives for one free photon. Try chords within the
/// reached part, then fresh circles, then fresh lines at all offsets.
struct Frame<M> {
    state: State<M>,
    head: usize,
    mates: M,
    length: usize,
    offset: usize,
    line: bool,
}

impl<M: Mask> Search<M> {
    fn new(process: Process, filter: Filter, size: Size) -> Self {
        Self {
            process,
            filter,
            size,
            graph: Graph {
                incoming: vec![0; process.pairs],
                next: vec![0; size.n],
                photon: vec![size.n; size.n],
            },
            route: vec![M::default(); size.core],
            ends: vec![0; process.pairs],
            strand: vec![None; size.n],
            lengths: vec![0; size.core],
        }
    }

    fn min_block(&self) -> usize {
        // With more than one vertex a singleton component has a bridge.
        1 + usize::from(self.filter.one_pi && self.size.core > 1)
    }

    fn run<B>(&mut self, mut emit: impl FnMut(Core<'_>) -> ControlFlow<B>) -> ControlFlow<B> {
        let line = self.process.pairs != 0;
        let extra = (self.process.pairs - usize::from(line)) * self.min_block();
        let limit = self.size.core.saturating_sub(extra);
        let mut stack = Vec::with_capacity(self.size.core / 2);
        'root: for length in (self.min_block()..=limit).rev() {
            if !line && !self.allow_circle(0, length) {
                continue;
            }
            let mut state = State {
                built: 0,
                lines: 0,
                circles: 0,
                odd: 0,
                free: M::default(),
                bridges: M::default(),
            };
            self.block(&mut state, line, length, 0, None);
            if self.size.pinned != 0 {
                state.free.remove(0);
            }
            loop {
                if let Some(head) = state.free.pop() {
                    let mates = state.free.clone();
                    stack.push(Frame {
                        state,
                        head,
                        mates,
                        length: self.min_block(),
                        offset: 0,
                        line: false,
                    });
                } else if state.built == self.size.core
                    && state.lines == self.process.pairs
                    && (!self.filter.one_pi || state.bridges.empty())
                {
                    self.complete(&state, &mut emit)?;
                }
                state = loop {
                    let Some(frame) = stack.last_mut() else {
                        continue 'root;
                    };
                    if let Some(child) = self.advance(frame) {
                        break child;
                    }
                    stack.pop();
                };
            }
        }
        ControlFlow::Continue(())
    }

    fn complete<B>(
        &mut self,
        state: &State<M>,
        emit: &mut impl FnMut(Core<'_>) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        let mut order = 1;
        if self.process.pairs == 0 && self.process.photons == 0 {
            // Search visits one representative per pointed class. The least
            // rooted encoding selects a single orbit of roots. Ties choose
            // the least old ID, and our distinguished root is always 0.
            let answer = canonicalise(&self.graph).expect("complete connected core");
            if answer.image[0] != 0 {
                return ControlFlow::Continue(());
            }
            order = answer.order;
        }
        emit(Core {
            graph: &mut self.graph,
            ends: &self.ends,
            cycles: &mut self.lengths[..state.circles],
            strand: &mut self.strand,
            one_pi: state.bridges.empty(),
            order,
        })
    }

    fn allow_circle(&self, odd: usize, length: usize) -> bool {
        match self.filter.cycles {
            Cycles::All => true,
            Cycles::None => false,
            Cycles::Even => odd + length % 2 <= self.process.photons - self.size.pinned,
        }
    }

    fn advance(&mut self, f: &mut Frame<M>) -> Option<State<M>> {
        let s = &f.state;
        let x = f.head;
        // Try a long chord first. On a single line this immediately covers
        // every tree edge, even for a request for just the first 1PI graph.
        if let Some(y) = f.mates.pop_last() {
            self.join(x, y);
            let mut child = s.clone();
            child.free.remove(y);
            // The new chord bypasses exactly the tree edges on its path.
            child.bridges.subtract(&self.route[x].xor(&self.route[y]));
            return Some(child);
        }

        if s.built == self.size.core || (self.filter.one_pi && s.free.empty()) {
            return None;
        }
        let remaining = self.size.core - s.built;
        let lines = self.process.pairs - s.lines;
        if !f.line {
            if self.filter.cycles != Cycles::None {
                while f.length + lines * self.min_block() <= remaining {
                    let len = f.length;
                    f.length += 1;
                    if self.allow_circle(s.odd, len) {
                        let mut child = s.clone();
                        self.block(&mut child, false, len, 0, Some(x));
                        return Some(child);
                    }
                }
            }
            f.line = true;
            f.length = self.min_block();
        }
        if lines == 0 || f.length + (lines - 1) * self.min_block() > remaining {
            return None;
        }
        let mut child = s.clone();
        self.block(&mut child, true, f.length, f.offset, Some(x));
        f.offset += 1;
        if f.offset == f.length {
            f.offset = 0;
            f.length += 1;
        }
        Some(child)
    }

    fn join(&mut self, x: usize, y: usize) {
        self.graph.photon[x] = y;
        self.graph.photon[y] = x;
    }

    // Contract each directed circle for bridge detection. Give a line's
    // internal arcs the indices of their heads and the discovery edge the
    // index of the first vertex. Each route is the root path in this tree.
    fn block(
        &mut self,
        s: &mut State<M>,
        line: bool,
        len: usize,
        offset: usize,
        parent: Option<usize>,
    ) {
        let start = s.built;
        let stop = start + len;
        let entry = start + offset;
        let mut added = M::range(start, stop);
        let mut base = M::default();
        if let Some(x) = parent {
            self.join(x, entry);
            added.remove(entry);
            base = self.route[x].clone();
            base.insert(start);
            s.bridges.insert(start);
        }
        s.free.union(&added);
        s.built = stop;
        for v in start..stop {
            self.graph.next[v] = v + 1;
        }
        if line {
            self.strand[start..stop].fill(None);
            self.graph.incoming[s.lines] = start;
            self.ends[s.lines] = stop - 1;
            self.graph.next[stop - 1] = self.size.n + s.lines;
            s.lines += 1;
            s.bridges.union(&M::range(start + 1, stop));
            for v in start..stop {
                self.route[v] = base.xor(&M::range(v.min(entry) + 1, v.max(entry) + 1));
            }
        } else {
            self.route[start..stop].fill(base);
            self.strand[start..stop].fill(Some(s.circles));
            self.graph.next[stop - 1] = start;
            self.lengths[s.circles] = len;
            s.circles += 1;
            s.odd += len % 2;
        }
    }
}

trait Mask: Default + Clone {
    fn range(start: usize, stop: usize) -> Self;
    fn insert(&mut self, i: usize);
    fn remove(&mut self, i: usize);
    fn pop(&mut self) -> Option<usize>;
    fn pop_last(&mut self) -> Option<usize>;
    fn empty(&self) -> bool;
    fn union(&mut self, b: &Self);
    fn subtract(&mut self, b: &Self);
    fn xor(&self, b: &Self) -> Self;
}

impl Mask for u64 {
    fn range(start: usize, stop: usize) -> Self {
        if start == stop {
            return 0;
        }
        (u64::MAX << start) & (u64::MAX >> (64 - stop))
    }
    fn insert(&mut self, i: usize) {
        *self |= 1 << i;
    }
    fn remove(&mut self, i: usize) {
        *self &= !(1 << i);
    }
    fn pop(&mut self) -> Option<usize> {
        if *self == 0 {
            return None;
        }
        let i = self.trailing_zeros();
        *self &= *self - 1;
        Some(i as usize)
    }
    fn pop_last(&mut self) -> Option<usize> {
        if *self == 0 {
            return None;
        }
        let i = 63 - self.leading_zeros() as usize;
        self.remove(i);
        Some(i)
    }
    fn empty(&self) -> bool {
        *self == 0
    }
    fn union(&mut self, b: &Self) {
        *self |= b;
    }
    fn subtract(&mut self, b: &Self) {
        *self &= !b;
    }
    fn xor(&self, b: &Self) -> Self {
        self ^ b
    }
}

// Same traversal for arbitrarily many words. Missing high words are zero.
impl Mask for Vec<u64> {
    fn range(start: usize, stop: usize) -> Self {
        let mut mask = Vec::new();
        for i in start..stop {
            Mask::insert(&mut mask, i);
        }
        mask
    }
    fn insert(&mut self, i: usize) {
        if self.len() <= i / 64 {
            self.resize(i / 64 + 1, 0);
        }
        self[i / 64].insert(i % 64);
    }
    fn remove(&mut self, i: usize) {
        self[i / 64].remove(i % 64);
    }
    fn pop(&mut self) -> Option<usize> {
        self.iter_mut()
            .enumerate()
            .find_map(|(i, m)| m.pop().map(|j| i * 64 + j))
    }
    fn pop_last(&mut self) -> Option<usize> {
        self.iter_mut()
            .enumerate()
            .rev()
            .find_map(|(i, m)| m.pop_last().map(|j| i * 64 + j))
    }
    fn empty(&self) -> bool {
        self.iter().all(Mask::empty)
    }
    fn union(&mut self, b: &Self) {
        self.resize(self.len().max(b.len()), 0);
        for (x, y) in self.iter_mut().zip(b) {
            x.union(y);
        }
    }
    fn subtract(&mut self, b: &Self) {
        for (x, y) in self.iter_mut().zip(b) {
            x.subtract(y);
        }
    }
    fn xor(&self, b: &Self) -> Self {
        let mut result = self.clone();
        result.resize(result.len().max(b.len()), 0);
        for (x, y) in result.iter_mut().zip(b) {
            *x ^= y;
        }
        result
    }
}
