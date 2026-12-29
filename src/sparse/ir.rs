//! Individualisation and equitable refinement. The two distinguished leaves
//! serve different purposes. The best leaf defines the representative. The
//! *first* leaf defines a stabiliser chain, even after it ceases to be best.

use super::{Graph, Labelling, inverse};
use crate::order::Order;
use std::cmp::{Ordering, Reverse};
use std::ops::Range;

#[derive(Clone)]
struct Partition {
    // A cell occupies [start[end], end]. Keep the old id for the suffix,
    // so extracting a tiny prefix leaves all other memberships untouched.
    vertices: Vec<usize>,
    pos: Vec<usize>,
    cell: Vec<usize>,
    start: Vec<usize>,
    count: usize,
}

impl Partition {
    fn new(graph: &Graph, marks: &[usize]) -> Self {
        let n = graph.len();
        let key = |&v: &usize| (graph.colours[v], marks[v], graph.adj[v].len());
        let mut vertices: Vec<_> = (0..n).collect();
        vertices.sort_unstable_by_key(key);
        let mut cell = vec![0; n];
        let mut start = vec![0; n];
        let mut count = 0;
        let mut lo = 0;
        for row in vertices.chunk_by(|x, y| key(x) == key(y)) {
            let end = lo + row.len() - 1;
            start[end] = lo;
            for &v in row {
                cell[v] = end;
            }
            count += 1;
            lo = end + 1;
        }
        Self {
            pos: inverse(&vertices),
            vertices,
            cell,
            start,
            count,
        }
    }

    fn cells(&self) -> impl Iterator<Item = usize> + '_ {
        let mut lo = 0;
        std::iter::from_fn(move || {
            let end = self.cell[*self.vertices.get(lo)?];
            lo = end + 1;
            Some(end)
        })
    }

    fn place(&mut self, vertex: usize, pos: usize, end: usize) {
        let old = self.pos[vertex];
        self.pos[self.vertices[pos]] = old;
        self.pos[vertex] = pos;
        self.vertices.swap(old, pos);
        self.cell[vertex] = end;
    }

    fn individualise(&mut self, vertex: usize) -> usize {
        let end = self.cell[vertex];
        let lo = self.start[end];
        self.place(vertex, lo, lo);
        self.start[lo] = lo;
        self.start[end] += 1;
        self.count += 1;
        lo
    }

    // Prefer a small cell with several neighbours which it can split.
    // The representatives give invariant counts only after refinement.
    fn target(&self, graph: &Graph, freq: &mut [usize]) -> Option<Range<usize>> {
        let mut best = None;
        let mut score = 0;
        for end in self.cells() {
            if self.start[end] == end {
                continue;
            }
            let neighbours = &graph.adj[self.vertices[end]];
            for &x in neighbours {
                freq[self.cell[x]] += 1;
            }
            let mut active = 0usize;
            for &x in neighbours {
                let c = self.cell[x];
                let hits = std::mem::take(&mut freq[c]);
                if hits != 0 && hits <= c - self.start[c] {
                    active += 1;
                }
            }
            let row = self.start[end]..end + 1;
            let value = active.saturating_pow(4);
            if best.as_ref().is_none_or(|old: &Range<usize>| {
                (value as u128 * old.len() as u128, Reverse(row.len()))
                    > (score as u128 * row.len() as u128, Reverse(old.len()))
            }) {
                score = value;
                best = Some(row);
            }
        }
        best
    }
}

// Inspect only new split records while refining a node. Once the trace
// is strictly better, no further comparisons are needed at this node.
#[derive(Default)]
struct Cut<'a> {
    best: Option<&'a [usize]>,
    first: Option<&'a [usize]>,
    matched: usize,
    worse: bool,
}

impl Cut<'_> {
    fn reject(&mut self, trace: &[usize]) -> bool {
        if self.best.is_none() && !self.worse {
            return false;
        }
        let new = &trace[self.matched..];
        if let Some(b) = self.best {
            let tail = &b[self.matched..];
            match new.cmp(&tail[..tail.len().min(new.len())]) {
                Ordering::Less => {
                    self.best = None;
                    return false;
                }
                Ordering::Equal => {}
                Ordering::Greater => {
                    self.best = None;
                    self.worse = true;
                }
            }
        }
        self.first = self.first.filter(|f| f[self.matched..].starts_with(new));
        self.matched = trace.len();
        self.worse && self.first.is_none()
    }
}

// Scratch shared by all nodes. No scan of the complement of a splitter.
struct Refinement {
    freq: Vec<usize>,
    touched: Vec<usize>,
    queue: Vec<usize>,
    pending: Vec<bool>,
}

impl Refinement {
    fn new(n: usize) -> Self {
        Self {
            freq: vec![0; n],
            touched: Vec::new(),
            queue: Vec::new(),
            pending: vec![false; n],
        }
    }

    fn enqueue(&mut self, cell: usize) {
        if !self.pending[cell] {
            self.pending[cell] = true;
            self.queue.push(cell);
        }
    }

    fn refine(
        &mut self,
        part: &mut Partition,
        graph: &Graph,
        trace: &mut Vec<usize>,
        mut cut: Cut,
    ) {
        while let Some(splitter) = self.queue.pop() {
            self.pending[splitter] = false;
            if part.count == graph.len() || cut.reject(trace) {
                for c in self.queue.drain(..) {
                    self.pending[c] = false;
                }
                break;
            }
            for &v in &part.vertices[part.start[splitter]..=splitter] {
                for &w in &graph.adj[v] {
                    let end = part.cell[w];
                    if part.start[end] != end {
                        if self.freq[w] == 0 {
                            self.touched.push(w);
                        }
                        self.freq[w] += 1;
                    }
                }
            }
            self.touched
                .sort_unstable_by_key(|&v| (part.cell[v], Reverse(self.freq[v])));
            let mut i = 0;
            while i < self.touched.len() {
                let old = part.cell[self.touched[i]];
                let was_pending = self.pending[old];
                let mut largest = (0, 0);
                let mut lo = part.start[old];
                let first = lo;
                while i < self.touched.len() && part.cell[self.touched[i]] == old {
                    let count = self.freq[self.touched[i]];
                    let begin = i;
                    while i < self.touched.len()
                        && part.cell[self.touched[i]] == old
                        && self.freq[self.touched[i]] == count
                    {
                        i += 1;
                    }
                    let end = lo + (i - begin) - 1;
                    if end == old {
                        break;
                    }
                    for (pos, &v) in self.touched[begin..i].iter().enumerate() {
                        part.place(v, lo + pos, end);
                    }
                    part.start[end] = lo;
                    part.count += 1;
                    trace.extend([splitter, old, end, count]);
                    largest = largest.max((end + 1 - lo, end));
                    lo = end + 1;
                }
                if lo != first {
                    part.start[old] = lo;
                    largest = largest.max((old + 1 - lo, old));
                    // If the old cell was already pending, all pieces must
                    // be processed. Otherwise one count follows by subtraction.
                    let mut pos = first;
                    while pos <= old {
                        let c = part.cell[part.vertices[pos]];
                        if was_pending || c != largest.1 {
                            self.enqueue(c);
                        }
                        pos = c + 1;
                    }
                }
            }
            for v in self.touched.drain(..) {
                self.freq[v] = 0;
            }
        }
    }
}

struct Leaf {
    trace: Vec<usize>,
    code: Vec<usize>,
    vertices: Vec<usize>,
}

impl Leaf {
    fn code(graph: &Graph, p: &Partition) -> Vec<usize> {
        let mut word = Vec::new();
        for &v in &p.vertices {
            let begin = word.len();
            word.extend(graph.adj[v].iter().map(|&x| p.pos[x]));
            // Degrees are constant within initial cells.
            word[begin..].sort_unstable();
        }
        word
    }
}

struct Frame {
    part: Partition,
    row: Range<usize>,
    next: usize,
    trace_len: usize,
    // Union by least index. Exactly the least member of an orbit needs
    // visiting. Only generators fixing the whole individualised path act.
    parents: Vec<usize>,
    processed: usize,
}

fn find(parents: &mut [usize], mut x: usize) -> usize {
    while x != parents[x] {
        parents[x] = parents[parents[x]];
        x = parents[x];
    }
    x
}

impl Frame {
    fn child(&mut self, path: &[usize], generators: &[Vec<usize>]) -> Option<usize> {
        for p in &generators[self.processed..] {
            if path.iter().all(|&x| p[x] == x) {
                for (i, &v) in self.part.vertices[self.row.clone()].iter().enumerate() {
                    let j = self.part.pos[p[v]] - self.row.start;
                    let a = find(&mut self.parents, i);
                    let b = find(&mut self.parents, j);
                    self.parents[a.max(b)] = a.min(b);
                }
            }
        }
        self.processed = generators.len();
        while self.next < self.row.len() {
            let i = self.next;
            self.next += 1;
            if self.parents[i] == i {
                return Some(self.part.vertices[self.row.start + i]);
            }
        }
        None
    }

    fn orbit(&mut self) -> usize {
        (0..self.row.len())
            .filter(|&i| find(&mut self.parents, i) == 0)
            .count()
    }
}

pub(super) fn solve(graph: &Graph) -> Labelling {
    marked(graph, &vec![0; graph.len()])
}

pub(super) fn marked(graph: &Graph, marks: &[usize]) -> Labelling {
    let n = graph.len();
    let mut part = Partition::new(graph, marks);
    let mut refine = Refinement::new(n);
    for cell in part.cells() {
        refine.enqueue(cell);
    }
    let mut trace = Vec::new();
    refine.refine(&mut part, graph, &mut trace, Cut::default());
    trace.clear();
    let mut first: Option<Leaf> = None;
    let mut best: Option<Leaf> = None;
    let mut spine = Vec::new();
    let mut stack: Vec<Frame> = Vec::new();
    let mut path = Vec::new();
    let mut generators = Vec::new();
    let mut order = Order::one();
    loop {
        // A proper prefix compares smaller. Never cut the route to a copy
        // of the first leaf, even if a better representative was found.
        if best.as_ref().is_none_or(|b| trace <= b.trace)
            || first.as_ref().is_some_and(|f| f.trace.starts_with(&trace))
        {
            if let Some(row) = part.target(graph, &mut refine.freq) {
                let parents = (0..row.len()).collect();
                stack.push(Frame {
                    part,
                    row,
                    next: 0,
                    trace_len: trace.len(),
                    parents,
                    processed: 0,
                });
            } else {
                let code = Leaf::code(graph, &part);
                if let Some(f) = &first {
                    if trace == f.trace && code == f.code {
                        // This bijection sends the first leaf's path to the
                        // current path: all cell choices are equivariant.
                        let p: Vec<_> = inverse(&f.vertices)
                            .iter()
                            .map(|&i| part.vertices[i])
                            .collect();
                        debug_assert!(graph.is_automorphism(&p));
                        debug_assert!(spine.iter().map(|&x| p[x]).eq(path.iter().copied()));
                        generators.push(p);
                        // Everything below the first divergence has already
                        // been searched in the first child.
                        let split = path.iter().zip(&spine).position(|(x, y)| x != y).unwrap();
                        stack.truncate(split + 1);
                    }
                } else {
                    spine.clone_from(&path);
                    first = Some(Leaf {
                        trace: trace.clone(),
                        code: code.clone(),
                        vertices: part.vertices.clone(),
                    });
                }
                if best
                    .as_ref()
                    .is_none_or(|b| (&trace, &code) < (&b.trace, &b.code))
                {
                    best = Some(Leaf {
                        trace: trace.clone(),
                        code,
                        vertices: part.vertices,
                    });
                }
            }
        }
        loop {
            let depth = stack.len();
            let Some(frame) = stack.last_mut() else {
                return Labelling {
                    image: inverse(&best.unwrap().vertices),
                    generators,
                    order,
                };
            };
            path.truncate(depth - 1);
            if let Some(v) = frame.child(&path, &generators) {
                path.push(v);
                part = frame.part.clone();
                trace.truncate(frame.trace_len);
                let cell = part.individualise(v);
                refine.enqueue(cell);
                let cut = Cut {
                    first: first.as_ref().map(|f| f.trace.as_slice()),
                    best: best.as_ref().map(|b| b.trace.as_slice()),
                    ..Cut::default()
                };
                refine.refine(&mut part, graph, &mut trace, cut);
                break;
            }
            if spine.starts_with(&path) {
                order *= frame.orbit();
            }
            stack.pop();
        }
    }
}
