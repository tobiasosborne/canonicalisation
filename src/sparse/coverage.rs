//! Bounded individualisation and refinement with a replayable search tree.
//!
//! The high-speed labeller has its own convention and need not run here.
//! Discovery order, the current incumbent and the backjump stack stay local
//! to this producer. The checker sees a final lower bound and a covering
//! forest of real automorphisms at each split.

use super::{Graph, Labelling, inverse};
use crate::order::Order;
use std::fmt;
use std::io::{self, Write};

/// The next refinement node would exceed the budget. No answer is available.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Exhausted {
    /// Number of refinement nodes already entered, including discarded work.
    pub nodes: usize,
}

impl fmt::Display for Exhausted {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "inconclusive after {} refinement nodes", self.nodes)
    }
}

impl std::error::Error for Exhausted {}

#[derive(Clone, Debug)]
enum Node {
    Cut,
    Leaf,
    Split(Vec<Step>),
}

#[derive(Clone, Copy, Debug)]
struct Step {
    vertex: usize,
    // Source vertex in an earlier sibling and index of a generator sending
    // it here and fixing every vertex already numbered.
    copy: Option<(usize, usize)>,
}

/// A proposed canonical graph, full input group and search certificate.
///
/// Use the independent Lean checker on the original graph and the bytes
/// from [Coverage::write] to verify these claims.
#[derive(Clone, Debug)]
pub struct Coverage {
    labelling: Labelling,
    representative: Graph,
    trace: Vec<usize>,
    nodes: usize,
    proof: Vec<Node>,
}

fn numbers(out: &mut impl Write, xs: &[usize]) -> io::Result<()> {
    for x in xs {
        write!(out, " {x}")?;
    }
    writeln!(out)
}

impl Coverage {
    /// Input-to-representative pushforward, full input generators and order.
    pub fn labelling(&self) -> &Labelling {
        &self.labelling
    }

    /// The representative in this search convention.
    pub fn representative(&self) -> &Graph {
        &self.representative
    }

    /// Number of refinement nodes charged to the producer's budget.
    pub fn nodes(&self) -> usize {
        self.nodes
    }

    /// Number of nodes remaining after symmetry backjumps.
    pub fn proof_nodes(&self) -> usize {
        self.proof.len()
    }

    /// Number of sibling subtrees covered by an automorphism in the proof.
    pub fn copies(&self) -> usize {
        self.proof
            .iter()
            .map(|node| match node {
                Node::Split(steps) => steps.iter().filter(|s| s.copy.is_some()).count(),
                _ => 0,
            })
            .sum()
    }

    /// Write a sparse-cover-v1 proof. Vertices and generator indices start
    /// at zero. Supply the original graph separately to the checker.
    ///
    /// # Errors
    ///
    /// Propagates errors from the writer.
    pub fn write(&self, out: &mut impl Write) -> io::Result<()> {
        let lab = &self.labelling;
        writeln!(out, "sparse-cover-v1\norder {}", lab.order)?;
        write!(out, "image {}", lab.image.len())?;
        numbers(out, &lab.image)?;
        write!(out, "colours")?;
        numbers(out, &self.representative.colours)?;
        for row in &self.representative.adj {
            write!(out, "row {}", row.len())?;
            numbers(out, row)?;
        }
        write!(out, "trace {}", self.trace.len())?;
        numbers(out, &self.trace)?;
        writeln!(out, "generators {}", lab.generators.len())?;
        for p in &lab.generators {
            write!(out, "gen")?;
            numbers(out, p)?;
        }
        writeln!(out, "nodes {}", self.proof.len())?;
        for node in &self.proof {
            match node {
                Node::Cut => writeln!(out, "cut")?,
                Node::Leaf => writeln!(out, "leaf")?,
                Node::Split(steps) => {
                    write!(out, "split {}", steps.len())?;
                    for step in steps {
                        match step.copy {
                            None => write!(out, " visit {}", step.vertex)?,
                            Some((u, i)) => write!(out, " copy {} {u} {i}", step.vertex)?,
                        }
                    }
                    writeln!(out)?;
                }
            }
        }
        Ok(())
    }
}

// A round ranks each vertex by its old name, degree and sorted multiset
// of neighbour names. Its new name counts strictly smaller signatures.
// Stop when the names stabilise. The common n-round cap is part of the
// convention, so progress arguments about refinement never justify a cut.
fn refine(graph: &Graph, mut names: Vec<usize>, trace: &mut Vec<usize>) -> Vec<usize> {
    let n = graph.len();
    let mut keys: Vec<_> = graph
        .adj
        .iter()
        .map(|row| Vec::with_capacity(row.len()))
        .collect();
    let mut vertices: Vec<usize> = (0..n).collect();
    let mut next = vec![0; n];
    for _ in 0..n {
        for (row, key) in graph.adj.iter().zip(&mut keys) {
            key.clear();
            key.extend(row.iter().map(|&v| names[v]));
            key.sort_unstable();
        }
        let key = |&v: &usize| (names[v], keys[v].len(), &keys[v]);
        vertices.sort_unstable_by_key(key);
        let mut start = 0;
        let mut changed = 0;
        for cell in vertices.chunk_by(|x, y| key(x) == key(y)) {
            for &v in cell {
                next[v] = start;
                changed += usize::from(names[v] != start);
            }
            start += cell.len();
        }
        trace.push(changed);
        if changed == 0 {
            break;
        }
        std::mem::swap(&mut names, &mut next);
    }
    names
}

// Number forced singleton cells without refining or writing extra nodes.
// The first tie is the entire set of legal choices for the next vertex.
fn advance(names: &[usize], path: &mut Vec<usize>) -> Option<Vec<usize>> {
    let mut used = vec![false; names.len()];
    for &v in path.iter() {
        used[v] = true;
    }
    let mut todo: Vec<_> = (0..names.len()).filter(|&v| !used[v]).collect();
    todo.sort_unstable_by_key(|&v| (names[v], v));
    for cell in todo.chunk_by(|&u, &v| names[u] == names[v]) {
        if cell.len() > 1 {
            return Some(cell.to_vec());
        }
        path.push(cell[0]);
    }
    None
}

struct Winner {
    trace: Vec<usize>,
    graph: Graph,
    vertices: Vec<usize>,
    image: Vec<usize>,
}

struct Frame {
    names: Vec<usize>,
    choices: Vec<usize>,
    depth: usize,
    trace_len: usize,
    // The split is reserved in the preorder stream until we know all
    // skips. child marks the start of the active child's stream.
    split: usize,
    child: usize,
    steps: Vec<Step>,
    // Each covered point remembers which direct visit it belongs to.
    root: Vec<usize>,
    next: usize,
    processed: usize,
    seen: usize,
    fixing: Vec<usize>,
}

impl Frame {
    fn new(
        names: Vec<usize>,
        choices: Vec<usize>,
        depth: usize,
        trace_len: usize,
        split: usize,
    ) -> Self {
        Self {
            root: vec![usize::MAX; names.len()],
            steps: Vec::with_capacity(choices.len()),
            names,
            choices,
            depth,
            trace_len,
            split,
            child: 0,
            next: 0,
            processed: 0,
            seen: 0,
            fixing: Vec::new(),
        }
    }

    fn extend(&mut self, u: usize, v: usize, generator: usize) {
        if self.root[v] == usize::MAX {
            debug_assert_eq!(self.names[u], self.names[v]);
            self.root[v] = self.root[u];
            self.steps.push(Step {
                vertex: v,
                copy: Some((u, generator)),
            });
        }
    }

    // Propagate previous children along new directed edges, then new
    // children along all edges. Each discovery has one earlier parent,
    // even if its parent is itself a copy. No generator inverses needed.
    fn choose(&mut self, path: &[usize], generators: &[Vec<usize>]) -> Option<usize> {
        for (i, p) in generators.iter().enumerate().skip(self.seen) {
            if path.iter().all(|&x| p[x] == x) {
                self.fixing.push(i);
                for j in 0..self.processed {
                    let u = self.steps[j].vertex;
                    self.extend(u, p[u], i);
                }
            }
        }
        self.seen = generators.len();
        while self.processed < self.steps.len() {
            let u = self.steps[self.processed].vertex;
            self.processed += 1;
            for j in 0..self.fixing.len() {
                let i = self.fixing[j];
                self.extend(u, generators[i][u], i);
            }
        }
        while let Some(&v) = self.choices.get(self.next) {
            self.next += 1;
            if self.root[v] == usize::MAX {
                self.root[v] = v;
                self.steps.push(Step {
                    vertex: v,
                    copy: None,
                });
                return Some(v);
            }
        }
        debug_assert_eq!(self.steps.len(), self.choices.len());
        None
    }

    fn individualise(&self, v: usize) -> Vec<usize> {
        self.names
            .iter()
            .enumerate()
            .map(|(i, &c)| 2 * c + usize::from(i != v))
            .collect()
    }

    fn replace_visit(&mut self, u: usize, v: usize, generator: usize) {
        debug_assert_eq!(self.root[u], u);
        debug_assert_eq!(self.steps.last().unwrap().vertex, v);
        self.root[v] = u;
        self.steps.last_mut().unwrap().copy = Some((u, generator));
    }
}

impl Graph {
    /// Canonicalise with a bounded search and a replayable coverage proof.
    ///
    /// Each refinement node costs one unit, including the root and work
    /// subsequently discarded by symmetry. A forced singleton or a copied
    /// subtree costs no extra node. The representative may differ from
    /// [Graph::canonicalise]. Compare outputs within the same convention.
    ///
    /// # Errors
    ///
    /// Returns [Exhausted] before entering a node beyond the supplied limit.
    /// The bound is on search nodes. Storage for the graph, live stack,
    /// permutations and proof still has to fit in memory.
    pub fn canonicalise_covered(&self, node_limit: usize) -> Result<Coverage, Exhausted> {
        let mut stack = Vec::<Frame>::new();
        let mut path = Vec::new();
        let mut trace = Vec::new();
        let mut proof = Vec::new();
        let mut best: Option<Winner> = None;
        let mut generators = Vec::new();
        let mut order = Order::one();
        let mut nodes = 0;
        let mut seed = self.colours.clone();
        loop {
            if nodes == node_limit {
                return Err(Exhausted { nodes });
            }
            nodes += 1;
            let names = refine(self, seed, &mut trace);
            if best.as_ref().is_some_and(|b| trace > b.trace) {
                proof.push(Node::Cut);
            } else if let Some(choices) = advance(&names, &mut path) {
                stack.push(Frame::new(
                    names,
                    choices,
                    path.len(),
                    trace.len(),
                    proof.len(),
                ));
                proof.push(Node::Split(Vec::new()));
            } else {
                let image = inverse(&path);
                let graph = self.relabel(&image).expect("a leaf numbers every vertex");
                if let Some(b) = best
                    .as_ref()
                    .filter(|b| b.trace == trace && b.graph == graph)
                {
                    // A complete tied labelling witnesses an automorphism.
                    // At its first divergence the entire new subtree can
                    // be replaced, including work done before this leaf.
                    let p: Vec<_> = b.image.iter().map(|&i| path[i]).collect();
                    debug_assert!(self.is_automorphism(&p));
                    let depth = path
                        .iter()
                        .zip(&b.vertices)
                        .position(|(u, v)| u != v)
                        .unwrap();
                    while stack.last().unwrap().depth > depth {
                        stack.pop();
                    }
                    let f = stack.last_mut().unwrap();
                    debug_assert_eq!(f.depth, depth);
                    let u = b.vertices[depth];
                    let v = path[depth];
                    f.replace_visit(u, v, generators.len());
                    generators.push(p);
                    proof.truncate(f.child);
                } else {
                    if best
                        .as_ref()
                        .is_none_or(|b| (&trace, &graph) < (&b.trace, &b.graph))
                    {
                        best = Some(Winner {
                            trace: trace.clone(),
                            graph,
                            vertices: path.clone(),
                            image,
                        });
                        order = Order::one();
                    }
                    proof.push(Node::Leaf);
                }
            }

            loop {
                let Some(f) = stack.last_mut() else {
                    let b = best.expect("the first descent reaches a leaf");
                    return Ok(Coverage {
                        labelling: Labelling {
                            image: b.image,
                            generators,
                            order,
                        },
                        representative: b.graph,
                        trace: b.trace,
                        nodes,
                        proof,
                    });
                };
                path.truncate(f.depth);
                trace.truncate(f.trace_len);
                if let Some(v) = f.choose(&path, &generators) {
                    // A twin transposition can be proposed before entering
                    // the child. Replay checks it just like a discovered map.
                    let u = f.choices[0];
                    if v != u
                        && self.colours[u] == self.colours[v]
                        && self.adj[u]
                            .iter()
                            .filter(|&&x| x != v)
                            .eq(self.adj[v].iter().filter(|&&x| x != u))
                    {
                        let mut p: Vec<_> = (0..self.len()).collect();
                        p.swap(u, v);
                        f.replace_visit(u, v, generators.len());
                        generators.push(p);
                        continue;
                    }
                    f.child = proof.len();
                    path.push(v);
                    seed = f.individualise(v);
                    break;
                }
                // A new incumbent reset all previously completed factors.
                // Count precisely those siblings represented by its branch.
                if let Some(b) = best.as_ref().filter(|b| b.vertices.starts_with(&path)) {
                    let u = b.vertices[f.depth];
                    order *= f.steps.iter().filter(|s| f.root[s.vertex] == u).count();
                }
                let done = stack.pop().unwrap();
                proof[done.split] = Node::Split(done.steps);
            }
        }
    }
}
