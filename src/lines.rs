//! Exact equations between scalar coefficients, up to rational phases.
//!
//! A relation says `value[to] = exp(2πi · phase) * value[from]`. One
//! inconsistent cycle makes its entire connected component zero. Otherwise
//! the least vertex is a free coordinate. The certificate records paths
//! and one offending relation per cancelled component.
//!
//! ```
//! use canonicalisation::lines::{Phase, Relation, System};
//!
//! let system = System::new(4, vec![
//!     Relation::new(0, 1, Phase::HALF),
//!     Relation::new(2, 3, Phase::ZERO),
//!     Relation::new(3, 2, Phase::HALF),
//! ])?;
//! let solution = system.solve()?;
//! assert_eq!(solution.roots(), &[0]);
//! assert_eq!(solution.coordinate(1)?, Some((0, Phase::HALF)));
//! assert_eq!(solution.coordinate(2)?, None);
//! assert!(system.verify(solution.certificate()));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use crate::coset::CosetCanonicalisation;
pub use crate::pointed::Phase;
use std::fmt;
use std::fmt::Write;

/// An invalid input or a resource failure. Neither one means a coefficient is zero.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    /// A variable index lies outside the system.
    Index(usize),
    /// A path weight could not be represented in reduced form.
    Overflow,
    /// The work arrays are too large.
    Capacity,
    /// Malformed text.
    Syntax,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Index(i) => write!(f, "unknown coefficient {i}"),
            Self::Overflow => f.write_str("coefficient phase exceeds the rational turn range"),
            Self::Capacity => f.write_str("coefficient system too large"),
            Self::Syntax => f.write_str("invalid coefficient system or certificate"),
        }
    }
}

impl std::error::Error for Error {}

/// One directed equation. The reverse equation has the inverse phase.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Relation {
    pub from: usize,
    pub to: usize,
    pub phase: Phase,
}

impl Relation {
    pub fn new(from: usize, to: usize, phase: Phase) -> Self {
        Self { from, to, phase }
    }

    fn traverse(self, i: usize) -> Option<(usize, Phase)> {
        if i == self.from {
            Some((self.to, self.phase))
        } else if i == self.to {
            Some((self.from, self.phase.inverse()))
        } else {
            None
        }
    }

    fn agrees(self, forest: &[Node]) -> bool {
        // Both stored potentials are representable. If the reduced sum
        // overflows it cannot equal the representable target.
        forest[self.from].phase.checked_add(self.phase) == Ok(forest[self.to].phase)
    }
}

/// A system in caller order. Parallel equations, loops, isolated
/// variables and the empty system are all allowed.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct System {
    size: usize,
    relations: Vec<Relation>,
}

/// One entry in a spanning forest. At a root `witness` names a
/// contradictory edge somewhere in the component, or is `None` if live.
/// Elsewhere it names the edge to a parent of strictly smaller depth.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Node {
    pub root: usize,
    pub depth: usize,
    /// Phase accumulated along the forest path from the root.
    pub phase: Phase,
    pub witness: Option<usize>,
}

/// Untrusted evidence, indexed by input variable. Edge numbers refer to
/// the caller's original equation list.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Certificate {
    pub nodes: Vec<Node>,
}

/// A basis in which each variable is zero or a multiple of exactly one coordinate.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Solution {
    proof: Certificate,
    roots: Vec<usize>,
    positions: Vec<Option<usize>>,
}

fn filled<T: Clone>(size: usize, initial: T) -> Result<Vec<T>, Error> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(size)
        .map_err(|_| Error::Capacity)?;
    result.resize(size, initial);
    Ok(result)
}

impl System {
    /// Out-of-range endpoints are rejected, even on an otherwise redundant edge.
    pub fn new(size: usize, relations: Vec<Relation>) -> Result<Self, Error> {
        for e in &relations {
            for i in [e.from, e.to] {
                if i >= size {
                    return Err(Error::Index(i));
                }
            }
        }
        Ok(Self { size, relations })
    }

    pub fn variables(&self) -> usize {
        self.size
    }

    pub fn relations(&self) -> &[Relation] {
        &self.relations
    }

    /// Build a forest and test all chords in linear time and space. Only
    /// paths in the chosen forest need representable phase sums.
    pub fn solve(&self) -> Result<Solution, Error> {
        let n = self.size;
        let mut start = filled(n.checked_add(1).ok_or(Error::Capacity)?, 0usize)?;
        let mut edges = filled(
            self.relations.len().checked_mul(2).ok_or(Error::Capacity)?,
            0,
        )?;
        for e in &self.relations {
            start[e.from] += 1;
            start[e.to] += 1;
        }
        for i in 1..=n {
            start[i] += start[i - 1];
        }
        for (k, e) in self.relations.iter().enumerate().rev() {
            for j in [e.from, e.to] {
                start[j] -= 1;
                edges[start[j]] = k;
            }
        }
        let empty = Node {
            root: n,
            depth: 0,
            phase: Phase::ZERO,
            witness: None,
        };
        let mut nodes = filled(n, empty)?;
        let mut queue = Vec::new();
        queue.try_reserve_exact(n).map_err(|_| Error::Capacity)?;
        for r in 0..n {
            if nodes[r].root != n {
                continue;
            }
            nodes[r].root = r;
            queue.clear();
            queue.push(r);
            let mut cursor = 0;
            while cursor < queue.len() {
                let i = queue[cursor];
                cursor += 1;
                for &k in &edges[start[i]..start[i + 1]] {
                    let e = self.relations[k];
                    let (j, step) = e.traverse(i).expect("incident edge");
                    if nodes[j].root == n {
                        nodes[j] = Node {
                            root: r,
                            depth: nodes[i].depth + 1,
                            phase: nodes[i]
                                .phase
                                .checked_add(step)
                                .map_err(|_| Error::Overflow)?,
                            witness: Some(k),
                        };
                        queue.push(j);
                    } else if nodes[r].witness.is_none() && !e.agrees(&nodes) {
                        nodes[r].witness = Some(k);
                    }
                }
            }
        }
        Solution::from_forest(Certificate { nodes })
    }

    /// Check every local witness and every equation. No search is rerun.
    /// A different valid spanning forest is acceptable.
    pub fn verify(&self, proof: &Certificate) -> bool {
        let nodes = &proof.nodes;
        if nodes.len() != self.size {
            return false;
        }
        for (i, v) in nodes.iter().enumerate() {
            if v.root > i || nodes[v.root].root != v.root {
                return false;
            }
            if v.root == i {
                if v.phase != Phase::ZERO || v.depth != 0 {
                    return false;
                }
                if let Some(k) = v.witness {
                    let Some(&e) = self.relations.get(k) else {
                        return false;
                    };
                    if nodes[e.from].root != i || e.agrees(nodes) {
                        return false;
                    }
                }
            } else {
                let Some(&e) = v.witness.and_then(|k| self.relations.get(k)) else {
                    return false;
                };
                let Some((j, _)) = e.traverse(i) else {
                    return false;
                };
                if nodes[j].depth.checked_add(1) != Some(v.depth) || !e.agrees(nodes) {
                    return false;
                }
            }
        }
        self.relations.iter().all(|e| {
            let r = nodes[e.from].root;
            r == nodes[e.to].root && (nodes[r].witness.is_some() || e.agrees(nodes))
        })
    }

    /// Convert independently produced evidence into a queryable solution.
    pub fn replay(&self, proof: Certificate) -> Result<Option<Solution>, Error> {
        if !self.verify(&proof) {
            return Ok(None);
        }
        Solution::from_forest(proof).map(Some)
    }
}

impl Solution {
    fn from_forest(proof: Certificate) -> Result<Self, Error> {
        let mut positions = filled(proof.nodes.len(), None)?;
        let mut roots = Vec::new();
        for (i, v) in proof.nodes.iter().enumerate() {
            if v.root == i && v.witness.is_none() {
                positions[i] = Some(roots.len());
                roots.push(i);
            } else {
                positions[i] = positions[v.root];
            }
        }
        Ok(Self {
            proof,
            roots,
            positions,
        })
    }

    pub fn certificate(&self) -> &Certificate {
        &self.proof
    }

    /// Move the forest into a caller-owned certificate.
    pub fn into_certificate(self) -> Certificate {
        self.proof
    }

    /// One independent value for each root, in increasing input order.
    pub fn roots(&self) -> &[usize] {
        &self.roots
    }

    pub fn dimension(&self) -> usize {
        self.roots.len()
    }

    /// The coordinate number and multiplying phase, or `None` for a forced zero.
    pub fn coordinate(&self, i: usize) -> Result<Option<(usize, Phase)>, Error> {
        let v = self.proof.nodes.get(i).ok_or(Error::Index(i))?;
        Ok(self.positions[i].map(|j| (j, v.phase)))
    }

    /// One inconsistent cycle per forced-zero component, given as
    /// (least vertex, edge closing the two forest paths).
    pub fn obstructions(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.proof.nodes.iter().enumerate().filter_map(|(i, v)| {
            if v.root == i {
                Some((i, v.witness?))
            } else {
                None
            }
        })
    }
}

impl CosetCanonicalisation {
    /// Coefficient equations at the input (0) and its representative (1).
    /// The first edge is the chosen transport, followed by a loop for each
    /// input stabiliser generator. This preserves the sign-only kernel.
    pub fn coefficient_system(&self) -> System {
        let weight = |negative| if negative { Phase::HALF } else { Phase::ZERO };
        let first = Relation::new(0, 1, weight(self.transporter().negative));
        let loops = self
            .stabiliser_generators()
            .iter()
            .map(|g| Relation::new(0, 0, weight(g.negative)));
        System {
            size: 2,
            relations: std::iter::once(first).chain(loops).collect(),
        }
    }
}

fn number(token: Option<&str>) -> Result<usize, Error> {
    let token = token.ok_or(Error::Syntax)?;
    if !token.bytes().all(|b| b.is_ascii_digit()) {
        return Err(Error::Syntax);
    }
    token.parse().map_err(|_| Error::Syntax)
}

fn phase(turn: Phase) -> String {
    let (a, b) = turn.fraction();
    format!("{a} {b}")
}

fn turn(num: Option<&str>, den: Option<&str>) -> Result<Phase, Error> {
    let read = |s: Option<&str>| -> Result<u64, Error> {
        let s = s.ok_or(Error::Syntax)?;
        if !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err(Error::Syntax);
        }
        s.parse().map_err(|_| Error::Syntax)
    };
    let pair = (read(num)?, read(den)?);
    let p = Phase::new(pair.0, pair.1).map_err(|_| Error::Syntax)?;
    if p.fraction() == pair {
        Ok(p)
    } else {
        Err(Error::Syntax)
    }
}

impl System {
    /// Write the independent checker's `lines-v1` input format.
    pub fn encode(&self) -> String {
        let mut s = format!("lines-v1 {} {}\n", self.size, self.relations.len());
        for e in &self.relations {
            writeln!(s, "{} {} {}", e.from, e.to, phase(e.phase)).unwrap();
        }
        s
    }

    /// Parse reduced phases in [0,1). The caller bounds the number of
    /// variables before any work arrays are allocated.
    pub fn parse(text: &str, max_variables: usize) -> Result<Self, Error> {
        let mut words = text.split_ascii_whitespace();
        if words.next() != Some("lines-v1") {
            return Err(Error::Syntax);
        }
        let size = number(words.next())?;
        if size > max_variables {
            return Err(Error::Capacity);
        }
        let count = number(words.next())?;
        let mut relations = Vec::new();
        for _ in 0..count {
            let from = number(words.next())?;
            let to = number(words.next())?;
            let weight = turn(words.next(), words.next())?;
            relations.push(Relation::new(from, to, weight));
        }
        if words.next().is_some() {
            return Err(Error::Syntax);
        }
        Self::new(size, relations)
    }
}

impl Certificate {
    /// Serialise in input order. A dash records a free root.
    pub fn encode(&self) -> String {
        let mut s = format!("line-forest-v1 {}\n", self.nodes.len());
        for node in &self.nodes {
            let w = node
                .witness
                .map_or_else(|| "-".to_owned(), |k| k.to_string());
            writeln!(s, "{} {} {} {w}", node.root, node.depth, phase(node.phase)).unwrap();
        }
        s
    }

    /// Decode untrusted evidence. Use [`System::replay`] to check it.
    pub fn parse(text: &str) -> Result<Self, Error> {
        let mut words = text.split_ascii_whitespace();
        if words.next() != Some("line-forest-v1") {
            return Err(Error::Syntax);
        }
        let count = number(words.next())?;
        let mut nodes = Vec::new();
        for _ in 0..count {
            let root = number(words.next())?;
            let depth = number(words.next())?;
            let phase = turn(words.next(), words.next())?;
            let witness = match words.next() {
                Some("-") => None,
                token => Some(number(token)?),
            };
            nodes.push(Node {
                root,
                depth,
                phase,
                witness,
            });
        }
        if words.next().is_some() {
            return Err(Error::Syntax);
        }
        Ok(Self { nodes })
    }
}
