//! Quotient by witnessed identities, conditional on the supplied census.

use super::{Completion, Edge, Move, Product, normalise};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// A relabelling into a row of the supplied census.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Image {
    /// Index into the caller's list.
    pub target: usize,
    /// Vertex pushforward from the constructed graph to that row.
    pub image: Vec<usize>,
}

fn push(edges: &[Edge], p: &[usize]) -> Vec<Edge> {
    let mut out: Vec<_> = edges.iter().map(|&(u, v)| (p[u], p[v])).collect();
    normalise(&mut out);
    out
}

impl Image {
    fn verify(&self, graphs: &[Completion], edges: &[Edge]) -> bool {
        let n = edges.len() / 2;
        let mut seen = 0u32;
        let p = &self.image;
        p.len() == n
            && p.iter().all(|&v| {
                if v >= n || seen & (1 << v) != 0 {
                    return false;
                }
                seen |= 1 << v;
                true
            })
            && graphs
                .get(self.target)
                .is_some_and(|g| g.edges() == push(edges, p))
    }
}

/// One edge of the equivalence graph. Symmetry allows traversal both ways.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Link {
    /// Row on which the operation is performed.
    pub source: usize,
    /// Local checked identity.
    pub operation: Move,
    /// Isomorphism after performing it.
    pub result: Image,
}

impl Link {
    /// Check against the caller's graphs, with no labeller or search.
    pub fn verify(&self, graphs: &[Completion]) -> bool {
        graphs
            .get(self.source)
            .and_then(|g| self.operation.raw(g))
            .is_some_and(|edges| self.result.verify(graphs, &edges))
    }
}

/// One equation P(source) = P(left) P(right).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Factorisation {
    /// Index of the product graph.
    pub source: usize,
    /// Checked separation.
    pub split: Product,
    /// Pushforwards from the two restored factors.
    pub factors: [Image; 2],
}

impl Factorisation {
    /// Replay both triangle restorations and check both isomorphisms.
    pub fn verify(&self, graphs: &[Completion]) -> bool {
        graphs
            .get(self.source)
            .and_then(|g| self.split.factors(g))
            .is_some_and(|pair| {
                pair.iter()
                    .zip(&self.factors)
                    .all(|(g, img)| img.verify(graphs, g.edges()))
            })
    }
}

/// An inconsistent or incomplete collection is never silently truncated.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum QuotientError {
    /// Two inputs represent one isomorphism class.
    Duplicate(usize, usize),
    /// A factor or move target of this row was missing.
    Missing(usize),
    /// Product splittings give incompatible multisets of irreducibles.
    Inconsistent(usize),
    /// A proposed isomorphism did not preserve the whole edge list.
    Transport(usize),
}

impl fmt::Display for QuotientError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "period quotient error {self:?}")
    }
}

impl std::error::Error for QuotientError {}

fn label(edges: &[Edge]) -> (Vec<Edge>, Vec<usize>) {
    if edges.len() == 6 {
        return (edges.to_vec(), vec![0, 1, 2]);
    }
    let g = crate::sparse::Graph::new(vec![0; edges.len() / 2], edges)
        .expect("primitive graphs above one loop are simple");
    let p = g.canonicalise().image;
    (push(edges, &p), p)
}

/// A step from a census row towards the least member of its component.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Route {
    /// Least row in the connected component.
    pub representative: usize,
    /// Number of forest edges to the representative.
    pub depth: usize,
    /// Index in [`Quotient::links`]. The representative has no parent.
    pub link: Option<usize>,
}

/// The witnessed move graph and a formal product for each input.
/// No use is made of numerical values or names of periods.
#[derive(Clone, Debug)]
pub struct Quotient {
    links: Vec<Link>,
    products: Vec<Factorisation>,
    words: Vec<Vec<usize>>,
}

impl Quotient {
    /// Require one representative per graph, closed under factors and
    /// the specified moves on irreducibles. For each distinct ordered pair
    /// and kind of move keep one witness. Include *all* product splittings.
    ///
    /// # Errors
    /// Rejects duplicate classes, missing targets and inconsistent products.
    pub fn build(graphs: &[Completion]) -> Result<Self, QuotientError> {
        Self::compute(graphs, false)
    }

    /// Include extended duality through a single high vertex, searching
    /// chains of at most 64 planar maps.
    ///
    /// # Errors
    /// As in [`Quotient::build`], including closure under the additional moves.
    pub fn extended(graphs: &[Completion]) -> Result<Self, QuotientError> {
        Self::compute(graphs, true)
    }

    fn compute(graphs: &[Completion], extended: bool) -> Result<Self, QuotientError> {
        let mut by_key = BTreeMap::new();
        for (i, g) in graphs.iter().enumerate() {
            let (key, p) = label(g.edges());
            let mut inv = vec![0; p.len()];
            for (v, w) in p.into_iter().enumerate() {
                inv[w] = v
            }
            if let Some((j, _)) = by_key.insert(key, (i, inv)) {
                return Err(QuotientError::Duplicate(j, i));
            }
        }
        let mut links = Vec::new();
        let mut products = Vec::new();
        for (i, g) in graphs.iter().enumerate() {
            let locate = |edges: &[Edge]| {
                let (key, p) = label(edges);
                let (target, inv) = by_key.get(&key).ok_or(QuotientError::Missing(i))?;
                let result = Image {
                    target: *target,
                    image: p.into_iter().map(|v| inv[v]).collect(),
                };
                if !result.verify(graphs, edges) {
                    return Err(QuotientError::Transport(i));
                }
                Ok(result)
            };
            let splits = g.products();
            if !splits.is_empty() {
                for (split, [x, y]) in splits {
                    products.push(Factorisation {
                        source: i,
                        split,
                        factors: [locate(x.edges())?, locate(y.edges())?],
                    });
                }
                continue;
            }
            let mut reached = BTreeSet::new();
            for operation in g.candidates(extended) {
                let Some(edges) = operation.raw(g) else {
                    continue;
                };
                if edges == g.edges() {
                    continue;
                }
                let result = locate(&edges)?;
                if result.target != i && reached.insert((operation.kind(), result.target)) {
                    links.push(Link {
                        source: i,
                        operation,
                        result,
                    });
                }
            }
        }
        let mut q = Self {
            links,
            products,
            words: vec![Vec::new(); graphs.len()],
        };
        let reps = q.components(|_| true);
        let mut order: Vec<_> = (0..graphs.len()).collect();
        order.sort_by_key(|&i| graphs[i].order());
        let mut decompositions = vec![Vec::new(); graphs.len()];
        for product in &q.products {
            decompositions[product.source].push(product)
        }
        for l in &q.links {
            if !decompositions[l.result.target].is_empty() {
                return Err(QuotientError::Inconsistent(l.result.target));
            }
        }
        for i in order {
            for p in &decompositions[i] {
                let mut factors = Vec::new();
                for f in &p.factors {
                    factors.extend_from_slice(&q.words[f.target]);
                }
                factors.sort_unstable();
                if !q.words[i].is_empty() && q.words[i] != factors {
                    return Err(QuotientError::Inconsistent(i));
                }
                q.words[i] = factors;
            }
            if q.words[i].is_empty() {
                q.words[i].push(reps[i]);
            }
        }
        Ok(q)
    }

    /// Nontrivial identities on irreducibles.
    pub fn links(&self) -> &[Link] {
        &self.links
    }

    /// All factorizations including alternative cuts.
    pub fn products(&self) -> &[Factorisation] {
        &self.products
    }

    /// Sorted irreducible representatives with repetitions, per input row.
    pub fn words(&self) -> &[Vec<usize>] {
        &self.words
    }

    /// Least input index reachable using only the selected kinds of links.
    /// Reducible graphs are isolated here. Use [`Quotient::words`] for products.
    pub fn components(&self, include: impl Fn(&Move) -> bool) -> Vec<usize> {
        self.forest(include)
            .into_iter()
            .map(|r| r.representative)
            .collect()
    }

    /// A replayable forest for [`Quotient::components`]. Each parent link
    /// touches its row and leads to a row of strictly smaller depth.
    pub fn forest(&self, include: impl Fn(&Move) -> bool) -> Vec<Route> {
        let n = self.words.len();
        let mut neighbors = vec![Vec::new(); n];
        for (i, l) in self.links.iter().enumerate() {
            if include(&l.operation) {
                neighbors[l.source].push((l.result.target, i));
                neighbors[l.result.target].push((l.source, i));
            }
        }
        let mut routes = vec![
            Route {
                representative: n,
                depth: 0,
                link: None
            };
            n
        ];
        for root in 0..n {
            if routes[root].representative != n {
                continue;
            }
            let mut todo = vec![root];
            routes[root].representative = root;
            while let Some(v) = todo.pop() {
                for &(w, i) in &neighbors[v] {
                    if routes[w].representative == n {
                        routes[w] = Route {
                            representative: root,
                            depth: routes[v].depth + 1,
                            link: Some(i),
                        };
                        todo.push(w)
                    }
                }
            }
        }
        routes
    }
}

impl Move {
    /// Compact stable name for the identity.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Twist(_) => "twist",
            Self::Fourier { .. } => "fourier",
            Self::ExtendedFourier { .. } => "extended-fourier",
            Self::Split(_) => "split",
            Self::ExtendedSplit(_) => "extended-split",
        }
    }
}
