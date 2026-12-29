//! Canonical forms of connected diagrams whose internal vertices are unordered.
//!
//! Every vertex has one fermion arriving, one fermion leaving and one photon.
//! These three ports are distinguishable, so a symmetry of a connected
//! diagram is known as soon as the image of one vertex is known. If there is
//! an external leg its vertex cannot move and the group is trivial. Otherwise
//! at most `n` rooted traversals need to be compared.
//!
//! The canonical vertices follow the fermion flow. Open lines come first in
//! the order of their incoming labels. Then every closed loop is numbered
//! from the vertex at which a photon first reaches it. In a vacuum diagram
//! the first loop starts at a chosen root and the least [`Graph`] wins.
//! The structured proof in `docs/proofs/qed-graph.md` derives the group order,
//! the sign and the test for bridges.
//!
//! ```
//! use canonicalisation::qed::{Graph, canonicalise};
//!
//! // One closed fermion loop with a photon across it.
//! let graph = Graph { incoming: vec![], next: vec![1, 0], photon: vec![1, 0] };
//! let result = canonicalise(&graph)?;
//! assert_eq!(result.order, 2);
//! assert_eq!(result.class.cycles, [2]);
//! assert!(result.class.negative && result.class.one_pi);
//! result.verify(&graph)?;
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use std::cmp::Ordering;
use std::fmt;

const UNSEEN: usize = usize::MAX;

/// A diagram with `n = next.len()` cubic vertices and labelled external legs.
///
/// The fermion ports are bijective. Each vertex occurs once in `incoming` or
/// `next`, and each outgoing label occurs once in `next`. An external line
/// therefore meets at least one vertex. Fermion loops through a single vertex
/// are allowed.
///
/// The fields are public so that generators can fill them directly.
/// [`canonicalise`], classification, relabelling and bridge queries validate
/// them first. Call [`check`](Self::check) before inspecting raw edge tables.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Graph {
    /// First vertex on each incoming fermion line, by external label.
    pub incoming: Vec<usize>,
    /// Vertex reached by the fermion leaving `v`, or `n + j` for outgoing label `j`.
    pub next: Vec<usize>,
    /// Vertex at the other end of the photon at `v`, or `n + k` for external photon `k`.
    pub photon: Vec<usize>,
}

/// An internal propagator.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Edge {
    /// A fermion propagating along its arrow. Both ends coincide for a tadpole.
    Fermion { from: usize, to: usize },
    /// A photon between two vertices, the smaller one first.
    Photon { left: usize, right: usize },
}

/// Properties that do not depend on the numbering of the vertices.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Class {
    /// Outgoing label at the end of each incoming line.
    pub outgoing: Vec<usize>,
    /// Number of vertices on each incoming line.
    pub paths: Vec<usize>,
    /// Lengths of the closed fermion loops in ascending order.
    pub cycles: Vec<usize>,
    /// Number of independent internal momenta, `E - n + 1` for `E` internal propagators.
    pub loops: usize,
    /// No single internal propagator separates the diagram when it is cut.
    /// External legs are amputated and never count.
    pub one_pi: bool,
    /// The sign of the permutation `outgoing`, reversed once for each closed loop.
    pub negative: bool,
}

/// A canonical diagram, a map onto it and its symmetries.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Canonical {
    /// The representative shared by all numberings of the input.
    pub graph: Graph,
    /// Canonical number of every input vertex. If several roots of a vacuum
    /// diagram give `graph`, the least of them is numbered zero. So among all
    /// `n` choices of a root `image[0] == 0` selects one from each symmetry orbit
    /// that attains the minimum.
    pub image: Vec<usize>,
    /// Number of permutations of the vertices that fix the diagram and its legs.
    pub order: usize,
    /// Canonical vertices to which the symmetries take vertex zero, ascending.
    /// Each entry belongs to exactly one symmetry.
    pub orbit: Vec<usize>,
    pub class: Class,
}

/// Why a table does not describe a connected diagram.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GraphError {
    /// A diagram needs at least one vertex.
    Empty,
    /// `next` and `photon` have different lengths.
    Length { next: usize, photon: usize },
    /// An incoming line does not start at a vertex.
    Incoming { label: usize, target: usize },
    /// A fermion leads to neither a vertex nor an outgoing label.
    Next { vertex: usize, target: usize },
    /// Two fermions lead to the same vertex or outgoing label.
    Arrival { target: usize },
    /// The photon at this vertex is not matched by one at a different vertex.
    Photon { vertex: usize, target: usize },
    /// The external photon labels are not `0, 1, ...` without repetition.
    PhotonLabel { vertex: usize, label: usize },
    /// This vertex cannot be reached from vertex zero.
    Disconnected { vertex: usize },
    /// A proposed renumbering is not a permutation of the vertices.
    Image,
}

impl fmt::Display for GraphError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("the diagram has no vertices"),
            Self::Length { next, photon } => {
                write!(f, "{next} fermions leave {photon} photon vertices")
            }
            Self::Incoming { label, target } => {
                write!(
                    f,
                    "incoming line {label} starts at {target}, not at a vertex"
                )
            }
            Self::Next { vertex, target } => {
                write!(
                    f,
                    "the fermion leaving vertex {vertex} has no target {target}"
                )
            }
            Self::Arrival { target } => write!(f, "two fermions arrive at {target}"),
            Self::Photon { vertex, target } => {
                write!(
                    f,
                    "the photon from vertex {vertex} to {target} does not return"
                )
            }
            Self::PhotonLabel { vertex, label } => {
                write!(
                    f,
                    "invalid or repeated photon label {label} at vertex {vertex}"
                )
            }
            Self::Disconnected { vertex } => {
                write!(f, "vertex {vertex} is not connected to vertex 0")
            }
            Self::Image => f.write_str("the renumbering is not a permutation of the vertices"),
        }
    }
}

impl std::error::Error for GraphError {}

/// The first claim of a [`Canonical`] result that does not hold.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CertificateError {
    /// The diagram to compare with is itself malformed.
    Input(GraphError),
    /// `image` does not carry the input onto `graph`.
    Transport,
    /// The traversal from this canonical vertex gives a smaller diagram.
    NotLeast { root: usize },
    /// An earlier input root also gives the least code.
    EarlierRoot { root: usize },
    /// `orbit` or `order` disagrees with the symmetries at this vertex.
    Symmetry { root: usize },
    /// A property in `class` is wrong.
    Class,
}

impl fmt::Display for CertificateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Input(error) => error.fmt(f),
            Self::Transport => f.write_str("the image does not carry the input to the result"),
            Self::NotLeast { root } => {
                write!(f, "numbering from vertex {root} gives a smaller diagram")
            }
            Self::EarlierRoot { root } => {
                write!(f, "vertex {root} attains the same minimum earlier")
            }
            Self::Symmetry { root } => write!(f, "wrong symmetry claim at vertex {root}"),
            Self::Class => f.write_str("the classification is wrong"),
        }
    }
}

impl std::error::Error for CertificateError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Input(error) => Some(error),
            _ => None,
        }
    }
}

impl From<GraphError> for CertificateError {
    fn from(error: GraphError) -> Self {
        Self::Input(error)
    }
}

/// Whether a permutation is odd, or `None` if a value is repeated or too large.
fn parity(word: impl ExactSizeIterator<Item = usize>) -> Option<bool> {
    let mut word: Vec<usize> = word.collect();
    let mut odd = false;
    for i in 0..word.len() {
        // Each exchange puts one value in its final place.
        while word[i] != i {
            let home = word[i];
            if *word.get(home)? == home {
                return None;
            }
            word.swap(i, home);
            odd = !odd;
        }
    }
    Some(odd)
}

/// A breadth-first search from vertex zero, possibly with one edge removed.
///
/// Fermion edge `v -> next[v]` has number `v`. A photon has number `n + v`
/// for its smaller end `v`.
struct Search {
    /// Reached vertices, nearest first.
    order: Vec<usize>,
    /// Position in `order`.
    rank: Vec<usize>,
    parent: Vec<usize>,
    /// Number of the edge to the parent.
    link: Vec<usize>,
}

impl Graph {
    /// Number of vertices.
    pub fn vertices(&self) -> usize {
        self.next.len()
    }

    /// Tests all port conditions and connectivity.
    ///
    /// # Errors
    /// Returns the first violated condition.
    pub fn check(&self) -> Result<(), GraphError> {
        let (n, fermions) = (self.next.len(), self.incoming.len());
        if n != self.photon.len() {
            return Err(GraphError::Length {
                next: n,
                photon: self.photon.len(),
            });
        }
        // There are as many fermion targets as sources. Distinct targets are
        // therefore exhausted.
        let mut reached = vec![false; n + fermions];
        for (label, &target) in self.incoming.iter().enumerate() {
            if target >= n {
                return Err(GraphError::Incoming { label, target });
            }
            if std::mem::replace(&mut reached[target], true) {
                return Err(GraphError::Arrival { target });
            }
        }
        for (vertex, &target) in self.next.iter().enumerate() {
            match reached.get_mut(target) {
                None => return Err(GraphError::Next { vertex, target }),
                Some(seen) if *seen => return Err(GraphError::Arrival { target }),
                Some(seen) => *seen = true,
            }
        }

        let photons = self.photon.iter().filter(|&&target| target >= n).count();
        let mut labels = vec![false; photons];
        for (vertex, &target) in self.photon.iter().enumerate() {
            if target < n {
                if target == vertex || self.photon[target] != vertex {
                    return Err(GraphError::Photon { vertex, target });
                }
            } else {
                let label = target - n;
                match labels.get_mut(label) {
                    Some(seen) if !*seen => *seen = true,
                    _ => return Err(GraphError::PhotonLabel { vertex, label }),
                }
            }
        }

        if n == 0 {
            return Err(GraphError::Empty);
        }
        let search = self.search(None);
        match search.rank.iter().position(|&rank| rank == UNSEEN) {
            Some(vertex) => Err(GraphError::Disconnected { vertex }),
            None => Ok(()),
        }
    }

    /// Internal fermions by their source, then internal photons by their smaller end.
    pub fn edges(&self) -> impl Iterator<Item = Edge> + '_ {
        self.numbered().map(|(number, _, _)| self.edge(number))
    }

    /// Numbers and ends of the internal edges.
    fn numbered(&self) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
        let n = self.next.len();
        let fermions = self.next.iter().enumerate();
        let photons = self.photon.iter().enumerate();
        fermions
            .filter(move |&(_, &to)| to < n)
            .map(|(from, &to)| (from, from, to))
            .chain(
                photons
                    .filter(move |&(left, &right)| left < right && right < n)
                    .map(move |(left, &right)| (n + left, left, right)),
            )
    }

    fn edge(&self, number: usize) -> Edge {
        match number.checked_sub(self.next.len()) {
            None => Edge::Fermion {
                from: number,
                to: self.next[number],
            },
            Some(left) => Edge::Photon {
                left,
                right: self.photon[left],
            },
        }
    }

    /// Gives vertex `v` the number `image[v]`. External labels stay fixed.
    ///
    /// # Errors
    /// Rejects malformed or disconnected diagrams and maps that are not permutations.
    pub fn relabel(&self, image: &[usize]) -> Result<Self, GraphError> {
        self.check()?;
        let n = self.next.len();
        if image.len() != n || parity(image.iter().copied()).is_none() {
            return Err(GraphError::Image);
        }
        let port = |target: usize| image.get(target).copied().unwrap_or(target);
        let mut next = vec![0; n];
        let mut photon = vec![0; n];
        for (v, &w) in image.iter().enumerate() {
            next[w] = port(self.next[v]);
            photon[w] = port(self.photon[v]);
        }
        Ok(Self {
            incoming: self.incoming.iter().map(|&v| port(v)).collect(),
            next,
            photon,
        })
    }

    /// Internal propagators whose removal disconnects the diagram, in the
    /// order of [`edges`](Self::edges).
    ///
    /// # Errors
    /// Rejects malformed or disconnected diagrams.
    pub fn bridges(&self) -> Result<Vec<Edge>, GraphError> {
        self.check()?;
        let mut numbers = self.bridge_numbers();
        numbers.sort_unstable();
        Ok(numbers.into_iter().map(|b| self.edge(b)).collect())
    }

    /// Properties of the diagram without computing its canonical form.
    ///
    /// # Errors
    /// Rejects malformed or disconnected diagrams.
    pub fn classify(&self) -> Result<Class, GraphError> {
        self.check()?;
        Ok(self.class())
    }

    /// Requires intact ports. Connectivity is what this determines.
    fn search(&self, removed: Option<usize>) -> Search {
        let n = self.next.len();
        let mut previous = vec![UNSEEN; n];
        for (v, &w) in self.next.iter().enumerate() {
            if w < n {
                previous[w] = v;
            }
        }
        let mut found = Search {
            order: Vec::with_capacity(n),
            rank: vec![UNSEEN; n],
            parent: vec![0; n],
            link: vec![UNSEEN; n],
        };
        found.order.push(0);
        found.rank[0] = 0;
        let mut at = 0;
        while let Some(&v) = found.order.get(at) {
            at += 1;
            let (back, across) = (previous[v], self.photon[v]);
            for (w, number) in [(self.next[v], v), (back, back), (across, n + v.min(across))] {
                if w < n && found.rank[w] == UNSEEN && removed != Some(number) {
                    found.rank[w] = found.order.len();
                    found.parent[w] = v;
                    found.link[w] = number;
                    found.order.push(w);
                }
            }
        }
        found
    }

    /// Every edge outside a spanning tree covers the tree path between its
    /// ends. The bridges are the tree edges that remain uncovered.
    fn bridge_numbers(&self) -> Vec<usize> {
        // Follow covered edges towards the root, halving the path.
        fn top(up: &mut [usize], mut v: usize) -> usize {
            while up[v] != v {
                up[v] = up[up[v]];
                v = up[v];
            }
            v
        }

        let tree = self.search(None);
        let mut up: Vec<usize> = (0..self.next.len()).collect();
        for (number, a, b) in self.numbered() {
            if tree.link[a] == number || tree.link[b] == number {
                continue;
            }
            let (mut a, mut b) = (top(&mut up, a), top(&mut up, b));
            while a != b {
                // The later vertex is not an ancestor of the other one.
                if tree.rank[a] < tree.rank[b] {
                    std::mem::swap(&mut a, &mut b);
                }
                up[a] = tree.parent[a];
                a = top(&mut up, a);
            }
        }
        let uncovered = tree.order.iter().skip(1).filter(|&&v| up[v] == v);
        uncovered.map(|&v| tree.link[v]).collect()
    }

    fn class(&self) -> Class {
        let n = self.next.len();
        let mut seen = vec![false; n];
        let mut follow = |mut v: usize| {
            let mut length = 0;
            while v < n && !seen[v] {
                seen[v] = true;
                length += 1;
                v = self.next[v];
            }
            (v, length)
        };
        let (outgoing, paths): (Vec<_>, Vec<_>) = self
            .incoming
            .iter()
            .map(|&start| follow(start))
            .map(|(end, length)| (end - n, length))
            .unzip();
        let mut cycles: Vec<usize> = (0..n)
            .map(|v| follow(v).1)
            .filter(|&length| length > 0)
            .collect();
        cycles.sort_unstable();
        let crossed = parity(outgoing.iter().copied()).expect("lines end at distinct labels");
        Class {
            negative: crossed ^ (cycles.len() % 2 == 1),
            loops: self.numbered().count() + 1 - n,
            one_pi: self.bridge_numbers().is_empty(),
            outgoing,
            paths,
            cycles,
        }
    }

    /// The same sign without following any line. A vertex contributes
    /// `ψ̄ψ = -ψψ̄`, and the pairing of all `ψ` with all `ψ̄` contributes the
    /// parity of the permutation taking each propagator to the next one.
    fn contraction_sign(&self) -> Option<bool> {
        let (n, fermions) = (self.next.len(), self.incoming.len());
        let targets = (0..n + fermions).map(|i| match i.checked_sub(fermions) {
            None => self.incoming[i],
            Some(v) => self.next[v],
        });
        let successor = |w: usize| if w < n { w + fermions } else { w - n };
        Some(parity(targets.map(successor))? ^ (n % 2 == 1))
    }

    /// The vertex with the first external label. It is the only root needed.
    fn anchor(&self) -> Option<usize> {
        let n = self.next.len();
        let photon = || self.photon.iter().position(|&target| target == n);
        self.incoming.first().copied().or_else(photon)
    }

    /// The symmetry taking vertex zero to `root`. Without external legs the
    /// two outgoing ports lead from vertex zero to every other vertex.
    fn symmetry(&self, root: usize) -> Option<Vec<usize>> {
        let n = self.next.len();
        if self.anchor().is_some() {
            return (root == 0).then(|| (0..n).collect());
        }
        let mut image = vec![UNSEEN; n];
        image[0] = root;
        let mut pending = vec![0];
        while let Some(v) = pending.pop() {
            for port in [&self.next, &self.photon] {
                let (from, to) = (port[v], port[image[v]]);
                if image[from] == UNSEEN {
                    image[from] = to;
                    pending.push(from);
                } else if image[from] != to {
                    return None;
                }
            }
        }
        Some(image)
    }
}

/// Numbers the vertices along the fermion flow, reusing its two tables.
struct Tracer<'a> {
    graph: &'a Graph,
    /// Input vertices in canonical order.
    order: Vec<usize>,
    /// Canonical number of each input vertex.
    image: Vec<usize>,
}

impl<'a> Tracer<'a> {
    fn new(graph: &'a Graph) -> Self {
        let n = graph.vertices();
        Self {
            graph,
            order: Vec::with_capacity(n),
            image: vec![UNSEEN; n],
        }
    }

    /// Numbers the rest of the line through `v`.
    fn lay(&mut self, mut v: usize) {
        while self.image.get(v) == Some(&UNSEEN) {
            self.image[v] = self.order.len();
            self.order.push(v);
            v = self.graph.next[v];
        }
    }

    fn run(&mut self, root: usize) {
        self.order.clear();
        self.image.fill(UNSEEN);
        for &start in &self.graph.incoming {
            self.lay(start);
        }
        self.lay(root);
        let mut at = 0;
        while let Some(&v) = self.order.get(at) {
            self.lay(self.graph.photon[v]);
            at += 1;
        }
    }

    /// One field of the renumbered diagram.
    fn read<'b>(&'b self, port: &'b [usize]) -> impl Iterator<Item = usize> + 'b {
        self.order.iter().map(|&v| self.port(port[v]))
    }

    fn port(&self, target: usize) -> usize {
        self.image.get(target).copied().unwrap_or(target)
    }

    /// Compares with a graph on the same legs. For these `incoming` agrees.
    fn compare(&self, other: &Graph) -> Ordering {
        self.read(&self.graph.next)
            .cmp(other.next.iter().copied())
            .then_with(|| {
                self.read(&self.graph.photon)
                    .cmp(other.photon.iter().copied())
            })
    }

    fn graph(&self) -> Graph {
        Graph {
            incoming: self.graph.incoming.iter().map(|&v| self.port(v)).collect(),
            next: self.read(&self.graph.next).collect(),
            photon: self.read(&self.graph.photon).collect(),
        }
    }
}

/// Finds the canonical numbering, all symmetries and the classification.
///
/// Two diagrams have the same canonical `graph` exactly when a permutation of
/// the vertices takes one to the other without moving an external label.
/// One traversal takes `O(n)` steps. External legs fix its root, while a
/// vacuum diagram needs all `n` roots.
///
/// # Errors
/// Rejects malformed or disconnected diagrams.
pub fn canonicalise(graph: &Graph) -> Result<Canonical, GraphError> {
    graph.check()?;
    let roots = match graph.anchor() {
        Some(v) => v..v + 1,
        None => 0..graph.vertices(),
    };
    let mut tracer = Tracer::new(graph);
    tracer.run(roots.start);
    let mut least = tracer.graph();
    let mut image = tracer.image.clone();
    let mut ties = vec![roots.start];
    for root in roots.skip(1) {
        tracer.run(root);
        match tracer.compare(&least) {
            Ordering::Less => {
                least = tracer.graph();
                image.copy_from_slice(&tracer.image);
                ties.clear();
                ties.push(root);
            }
            Ordering::Equal => ties.push(root),
            Ordering::Greater => {}
        }
    }
    let mut orbit: Vec<usize> = ties.into_iter().map(|root| image[root]).collect();
    orbit.sort_unstable();
    Ok(Canonical {
        class: least.class(),
        graph: least,
        image,
        order: orbit.len(),
        orbit,
    })
}

impl Canonical {
    /// All symmetries of the canonical diagram. Entry `v` of a permutation is
    /// the image of vertex `v`. They are listed in the order of
    /// [`orbit`](Self::orbit), starting with the identity.
    ///
    /// # Panics
    /// Panics if the public fields were changed to an invalid certificate.
    pub fn symmetries(&self) -> impl Iterator<Item = Vec<usize>> + '_ {
        self.orbit.iter().map(|&root| {
            self.graph
                .symmetry(root)
                .expect("orbit entries give symmetries")
        })
    }

    /// Carries the input of `self` to the input of `other`, or returns `None`
    /// if they are different diagrams or an image is not a permutation.
    /// Any other such map differs by a symmetry. Use [`Self::verify`] to
    /// bind these certificates to their inputs before composing them.
    pub fn transporter(&self, other: &Self) -> Option<Vec<usize>> {
        let n = self.graph.vertices();
        if self.graph != other.graph || self.image.len() != n || other.image.len() != n {
            return None;
        }
        if parity(self.image.iter().copied()).is_none()
            || parity(other.image.iter().copied()).is_none()
        {
            return None;
        }
        let mut inverse = vec![0; other.image.len()];
        for (v, &w) in other.image.iter().enumerate() {
            inverse[w] = v;
        }
        Some(self.image.iter().map(|&w| inverse[w]).collect())
    }

    /// Checks every field against the diagram it was computed from.
    ///
    /// The transport is tested port by port. The symmetries are decided by
    /// propagating the image of vertex zero, irreducibility by cutting each
    /// propagator in turn and the sign from the contraction of all fields.
    /// None of these uses the method of [`canonicalise`]. The open lines and
    /// loops are followed again on the input, and leastness is tested by
    /// repeating the traversals. The time is `O(n²)`.
    ///
    /// # Errors
    /// Returns the first claim that fails.
    pub fn verify(&self, input: &Graph) -> Result<(), CertificateError> {
        input.check()?;
        let transported = input.relabel(&self.image);
        if transported.as_ref() != Ok(&self.graph) {
            return Err(CertificateError::Transport);
        }

        let n = self.graph.vertices();
        let mut tracer = Tracer::new(&self.graph);
        let roots = match self.graph.anchor() {
            Some(v) => v..v + 1,
            None => 0..n,
        };
        let first = roots.start;
        for root in roots {
            tracer.run(root);
            // The first traversal must reproduce the diagram itself.
            let order = tracer.compare(&self.graph);
            if order == Ordering::Less || (root == first && order == Ordering::Greater) {
                return Err(CertificateError::NotLeast { root });
            }
        }

        let mut claimed = self.orbit.iter().copied().peekable();
        for root in 0..n {
            let expected = claimed.next_if_eq(&root).is_some();
            if self.graph.symmetry(root).is_some() != expected {
                return Err(CertificateError::Symmetry { root });
            }
        }
        if claimed.next().is_some() || self.order != self.orbit.len() {
            return Err(CertificateError::Symmetry { root: 0 });
        }

        // For a vacuum diagram there can be several valid transports to
        // the least code. Their preimages of 0 are the inverse image of
        // the verified orbit. The first such vertex must map to 0.
        if let Some(root) = self
            .image
            .iter()
            .take_while(|&&v| v != 0)
            .position(|v| self.orbit.binary_search(v).is_ok())
        {
            return Err(CertificateError::EarlierRoot { root });
        }

        let connected = |(number, _, _)| input.search(Some(number)).order.len() == n;
        if self.class != input.class()
            || Some(self.class.negative) != input.contraction_sign()
            || self.class.one_pi != input.numbered().all(connected)
        {
            return Err(CertificateError::Class);
        }
        Ok(())
    }
}
