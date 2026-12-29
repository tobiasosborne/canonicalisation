//! Orderly generation by rows of the upper triangle. Equal columns of the
//! prefix form cells. Only the descending refinement of each cell can win.
//! A competing labelling sleeps until the row it next needs becomes known.

use super::{Error, MAX_DEGREE as N};
use std::cmp::Ordering;

type Perm = [u8; N];
type Rows = [u64; N];

fn shift(j: usize) -> usize {
    3 * (N - 1 - j)
}

fn entry(row: u64, j: usize) -> u8 {
    ((row >> shift(j)) & 7) as u8
}

fn identity() -> Perm {
    std::array::from_fn(|i| i as u8)
}

fn factorial(k: usize) -> u128 {
    (2..=k as u128).product()
}

/// Canonical block diagonal adjacency matrix with symmetry witnesses.
/// Connected components are in descending order of (size, upper triangle).
/// Within a connected component the upper triangle is lexicographically
/// greatest, reading rows and counting each loop once.
#[derive(Clone, Debug)]
pub struct Topology {
    n: usize,
    components: usize,
    rows: Rows,
    vertex_order: u128,
    // All nonidentity ties per connected block, plus adjacent equal-block swaps.
    pub(super) symmetries: Vec<Perm>,
}

impl Topology {
    fn empty() -> Self {
        Self {
            n: 0,
            components: 0,
            rows: [0; N],
            vertex_order: 1,
            symmetries: Vec::new(),
        }
    }

    /// Reopen an exported topology without enumerating the atlas. This
    /// preserves the flag order on which its basis masks are defined.
    ///
    /// # Errors
    /// Rejects oversized degrees, malformed upper triangles and triangles
    /// that would have to be relabelled to match this atlas.
    pub fn from_triangle(n: usize, triangle: &[u8]) -> Result<Self, Error> {
        if n > N {
            return Err(Error::Degree(n));
        }
        let expected = n * (n + 1) / 2;
        if triangle.len() != expected {
            return Err(Error::TriangleLength {
                expected,
                actual: triangle.len(),
            });
        }
        let mut degree = [0usize; N];
        let mut raw = Self::empty();
        raw.n = n;
        let positions = (0..n).flat_map(|i| (i..n).map(move |j| (i, j)));
        for ((i, j), &m) in positions.zip(triangle) {
            degree[i] += usize::from(m);
            degree[j] += usize::from(m);
            // Oversized entries will fail the degree check. Never let
            // them spill into neighbouring packed fields.
            if m <= 4 {
                raw.rows[i] |= u64::from(m) << shift(j);
                raw.rows[j] |= u64::from(m) << shift(i);
            }
        }
        for (vertex, &actual) in degree[..n].iter().enumerate() {
            if actual != 4 {
                return Err(Error::Valence { vertex, actual });
            }
        }
        let (graph, _) = canonicalise(&raw.mates())?;
        if graph.rows != raw.rows {
            return Err(Error::NoncanonicalTriangle);
        }
        Ok(graph)
    }

    /// Number of quartic vertices.
    pub fn degree(&self) -> usize {
        self.n
    }

    /// Number of connected components, including isolated double loops.
    pub fn components(&self) -> usize {
        self.components
    }

    /// Upper triangle in row order, including each diagonal entry (loop count).
    pub fn triangle(&self) -> impl Iterator<Item = u8> + '_ {
        (0..self.n).flat_map(move |i| (i..self.n).map(move |j| entry(self.rows[i], j)))
    }

    /// Order of the vertex permutation group before lifting to flags.
    pub fn vertex_order(&self) -> u128 {
        self.vertex_order
    }

    /// Full scalar automorphism order. Includes parallel edge permutations,
    /// loop permutations, independent loop reversals and component exchanges.
    pub fn flag_order(&self) -> u128 {
        let mut order = self.vertex_order;
        for i in 0..self.n {
            order <<= entry(self.rows[i], i);
            for j in i..self.n {
                order *= factorial(entry(self.rows[i], j) as usize);
            }
        }
        order
    }

    /// Number of distinct mate words on labelled flags in this class.
    pub fn orbit_size(&self) -> u128 {
        let group = factorial(self.n) * 24_u128.pow(self.n as u32);
        let order = self.flag_order();
        assert_eq!(group % order, 0);
        group / order
    }

    /// Representative with neighbours sorted by vertex, loops consecutive,
    /// and parallel edges matched in the same order at their two ends.
    pub fn mates(&self) -> Vec<usize> {
        let mut mates = vec![0; 4 * self.n];
        let mut next = std::array::from_fn::<_, N, _>(|i| 4 * i);
        for i in 0..self.n {
            for j in i..self.n {
                for _ in 0..entry(self.rows[i], j) {
                    let a = next[i];
                    next[i] += 1;
                    let b = next[j];
                    next[j] += 1;
                    mates[a] = b;
                    mates[b] = a;
                }
            }
        }
        mates
    }

    /// Generating flag permutations in pushforward convention, including
    /// the entire kernel of the map to vertex automorphisms.
    pub fn flag_generators(&self) -> Vec<Vec<usize>> {
        let mates = self.mates();
        let id = (0..mates.len()).collect::<Vec<_>>();
        let mut gens = Vec::new();
        for (i, &j) in mates.iter().enumerate() {
            if i > j {
                continue;
            }
            if i / 4 == j / 4 {
                let mut swap = id.clone();
                swap.swap(i, j);
                gens.push(swap);
            }
            if i % 4 != 0 && mates[i - 1] / 4 == j / 4 {
                let k = if i / 4 == j / 4 { i - 2 } else { i - 1 };
                let mut exchange = id.clone();
                exchange.swap(k, i);
                exchange.swap(mates[k], j);
                gens.push(exchange);
            }
        }
        // Representatives of the first moved vertex and its image
        // generate the whole group inside a connected block. Exchanges
        // move that vertex outside its block and have distinct keys.
        let mut seen = [0u16; N];
        for p in &self.symmetries {
            if let Some(i) = (0..self.n).find(|&i| p[i] as usize != i) {
                let key = 1 << p[i];
                if seen[i] & key == 0 {
                    seen[i] |= key;
                    gens.push(lift(&mates, &mates, p));
                }
            }
        }
        gens
    }

    fn append(&mut self, other: &Self, copies: usize) {
        let start = self.n;
        for i in 0..other.n {
            self.rows[start + i] = other.rows[i] >> (3 * start);
        }
        self.n += other.n;
        self.components += 1;
        self.vertex_order *= other.vertex_order * copies as u128;
        for g in &other.symmetries {
            let mut p = identity();
            for i in 0..other.n {
                p[start + i] = start as u8 + g[i];
            }
            self.symmetries.push(p);
        }
        if copies > 1 {
            let mut p = identity();
            for i in start..self.n {
                p.swap(i, i - other.n);
            }
            self.symmetries.push(p);
        }
    }
}

// Given a vertex isomorphism, match unused edges between the required
// endpoints. Loop orientation and the choice among parallel edges are free.
fn lift(input: &[usize], target: &[usize], p: &Perm) -> Vec<usize> {
    let mut transport = vec![0; input.len()];
    let mut used = 0u64;
    for (i, &j) in input.iter().enumerate() {
        if i > j {
            continue;
        }
        let a = 4 * p[i / 4] as usize;
        let b = p[j / 4] as usize;
        let k = (a..a + 4)
            .find(|&k| used & (1 << k) == 0 && target[k] / 4 == b)
            .expect("vertex isomorphism must lift");
        transport[i] = k;
        transport[j] = target[k];
        used |= (1 << k) | (1 << target[k]);
    }
    transport
}

#[derive(Clone, Copy)]
struct Prefix {
    // Original vertex at each chosen position. Remaining positions are cells.
    vertices: Perm,
    depth: usize,
    cells: [u16; N],
    count: usize,
}

impl Prefix {
    fn new(mask: u16) -> Self {
        let mut cells = [0; N];
        cells[0] = mask;
        Self {
            vertices: identity(),
            depth: 0,
            cells,
            count: 1,
        }
    }

    // Return the maximal new row with this pivot, and *all* maximising
    // suffix orders in the form of a new partition.
    fn extend(&self, v: usize, row: u64) -> (u64, Self) {
        let mut child = *self;
        child.vertices[self.depth] = v as u8;
        child.depth += 1;
        child.count = 0;
        let mut key = u64::from(entry(row, v)) << shift(self.depth);
        let mut k = child.depth;
        for &mask in &self.cells[..self.count] {
            let mut bucket = [0u16; 5];
            for w in bits(mask & !(1 << v)) {
                bucket[entry(row, w) as usize] |= 1 << w;
            }
            for (m, &cell) in bucket.iter().enumerate().rev() {
                if cell == 0 {
                    continue;
                }
                child.cells[child.count] = cell;
                child.count += 1;
                let end = k + cell.count_ones() as usize;
                if m != 0 {
                    for j in k..end {
                        key |= (m as u64) << shift(j);
                    }
                }
                k = end;
            }
        }
        (key, child)
    }
}

fn bits(mut mask: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(i)
    })
}

// General canonical labelling is only needed for external input.
#[derive(Default)]
struct Maximum {
    key: Rows,
    orders: Vec<Perm>,
}

impl Maximum {
    fn seek(&mut self, rows: &Rows, prefix: Prefix) {
        if prefix.count == 0 {
            self.orders.push(prefix.vertices);
            return;
        }
        for v in bits(prefix.cells[0]) {
            let (key, child) = prefix.extend(v, rows[v]);
            match key.cmp(&self.key[prefix.depth]) {
                Ordering::Less => continue,
                Ordering::Greater => {
                    self.orders.clear();
                    self.key[prefix.depth] = key;
                    self.key[child.depth..].fill(0);
                }
                Ordering::Equal => {}
            }
            self.seek(rows, child);
        }
    }

    fn block(&self, n: usize) -> Topology {
        let mut inverse = identity();
        for i in 0..n {
            inverse[self.orders[0][i] as usize] = i as u8;
        }
        let mut graph = Topology::empty();
        graph.n = n;
        graph.components = 1;
        graph.vertex_order = self.orders.len() as u128;
        for i in 0..n {
            for j in i..n {
                let m = u64::from(entry(self.key[i], j));
                graph.rows[i] |= m << shift(j);
                graph.rows[j] |= m << shift(i);
            }
        }
        for order in &self.orders[1..] {
            let mut p = identity();
            for i in 0..n {
                p[i] = inverse[order[i] as usize];
            }
            graph.symmetries.push(p);
        }
        graph
    }
}

/// Canonicalise a mate word. Returns the topology and one pushforward of
/// input flags to [`Topology::mates`]. Different lifts give the same class.
///
/// # Errors
/// Rejects invalid mate words and degrees above [`super::MAX_DEGREE`].
pub fn canonicalise(input: &[usize]) -> Result<(Topology, Vec<usize>), Error> {
    if input.len() % 4 != 0 {
        return Err(Error::Length(input.len()));
    }
    let n = input.len() / 4;
    if n > N {
        return Err(Error::Degree(n));
    }
    let mut rows = [0; N];
    for (i, &j) in input.iter().enumerate() {
        if j == i || input.get(j) != Some(&i) {
            return Err(Error::Mate(i));
        }
        if i < j || i / 4 != j / 4 {
            rows[i / 4] += 1 << shift(j / 4);
        }
    }
    let mut unused = (1u16 << n) - 1;
    let mut blocks = Vec::new();
    while unused != 0 {
        let mut todo = 1u16 << unused.trailing_zeros();
        let mut mask = 0;
        while todo != 0 {
            let v = todo.trailing_zeros() as usize;
            mask |= 1 << v;
            todo &= todo - 1;
            for j in 0..n {
                if entry(rows[v], j) != 0 {
                    todo |= (1 << j) & !mask;
                }
            }
        }
        let mut best = Maximum::default();
        best.seek(&rows, Prefix::new(mask));
        blocks.push((best.block(mask.count_ones() as usize), best.orders[0]));
        unused &= !mask;
    }
    blocks.sort_by_key(|(b, _)| std::cmp::Reverse((b.n, b.rows)));
    let mut graph = Topology::empty();
    let mut p = identity();
    let mut copies = 0;
    for (index, (b, order)) in blocks.iter().enumerate() {
        copies = if index > 0 && blocks[index - 1].0.rows == b.rows {
            copies + 1
        } else {
            1
        };
        for i in 0..b.n {
            p[order[i] as usize] = (graph.n + i) as u8;
        }
        graph.append(b, copies);
    }
    let transport = lift(input, &graph.mates(), &p);
    Ok((graph, transport))
}

struct Generator<'a> {
    graph: Topology,
    keys: Rows,
    rest: [u8; N],
    waiting: [Vec<Prefix>; N],
    emit: &'a mut dyn FnMut(&Topology),
}

impl Generator<'_> {
    // All earlier competing rows tied. When the next original vertex is
    // unknown, suspend on exactly that vertex. Only a strictly better
    // prefix can discard a branch of the generator.
    fn competes(&mut self, prefix: Prefix, v: usize, known: usize) -> bool {
        let (key, child) = prefix.extend(v, self.graph.rows[v]);
        match key.cmp(&self.keys[prefix.depth]) {
            Ordering::Greater => return true,
            Ordering::Less => return false,
            Ordering::Equal => {}
        }
        if child.count == 0 {
            self.graph.symmetries.push(child.vertices);
        } else {
            for w in bits(child.cells[0]) {
                if w > known {
                    self.waiting[w].push(child);
                } else if self.competes(child, w, known) {
                    return true;
                }
            }
        }
        false
    }

    fn complete_row(&mut self, prefix: Prefix) {
        let k = prefix.depth;
        let n = self.graph.n;
        // The first unused vertex has an edge to the prefix whenever
        // there is such an edge, by descending order within cells.
        if k + 1 < n && self.rest[k + 1] == 4 {
            return;
        }
        let sizes: [usize; N] = std::array::from_fn(|i| self.waiting[i].len());
        self.keys[k] = self.graph.rows[k] & ((1 << (shift(k) + 3)) - 1);
        for i in 0..sizes[k] {
            if self.competes(self.waiting[k][i], k, k) {
                self.restore(k, &sizes);
                return;
            }
        }
        if k + 1 == n {
            self.graph.vertex_order = 1 + self.graph.symmetries.len() as u128;
            (self.emit)(&self.graph);
        } else {
            // The first position at which a competitor leaves the
            // identity. All other pivots in this cell are still unknown.
            for v in bits(prefix.cells[0] & !(1 << k)) {
                self.waiting[v].push(prefix);
            }
            let (key, child) = prefix.extend(k, self.graph.rows[k]);
            debug_assert_eq!(key, self.keys[k]);
            self.row(child);
        }
        self.restore(k, &sizes);
    }

    fn restore(&mut self, k: usize, sizes: &[usize; N]) {
        self.graph.symmetries.clear();
        for (stack, &size) in self.waiting[k + 1..].iter_mut().zip(&sizes[k + 1..]) {
            stack.truncate(size);
        }
    }

    fn row(&mut self, prefix: Prefix) {
        let k = prefix.depth;
        let mut starts = 1 << (k + 1);
        for cell in &prefix.cells[..prefix.count] {
            starts |= 1 << cell.trailing_zeros();
        }
        let max_loops = if k == 0 { 2 } else { entry(self.keys[0], 0) };
        let max_edge = if k != 0 && max_loops == 0 {
            entry(self.keys[0], 1)
        } else {
            4
        };
        let available = self.rest[k];
        for loops in (0..=max_loops.min(available / 2)).rev() {
            self.graph.rows[k] += u64::from(loops) << shift(k);
            self.edges(prefix, starts, k + 1, available - 2 * loops, max_edge);
            self.graph.rows[k] -= u64::from(loops) << shift(k);
        }
    }

    fn edges(&mut self, prefix: Prefix, starts: u16, from: usize, left: u8, cap: u8) {
        if left == 0 {
            self.complete_row(prefix);
            return;
        }
        let k = prefix.depth;
        for j in from..self.graph.n {
            let m = entry(self.graph.rows[k], j);
            if self.rest[j] == 0 || m == cap {
                continue;
            }
            if starts & (1 << j) == 0 && m == entry(self.graph.rows[k], j - 1) {
                continue;
            }
            self.graph.rows[k] += 1 << shift(j);
            self.graph.rows[j] += 1 << shift(k);
            self.rest[j] -= 1;
            self.edges(prefix, starts, j, left - 1, cap);
            self.rest[j] += 1;
            self.graph.rows[j] -= 1 << shift(k);
            self.graph.rows[k] -= 1 << shift(j);
        }
    }
}

fn connected(n: usize, emit: &mut dyn FnMut(&Topology)) {
    let mut graph = Topology::empty();
    graph.n = n;
    graph.components = 1;
    let mut generator = Generator {
        graph,
        keys: [0; N],
        rest: [4; N],
        waiting: std::array::from_fn(|_| Vec::new()),
        emit,
    };
    generator.row(Prefix::new((1 << n) - 1));
}

// Only blocks up to half the total size ever have to be cached.
fn suffixes(
    graph: &mut Topology,
    remaining: usize,
    cache: &[Topology],
    previous_copies: usize,
    emit: &mut dyn FnMut(&Topology),
) {
    if remaining == 0 {
        emit(graph);
        return;
    }
    let start = graph.n;
    let order = graph.vertex_order;
    let generators = graph.symmetries.len();
    let first = cache.partition_point(|g| g.n > remaining);
    for (i, block) in cache.iter().enumerate().skip(first) {
        let copies = if i == 0 { previous_copies + 1 } else { 1 };
        graph.append(block, copies);
        suffixes(graph, remaining - block.n, &cache[i..], copies, emit);
        graph.rows[start..graph.n].fill(0);
        graph.symmetries.truncate(generators);
        graph.n = start;
        graph.components -= 1;
        graph.vertex_order = order;
    }
}

/// Stream one canonical representative of every degree-`n` topology,
/// including disconnected diagrams. The callback may clone a topology
/// if it needs to keep it. The order of emission is unspecified.
///
/// # Errors
/// Returns [`Error::Degree`] without calling `emit` above [`super::MAX_DEGREE`].
pub fn visit(n: usize, mut emit: impl FnMut(&Topology)) -> Result<(), Error> {
    if n > N {
        return Err(Error::Degree(n));
    }
    let mut cache = Vec::new();
    for k in 1..=n / 2 {
        connected(k, &mut |g| cache.push(g.clone()));
    }
    cache.sort_by_key(|g| std::cmp::Reverse((g.n, g.rows)));
    suffixes(&mut Topology::empty(), n, &cache, 0, &mut emit);
    for k in n / 2 + 1..=n {
        connected(k, &mut |g| {
            if k == n {
                emit(g);
            } else {
                suffixes(&mut g.clone(), n - k, &cache, 0, &mut emit);
            }
        });
    }
    Ok(())
}
