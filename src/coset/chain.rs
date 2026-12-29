//! Stabiliser chains whose base order can be changed while a search runs.
//!
//! Every permutation is a dense table of point pushforwards and products act
//! in written order. Level `k` belongs to the subgroup fixing the first `k`
//! points of the order. It stores an orbit only if that subgroup moves its
//! base point, along with the inverse of one representative per orbit point.
//!
//! The first chain is closed by the deterministic Schreier argument, which
//! determines the exact group order. Later base changes know the order they
//! have to reach, so they can stop as soon as the orbit lengths multiply to it.

/// Dense point images.
pub(super) type Images = Box<[u32]>;

const MISSING: u32 = u32::MAX;

pub(super) fn identity(degree: usize) -> Images {
    (0..degree as u32).collect()
}

/// Applies `first`, then `second`.
pub(super) fn then(first: &[u32], second: &[u32]) -> Images {
    first.iter().map(|&point| second[point as usize]).collect()
}

/// Applies `first`, then the inverse of `second`.
pub(super) fn then_inverse(first: &[u32], second: &[u32]) -> Images {
    then(first, &inverse(second))
}

pub(super) fn inverse(images: &[u32]) -> Images {
    let mut result = vec![0; images.len()].into_boxed_slice();
    for (point, &image) in images.iter().enumerate() {
        result[image as usize] = point as u32;
    }
    result
}

/// One factor in the derivation of a strong generator.
#[derive(Clone, Copy, Debug)]
pub(super) enum Factor {
    /// An input generator.
    Input(u32),
    /// An earlier strong generator.
    Strong(u32),
    /// The representative of an orbit entry at a level.
    Representative(u32, u32),
    /// The inverse of such a representative.
    Inverse(u32, u32),
}

#[derive(Clone, Debug)]
pub(super) struct Strong {
    pub(super) images: Images,
    /// Level of the first base point moved by this generator.
    pub(super) depth: usize,
    /// Its value as a product. Base changes leave this empty.
    pub(super) derivation: Vec<Factor>,
}

/// The orbit of a base point, in discovery order with the base point first.
#[derive(Clone, Debug)]
pub(super) struct Orbit {
    pub(super) points: Vec<u32>,
    index: Images,
    // One table per orbit point, each sending that point to the base.
    inverses: Vec<u32>,
    /// Parent entry and generator that discovered each later point.
    pub(super) edges: Vec<(u32, u32)>,
}

impl Orbit {
    fn new(base: u32, degree: usize) -> Self {
        let mut index = vec![MISSING; degree].into_boxed_slice();
        index[base as usize] = 0;
        Self {
            points: vec![base],
            index,
            inverses: (0..degree as u32).collect(),
            edges: Vec::new(),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.points.len()
    }

    pub(super) fn position(&self, point: u32) -> Option<usize> {
        let index = self.index[point as usize];
        (index != MISSING).then_some(index as usize)
    }

    /// The permutation taking orbit entry `entry` to the base point.
    pub(super) fn inverse(&self, entry: usize) -> &[u32] {
        let degree = self.index.len();
        &self.inverses[entry * degree..(entry + 1) * degree]
    }

    /// Discovers the image of an entry under generator `name`.
    fn discover(&mut self, from: usize, name: u32, images: &[u32]) {
        let point = images[self.points[from] as usize];
        if self.index[point as usize] != MISSING {
            return;
        }
        self.index[point as usize] = self.points.len() as u32;
        self.points.push(point);
        self.edges.push((from as u32, name));

        // Invert the representative r_from · g one table entry at a time.
        let degree = self.index.len();
        let start = self.inverses.len();
        self.inverses.resize(start + degree, 0);
        let (known, new) = self.inverses.split_at_mut(start);
        let parent = &known[from * degree..(from + 1) * degree];
        for (&image, &value) in images.iter().zip(parent) {
            new[image as usize] = value;
        }
    }

    /// Closes a new orbit breadth first under all supplied generators.
    fn close<'a>(
        base: u32,
        degree: usize,
        generators: impl Iterator<Item = &'a [u32]> + Clone,
    ) -> Self {
        let mut orbit = Self::new(base, degree);
        let mut from = 0;
        while from < orbit.len() {
            for (name, images) in generators.clone().enumerate() {
                orbit.discover(from, name as u32, images);
            }
            from += 1;
        }
        orbit
    }
}

/// A deterministic source for the base changes. Its values never affect
/// correctness, since every rebuilt chain has to reach a known order.
#[derive(Clone, Debug)]
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 32) as usize % bound
    }
}

#[derive(Clone, Debug)]
pub(super) struct Chain {
    /// All points, in base order.
    pub(super) order: Vec<u32>,
    rank: Vec<u32>,
    pub(super) orbits: Vec<Option<Box<Orbit>>>,
    pub(super) strong: Vec<Strong>,
    random: Random,
}

impl Chain {
    fn trivial(order: Vec<u32>) -> Self {
        let mut rank = vec![0; order.len()];
        for (position, &point) in order.iter().enumerate() {
            rank[point as usize] = position as u32;
        }
        Self {
            orbits: vec![None; order.len()],
            order,
            rank,
            strong: Vec::new(),
            random: Random(0x9e37_79b9_7f4a_7c15),
        }
    }

    /// Builds the chain of the generated group for this base order.
    ///
    /// If `orbit_lengths` gives the length at every level, the search for
    /// relations stops at each level whose suffix has already reached them.
    pub(super) fn build(
        order: Vec<u32>,
        generators: &[Images],
        orbit_lengths: Option<&[usize]>,
    ) -> Self {
        let mut chain = Self::trivial(order);
        for (index, generator) in generators.iter().enumerate() {
            let mut residue = generator.clone();
            let mut derivation = vec![Factor::Input(index as u32)];
            if let Some(depth) = chain.sift(0, &mut residue, &mut derivation) {
                chain.insert(0, depth, residue, derivation);
            }
        }
        chain.saturate(0, orbit_lengths);
        chain
    }

    pub(super) fn degree(&self) -> usize {
        self.order.len()
    }

    /// The position of a point in the base order.
    pub(super) fn rank(&self, point: u32) -> usize {
        self.rank[point as usize] as usize
    }

    /// Generators of the subgroup fixing the first `depth` points of the order.
    pub(super) fn residual(&self, depth: usize) -> impl Iterator<Item = &[u32]> + Clone {
        self.strong
            .iter()
            .filter(move |strong| strong.depth >= depth)
            .map(|strong| &*strong.images)
    }

    /// The length of each level's orbit, including the trivial ones.
    pub(super) fn orbit_lengths(&self) -> Vec<usize> {
        self.orbits
            .iter()
            .map(|orbit| orbit.as_ref().map_or(1, |orbit| orbit.len()))
            .collect()
    }

    /// Strips representatives on the right and returns the first level that
    /// cannot continue. `None` means that the whole residue became trivial.
    fn sift(
        &self,
        start: usize,
        residue: &mut Images,
        derivation: &mut Vec<Factor>,
    ) -> Option<usize> {
        for (level, &base) in self.order.iter().enumerate().skip(start) {
            let image = residue[base as usize];
            if image == base {
                continue;
            }
            let Some(entry) = self.orbits[level]
                .as_ref()
                .and_then(|orbit| orbit.position(image))
            else {
                return Some(level);
            };
            let strip = self.orbits[level].as_ref()?.inverse(entry);
            for image in residue.iter_mut() {
                *image = strip[*image as usize];
            }
            derivation.push(Factor::Inverse(level as u32, entry as u32));
        }
        None
    }

    /// Adds a generator that first moves the base point at `depth`.
    /// Levels below `start` keep their existing, already closed orbits.
    fn insert(&mut self, start: usize, depth: usize, images: Images, derivation: Vec<Factor>) {
        self.strong.push(Strong {
            images,
            depth,
            derivation,
        });
        let degree = self.degree();
        self.orbits[depth].get_or_insert_with(|| Box::new(Orbit::new(self.order[depth], degree)));
        let newest = self.strong.len() - 1;
        for level in start..=depth {
            let Some(orbit) = &mut self.orbits[level] else {
                continue;
            };
            let known = orbit.len();
            for from in 0..known {
                orbit.discover(from, newest as u32, &self.strong[newest].images);
            }
            let mut from = known;
            while from < orbit.len() {
                for (name, strong) in self.strong.iter().enumerate() {
                    if strong.depth >= level {
                        orbit.discover(from, name as u32, &strong.images);
                    }
                }
                from += 1;
            }
        }
    }

    /// Adds residues of Schreier generators from `start` on until none remain,
    /// or until all levels reach the lengths they are known to have.
    fn saturate(&mut self, start: usize, orbit_lengths: Option<&[usize]>) {
        // Relations already examined, by level and strong generator.
        let mut checked: Vec<Vec<usize>> = vec![Vec::new(); self.degree()];
        let mut level = self.degree();
        while level > start {
            // Every relation at a level is trivial once its suffix is complete.
            let complete = orbit_lengths.is_some_and(|lengths| {
                (level..self.degree())
                    .all(|k| self.orbits[k].as_ref().map_or(1, |orbit| orbit.len()) == lengths[k])
            });
            let residue = if complete {
                None
            } else {
                self.next_relation(start, level - 1, &mut checked[level - 1])
            };
            level = residue.map_or(level - 1, |depth| depth + 1);
        }
    }

    fn next_relation(
        &mut self,
        start: usize,
        level: usize,
        checked: &mut Vec<usize>,
    ) -> Option<usize> {
        let orbit = self.orbits[level].as_ref()?;
        checked.resize(self.strong.len(), 0);
        let mut residue = vec![0; self.degree()].into_boxed_slice();
        for (name, strong) in self.strong.iter().enumerate() {
            if strong.depth < level {
                continue;
            }
            for from in checked[name]..orbit.len() {
                checked[name] = from + 1;
                let to = orbit
                    .position(strong.images[orbit.points[from] as usize])
                    .expect("the orbit is closed under its generators");
                if (from == 0 && to == 0)
                    || (to > 0 && orbit.edges[to - 1] == (from as u32, name as u32))
                {
                    continue;
                }
                // r_from · g · r_to⁻¹, read through the stored inverse of r_from.
                let target = orbit.inverse(to);
                for (&source, &image) in orbit.inverse(from).iter().zip(&strong.images) {
                    residue[source as usize] = target[image as usize];
                }
                let mut derivation = vec![
                    Factor::Representative(level as u32, from as u32),
                    Factor::Strong(name as u32),
                    Factor::Inverse(level as u32, to as u32),
                ];
                if let Some(depth) = self.sift(level + 1, &mut residue, &mut derivation) {
                    self.insert(start, depth, residue, derivation);
                    return Some(depth);
                }
            }
        }
        None
    }

    /// Makes `point` the base at level `at`, keeping all earlier levels.
    ///
    /// The subgroup at level `at` is unchanged. Its known order lets the new
    /// suffix be filled from uniform random elements, with the deterministic
    /// closure as a fallback after an unlikely run of redundant samples.
    pub(super) fn promote(&mut self, at: usize, point: u32) {
        let from = self.rank[point as usize] as usize;
        assert!(from >= at, "a base point cannot be used twice");
        if from == at {
            return;
        }
        let fixed = self
            .residual(at)
            .all(|images| images[point as usize] == point);
        let first = fixed || self.orbits[at..from].iter().all(Option::is_none);
        self.order[at..=from].rotate_right(1);
        for (position, &point) in self.order.iter().enumerate().take(from + 1).skip(at) {
            self.rank[point as usize] = position as u32;
        }
        if first {
            // No relation changes. Either the point is a trivial level or it
            // passes over levels that are trivial themselves.
            self.orbits[at..=from].rotate_right(1);
            for strong in &mut self.strong {
                if strong.depth == from && !fixed {
                    strong.depth = at;
                } else if (at..from).contains(&strong.depth) {
                    strong.depth += 1;
                }
            }
            return;
        }

        let old: Vec<_> = self.orbits[at..].iter_mut().map(Option::take).collect();
        let goal: f64 = old.iter().flatten().map(|orbit| log(orbit.len())).sum();
        let (kept, moved): (Vec<_>, Vec<_>) = std::mem::take(&mut self.strong)
            .into_iter()
            .partition(|strong| strong.depth < at);
        self.strong = kept;
        let mut unused = Vec::new();
        for strong in moved {
            let mut residue = strong.images;
            if let Some(depth) = self.sift(at, &mut residue, &mut unused) {
                self.insert(at, depth, residue, Vec::new());
            }
        }
        // A proper subgroup falls short by at least one point in some orbit.
        // The margin is half the smallest such gap.
        let goal = goal - 0.5 / self.degree() as f64;
        let mut failures = 0;
        while self.orbits[at..]
            .iter()
            .flatten()
            .map(|orbit| log(orbit.len()))
            .sum::<f64>()
            < goal
        {
            if failures == 128 {
                self.saturate(at, None);
                break;
            }
            // The product of the inverses in level order is uniform.
            let mut residue = identity(self.degree());
            for orbit in old.iter().flatten() {
                let step = orbit.inverse(self.random.below(orbit.len()));
                for image in &mut residue {
                    *image = step[*image as usize];
                }
            }
            unused.clear();
            if let Some(depth) = self.sift(at, &mut residue, &mut unused) {
                self.insert(at, depth, residue, Vec::new());
                failures = 0;
            } else {
                failures += 1;
            }
        }
    }
}

fn log(length: usize) -> f64 {
    (length as f64).ln()
}

/// One step in a straight line program over a group's generators.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Step {
    /// The product of two earlier elements, in written order.
    Product(u32, u32),
    /// The first element followed by the inverse of the second.
    Quotient(u32, u32),
}

/// A nontrivial level in a replayable chain.
#[derive(Clone, Debug)]
pub(super) struct Level {
    pub(super) base: u32,
    /// The residual group is generated by this many strong generators.
    pub(super) generators: usize,
    pub(super) orbit: Orbit,
}

/// A small strong generating set with breadth-first orbit trees.
///
/// Strong generators are sorted from the deepest level outwards, so each
/// residual group is generated by a prefix. The program derives them from the
/// input generators, with element zero as the identity.
#[derive(Clone, Debug)]
pub(super) struct Presentation {
    pub(super) program: Vec<Step>,
    pub(super) strong_ids: Vec<u32>,
    pub(super) strong: Vec<Images>,
    pub(super) levels: Vec<Level>,
}

impl Presentation {
    /// Selects strong generators from a chain made by [`Chain::build`].
    pub(super) fn new(chain: &Chain, generator_count: usize) -> Self {
        let mut selected: Vec<usize> = Vec::new();
        let mut levels = Vec::new();
        for (depth, full) in chain.orbits.iter().enumerate().rev() {
            let Some(full) = full else { continue };
            let base = chain.order[depth];
            let mut orbit = OrbitSet::new(base, chain.degree());
            orbit.extend(chain, &selected);
            while orbit.points.len() < full.len() {
                // The deeper group already lies in the span of the selection.
                // Only generators that move this base point can enlarge the orbit.
                let (_, best) = chain
                    .strong
                    .iter()
                    .enumerate()
                    .filter(|(_, strong)| strong.depth == depth)
                    .map(|(index, _)| {
                        let mut trial = orbit.clone();
                        selected.push(index);
                        trial.extend(chain, &selected);
                        selected.pop();
                        (trial.points.len(), std::cmp::Reverse(index))
                    })
                    .max()
                    .expect("a nontrivial level has a generator");
                selected.push(best.0);
                orbit.extend(chain, &selected);
            }
            levels.push((base, selected.len()));
        }
        levels.reverse();

        let strong: Vec<Images> = selected
            .iter()
            .map(|&index| chain.strong[index].images.clone())
            .collect();
        let levels = levels
            .into_iter()
            .map(|(base, generators)| Level {
                base,
                generators,
                orbit: Orbit::close(
                    base,
                    chain.degree(),
                    strong[..generators].iter().map(|images| &**images),
                ),
            })
            .collect();
        let mut program = Program::new(chain, generator_count);
        let strong_ids = selected
            .iter()
            .map(|&index| program.strong(index))
            .collect();
        Self {
            program: program.steps,
            strong_ids,
            strong,
            levels,
        }
    }

    pub(super) fn orbit_lengths(&self) -> impl Iterator<Item = usize> + '_ {
        self.levels.iter().map(|level| level.orbit.len())
    }

    /// The same levels as a chain, so a search uses these representatives.
    pub(super) fn to_chain(&self, order: Vec<u32>) -> Chain {
        let mut chain = Chain::trivial(order);
        let mut depths = vec![0; self.strong.len()];
        for level in &self.levels {
            let depth = chain.rank(level.base);
            depths[..level.generators].fill(depth);
            chain.orbits[depth] = Some(Box::new(level.orbit.clone()));
        }
        chain.strong = self
            .strong
            .iter()
            .zip(depths)
            .map(|(images, depth)| Strong {
                images: images.clone(),
                depth,
                derivation: Vec::new(),
            })
            .collect();
        chain
    }
}

/// A point orbit without representatives, used to select generators.
#[derive(Clone)]
struct OrbitSet {
    points: Vec<u32>,
    seen: Vec<bool>,
}

impl OrbitSet {
    fn new(base: u32, degree: usize) -> Self {
        let mut seen = vec![false; degree];
        seen[base as usize] = true;
        Self {
            points: vec![base],
            seen,
        }
    }

    fn extend(&mut self, chain: &Chain, generators: &[usize]) {
        let mut from = 0;
        while from < self.points.len() {
            for &generator in generators {
                let image = chain.strong[generator].images[self.points[from] as usize];
                if !std::mem::replace(&mut self.seen[image as usize], true) {
                    self.points.push(image);
                }
            }
            from += 1;
        }
    }
}

/// Emits each needed representative and strong generator once.
struct Program<'a> {
    chain: &'a Chain,
    generator_count: usize,
    steps: Vec<Step>,
    strong: Vec<Option<u32>>,
    representatives: std::collections::HashMap<(u32, u32), u32>,
}

impl<'a> Program<'a> {
    fn new(chain: &'a Chain, generator_count: usize) -> Self {
        Self {
            chain,
            generator_count,
            steps: Vec::new(),
            strong: vec![None; chain.strong.len()],
            representatives: std::collections::HashMap::new(),
        }
    }

    fn push(&mut self, step: Step) -> u32 {
        match step {
            Step::Product(0, id) | Step::Product(id, 0) | Step::Quotient(id, 0) => id,
            _ => {
                self.steps.push(step);
                (self.generator_count + self.steps.len()) as u32
            }
        }
    }

    // Derivations refer to earlier generators only, and an orbit entry is
    // discovered by a generator present at the time. Both recursions descend.
    fn strong(&mut self, index: usize) -> u32 {
        if let Some(id) = self.strong[index] {
            return id;
        }
        let chain = self.chain;
        let mut id = 0;
        for &factor in &chain.strong[index].derivation {
            let step = match factor {
                Factor::Input(input) => Step::Product(id, input + 1),
                Factor::Strong(strong) => Step::Product(id, self.strong(strong as usize)),
                Factor::Representative(level, entry) => {
                    Step::Product(id, self.representative(level, entry))
                }
                Factor::Inverse(level, entry) => {
                    Step::Quotient(id, self.representative(level, entry))
                }
            };
            id = self.push(step);
        }
        self.strong[index] = Some(id);
        id
    }

    fn representative(&mut self, level: u32, entry: u32) -> u32 {
        let orbit = self.chain.orbits[level as usize]
            .as_ref()
            .expect("a derivation refers to a nontrivial level");
        // Walk up to a known ancestor first, since trees can be deep.
        let mut path = Vec::new();
        let mut current = entry;
        let mut id = loop {
            if current == 0 {
                break 0;
            }
            if let Some(&id) = self.representatives.get(&(level, current)) {
                break id;
            }
            path.push(current);
            current = orbit.edges[current as usize - 1].0;
        };
        while let Some(entry) = path.pop() {
            let strong = self.strong(orbit.edges[entry as usize - 1].1 as usize);
            id = self.push(Step::Product(id, strong));
            self.representatives.insert((level, entry), id);
        }
        id
    }
}
