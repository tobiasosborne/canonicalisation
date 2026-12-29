//! Upper bounds for the orbit lengths of a stabiliser chain.
//!
//! A group preserves the orbits of its action on pairs of points. An element
//! fixing `b` can therefore move `x` to `y` only if `(b, x)` and `(b, y)` lie
//! in one orbit. Following a base through these colours bounds every level.
//! A partial chain that reaches the bounds is already complete, and no
//! relation between its generators has to be examined.
//!
//! The signs need another argument. They are a function of the underlying
//! permutation if they agree with a sum of parities on the generators. No
//! element can then flip the sign alone.

use std::collections::BTreeMap;

use super::chain::{Images, identity};
use super::search::{join, root};

/// The most pair orbits tried as a source of block systems.
const MAX_SYSTEMS: usize = 64;

/// Bounds the orbit length of each point of `order` under the elements that
/// fix all earlier points. The two sign points have to come last.
///
/// The work space is quadratic in the number of points that move. The work is
/// about that number times [`effort`].
pub(super) fn ceilings(order: &[u32], generators: &[Images]) -> Vec<usize> {
    let sign = order.len() - 2;
    let odd: Vec<bool> = generators
        .iter()
        .map(|images| images[sign] != sign as u32)
        .collect();
    let action = Action::new(sign, generators);
    let colours = action.pair_orbits();
    let size = action.points.len();

    let mut result = vec![1; order.len()];
    let mut cells = vec![(0..size).collect()];
    split(&mut cells, |point| colours[point * size + point]);
    for (length, point) in result.iter_mut().zip(order) {
        if cells.is_empty() {
            break;
        }
        let Ok(base) = action.points.binary_search(point) else {
            continue;
        };
        if let Some(cell) = cells.iter().find(|cell| cell.contains(&base)) {
            *length = cell.len();
        }
        split(&mut cells, |point| colours[base * size + point]);
    }
    if !action.signs_are_parities(&colours, &odd) {
        result[sign] = 2;
    }
    result
}

/// Divides cells by the colours of their points and drops single points.
fn split(cells: &mut Vec<Vec<usize>>, colour: impl Fn(usize) -> u32) {
    let mut result = Vec::with_capacity(cells.len());
    for mut cell in cells.drain(..) {
        cell.sort_by_key(|&point| colour(point));
        result.extend(
            cell.chunk_by(|&a, &b| colour(a) == colour(b))
                .filter(|part| part.len() > 1)
                .map(<[_]>::to_vec),
        );
    }
    *cells = result;
}

/// The total number of points moved by the generators.
pub(super) fn effort(generators: &[Images]) -> usize {
    generators
        .iter()
        .flat_map(|images| images.iter().enumerate())
        .filter(|&(point, &image)| image != point as u32)
        .count()
}

/// The generators on the points that some of them move, renumbered in order.
struct Action {
    points: Vec<u32>,
    generators: Vec<Images>,
    /// The points moved by each generator.
    supports: Vec<Vec<u32>>,
}

impl Action {
    fn new(sign: usize, generators: &[Images]) -> Self {
        let points: Vec<u32> = (0..sign as u32)
            .filter(|&point| {
                generators
                    .iter()
                    .any(|images| images[point as usize] != point)
            })
            .collect();
        let mut names = vec![0; sign];
        for (name, &point) in points.iter().enumerate() {
            names[point as usize] = name as u32;
        }
        let generators: Vec<Images> = generators
            .iter()
            .map(|images| {
                points
                    .iter()
                    .map(|&point| names[images[point as usize] as usize])
                    .collect()
            })
            .collect();
        let supports = generators
            .iter()
            .map(|images| {
                (0..points.len() as u32)
                    .filter(|&point| images[point as usize] != point)
                    .collect()
            })
            .collect();
        Self {
            points,
            generators,
            supports,
        }
    }

    /// Names the orbit of every ordered pair of points.
    fn pair_orbits(&self) -> Images {
        let size = self.points.len() as u32;
        let mut orbits = identity(self.points.len().pow(2));
        for (images, support) in self.generators.iter().zip(&self.supports) {
            for &a in support {
                for b in 0..size {
                    let (c, d) = (images[a as usize], images[b as usize]);
                    join(&mut orbits, a * size + b, c * size + d);
                    // Pairs of moved points are visited in both orders.
                    if b == d {
                        join(&mut orbits, b * size + a, d * size + c);
                    }
                }
            }
        }
        flatten(&mut orbits);
        orbits
    }

    /// Returns whether the signs are a sum of parities on the generators.
    ///
    /// The parities are those of the permutations induced on orbits of points
    /// and on orbits of blocks. The blocks of a system are the components of
    /// the graph whose edges form one orbit of pairs.
    fn signs_are_parities(&self, colours: &[u32], odd: &[bool]) -> bool {
        let mut signs = Reduced::new(odd);
        if signs.solved() {
            return true;
        }
        let points = identity(self.points.len());
        self.add_parities(&points, colours, &mut signs);
        let mut systems: BTreeMap<u32, Images> = BTreeMap::new();
        for a in 0..points.len() {
            for b in 0..points.len() {
                let colour = colours[a * points.len() + b];
                if a == b || (systems.len() == MAX_SYSTEMS && !systems.contains_key(&colour)) {
                    continue;
                }
                let blocks = systems.entry(colour).or_insert_with(|| points.clone());
                join(blocks, a as u32, b as u32);
            }
        }
        for mut blocks in systems.into_values() {
            if signs.solved() {
                break;
            }
            flatten(&mut blocks);
            self.add_parities(&blocks, colours, &mut signs);
        }
        signs.solved()
    }

    /// Adds the parity of each generator on each orbit of blocks, given the
    /// least point in the block of every point.
    fn add_parities(&self, blocks: &[u32], colours: &[u32], signs: &mut Reduced) {
        // Exchangeable blocks meet the same orbits of points. The first of
        // these is a common name, while their least points may differ in kind.
        let mut names = vec![u32::MAX; blocks.len()];
        for (point, &block) in blocks.iter().enumerate() {
            let name = &mut names[block as usize];
            *name = (*name).min(colours[point * blocks.len() + point]);
        }
        let mut parities: BTreeMap<u32, Vec<bool>> = BTreeMap::new();
        let mut seen = vec![usize::MAX; blocks.len()];
        for (index, (images, support)) in self.generators.iter().zip(&self.supports).enumerate() {
            for &point in support {
                let start = blocks[point as usize];
                let mut block = start;
                while std::mem::replace(&mut seen[block as usize], index) != index {
                    block = blocks[images[block as usize] as usize];
                    // A cycle of length k needs k - 1 exchanges.
                    if block != start {
                        parities
                            .entry(names[start as usize])
                            .or_insert_with(|| vec![false; self.generators.len()])[index] ^= true;
                    }
                }
            }
        }
        for vector in parities.into_values() {
            signs.add(vector);
        }
    }
}

fn flatten(roots: &mut [u32]) {
    for index in 0..roots.len() as u32 {
        roots[index as usize] = root(roots, index);
    }
}

/// A vector over the two-element field modulo the span of others.
struct Reduced {
    target: Vec<bool>,
    /// Independent vectors with the index of a leading entry. The target and
    /// all vectors added later vanish there.
    basis: Vec<(usize, Vec<bool>)>,
}

impl Reduced {
    fn new(target: &[bool]) -> Self {
        Self {
            target: target.to_vec(),
            basis: Vec::new(),
        }
    }

    fn solved(&self) -> bool {
        !self.target.contains(&true)
    }

    fn add(&mut self, mut vector: Vec<bool>) {
        for (lead, known) in &self.basis {
            if vector[*lead] {
                add_assign(&mut vector, known);
            }
        }
        if let Some(lead) = vector.iter().position(|&bit| bit) {
            if self.target[lead] {
                add_assign(&mut self.target, &vector);
            }
            self.basis.push((lead, vector));
        }
    }
}

fn add_assign(target: &mut [bool], vector: &[bool]) {
    for (target, &bit) in target.iter_mut().zip(vector) {
        *target ^= bit;
    }
}

#[cfg(test)]
mod tests {
    use super::super::chain::Chain;
    use super::*;

    struct Random(u64);

    impl Random {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 20) as usize % bound
        }

        fn permutation(&mut self, size: usize) -> Vec<u32> {
            let mut images: Vec<_> = (0..size as u32).collect();
            for last in (1..size).rev() {
                images.swap(last, self.below(last + 1));
            }
            images
        }
    }

    /// Exact lengths from the full deterministic closure.
    fn lengths(order: &[u32], generators: &[Images]) -> Vec<usize> {
        Chain::closed(order.to_vec(), generators).orbit_lengths()
    }

    #[test]
    fn bounds_hold_for_random_groups() {
        let mut random = Random(0x5eed_0201);
        let (mut tight, mut signed, mut even) = (0, 0, 0);
        for _ in 0..5_000 {
            let size = 1 + random.below(8);
            let mut order = random.permutation(size);
            order.extend([size as u32, size as u32 + 1]);
            // Powers and block moves give small groups as well as full ones.
            let width = 1 + random.below(3);
            let generators: Vec<Images> = (0..1 + random.below(3))
                .map(|_| {
                    let mut images = identity(size + 2);
                    let outer = random.permutation(size / width);
                    for (block, &image) in outer.iter().enumerate() {
                        for offset in 0..width {
                            images[block * width + offset] = image * width as u32 + offset as u32;
                        }
                    }
                    if random.below(3) == 0 {
                        images[..size].copy_from_slice(&random.permutation(size));
                    }
                    if random.below(2) == 0 {
                        images.swap(size, size + 1);
                    }
                    images
                })
                .collect();
            let exact = lengths(&order, &generators);
            let bounds = ceilings(&order, &generators);
            assert!(
                exact.iter().zip(&bounds).all(|(a, b)| a <= b),
                "{order:?} {generators:?}"
            );
            tight += usize::from(exact == bounds);
            let odd = generators.iter().any(|images| images[size] != size as u32);
            signed += usize::from(odd && exact[size] == 2);
            even += usize::from(odd && bounds[size] == 1);
        }
        assert!(
            tight > 1_000 && signed > 500 && even > 500,
            "{tight} {signed} {even}"
        );
    }

    #[test]
    fn exchanged_blocks_share_a_name_when_their_least_points_differ() {
        // Blocks {0, 1}, {2, 3} and {4, 5} with point orbits {0, 3, 4} and
        // {1, 2, 5}. The least points are in different orbits. Naming a block
        // after its least point would separate the two exchanges below and
        // miss that their product has the odd cube (identity, -).
        let odd: Images = vec![3, 2, 1, 0, 4, 5, 7, 6].into();
        let even: Images = vec![0, 1, 5, 4, 3, 2, 6, 7].into();
        let order: Vec<_> = (0..8).collect();
        let generators = [odd.clone(), even];
        assert_eq!(lengths(&order, &generators)[6], 2);
        assert_eq!(ceilings(&order, &generators)[6], 2);
        // With equal signs both exchanges are odd on points.
        let generators = [odd, vec![0, 1, 5, 4, 3, 2, 7, 6].into()];
        assert_eq!(lengths(&order, &generators)[6], 1);
        assert_eq!(ceilings(&order, &generators)[6], 1);
    }

    #[test]
    fn nested_exchanges_reach_the_bounds() {
        // Three copies of a pair, with every choice of the two signs.
        for signs in 0..4 {
            let mut inner = identity(8);
            inner.swap(0, 1);
            let mut outer = vec![identity(8), identity(8)];
            for (at, images) in outer.iter_mut().enumerate() {
                images.swap(2 * at, 2 * at + 2);
                images.swap(2 * at + 1, 2 * at + 3);
            }
            if signs & 1 == 1 {
                inner.swap(6, 7);
            }
            if signs & 2 == 2 {
                outer.iter_mut().for_each(|images| images.swap(6, 7));
            }
            outer.push(inner);
            let order: Vec<_> = (0..8).collect();
            assert_eq!(ceilings(&order, &outer), [6, 1, 4, 1, 2, 1, 1, 1]);
            assert_eq!(lengths(&order, &outer), [6, 1, 4, 1, 2, 1, 1, 1]);
        }
    }
}
