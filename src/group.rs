//! Exact finite permutation groups with a deterministic stabilizer chain.
//!
//! A permutation acts on the right, and its images are point pushforwards.
//! The chain uses the natural point order as its base and keeps the orbit
//! discovery edges and inverse transversals at each nontrivial level.

use std::borrow::Cow;
use std::fmt;

use crate::order::Order;

/// Invalid images or incompatible degrees in a permutation operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PermutationError {
    /// An image is outside the permutation's point set.
    ImageOutOfBounds {
        /// Point whose image is invalid.
        point: usize,
        /// Invalid image of the point.
        image: usize,
        /// Size of the point set.
        degree: usize,
    },
    /// Two points share an image.
    DuplicateImage {
        /// Point at which the duplicate was detected.
        point: usize,
        /// Repeated image.
        image: usize,
    },
    /// The right operand of a composition has the wrong degree.
    DegreeMismatch {
        /// Degree of the left operand.
        expected: usize,
        /// Degree of the right operand.
        actual: usize,
    },
    /// A generator has a different degree from the group.
    GeneratorDegreeMismatch {
        /// Index of the generator in the input.
        generator: usize,
        /// Degree of the group.
        expected: usize,
        /// Degree of the generator.
        actual: usize,
    },
}

impl fmt::Display for PermutationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::ImageOutOfBounds {
                point,
                image,
                degree,
            } => write!(
                formatter,
                "point {point} has image {image} outside 0..{degree}"
            ),
            Self::DuplicateImage { point, image } => {
                write!(formatter, "point {point} repeats image {image}")
            }
            Self::DegreeMismatch { expected, actual } => write!(
                formatter,
                "right operand has degree {actual}, expected {expected}"
            ),
            Self::GeneratorDegreeMismatch {
                generator,
                expected,
                actual,
            } => write!(
                formatter,
                "generator {generator} has degree {actual}, expected {expected}"
            ),
        }
    }
}

impl std::error::Error for PermutationError {}

/// A bijection of `0..degree` represented by the image of each point.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Permutation {
    images: Vec<usize>,
}

impl Permutation {
    /// Validates and takes ownership of the supplied point images.
    ///
    /// # Errors
    ///
    /// Returns an error at the first out-of-bounds or repeated image.
    pub fn new(images: Vec<usize>) -> Result<Self, PermutationError> {
        let degree = images.len();
        let mut seen = vec![false; degree];
        for (point, &image) in images.iter().enumerate() {
            let Some(seen) = seen.get_mut(image) else {
                return Err(PermutationError::ImageOutOfBounds {
                    point,
                    image,
                    degree,
                });
            };
            if *seen {
                return Err(PermutationError::DuplicateImage { point, image });
            }
            *seen = true;
        }
        Ok(Self { images })
    }

    /// Returns the identity on the given point set, including the empty set.
    pub fn identity(degree: usize) -> Self {
        Self {
            images: (0..degree).collect(),
        }
    }

    /// Returns the number of points in the permutation's domain.
    pub fn degree(&self) -> usize {
        self.images.len()
    }

    /// Returns the pushforward images in point order.
    pub fn images(&self) -> &[usize] {
        &self.images
    }

    /// Returns the inverse bijection.
    pub fn inverse(&self) -> Self {
        let mut images = vec![0; self.degree()];
        for (point, &image) in self.images.iter().enumerate() {
            images[image] = point;
        }
        Self { images }
    }

    /// Applies `self` first and `next` second, so point `i` maps to
    /// `next.images()[self.images()[i]]`.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands have different degrees.
    pub fn then(&self, next: &Self) -> Result<Self, PermutationError> {
        if self.degree() != next.degree() {
            return Err(PermutationError::DegreeMismatch {
                expected: self.degree(),
                actual: next.degree(),
            });
        }
        let images = self
            .images
            .iter()
            .map(|&point| next.images[point])
            .collect();
        Ok(Self { images })
    }

    fn is_identity(&self) -> bool {
        self.images.iter().copied().eq(0..self.degree())
    }
}

/// An exact stabilizer chain for the group generated by the input permutations.
///
/// Level `i` uses the subgroup fixing all points below `i`. Each level
/// stores the orbit of `i` and transversals to that orbit. Deterministic
/// Schreier–Sims closure sifts the Schreier generators through deeper levels.
/// A failed sift contributes only its residue, which enlarges at least one
/// orbit. The traversal order is determined by the input generator order.
///
/// The algorithm enumerates point orbits. Dense orbits can take cubic space
/// in the degree because each transversal stores its inverse images. Building
/// the chain may have to sift a Schreier generator for each pair of an orbit
/// point and a strong generator at each level.
#[derive(Clone, Debug)]
pub struct StabilizerChain {
    degree: usize,
    levels: Vec<Level>,
    generators: Vec<StrongGenerator>,
    order_factors: Vec<usize>,
}

#[derive(Clone, Debug)]
struct Level {
    base: usize,
    orbit: Option<Box<Orbit>>,
}

#[derive(Clone, Debug)]
struct StrongGenerator {
    first_moved: usize,
    permutation: Permutation,
}

#[derive(Clone, Debug)]
struct Orbit {
    points: Vec<usize>,
    // Maps each point to its discovery index, or to MISSING.
    index: Vec<usize>,
    transversals: Vec<Transversal>,
    generators: Vec<OrbitGenerator>,
}

#[derive(Clone, Debug)]
struct Transversal {
    // Points below the base are fixed. Entries start at the base point.
    inverse: Box<[usize]>,
    edge: Option<OrbitEdge>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct OrbitEdge {
    parent: usize,
    generator: usize,
}

#[derive(Clone, Debug)]
struct OrbitGenerator {
    index: usize,
    checked_points: usize,
}

const MISSING: usize = usize::MAX;

impl StabilizerChain {
    /// Builds the chain from the subgroup generated by `generators`.
    ///
    /// An empty generator list or a list of identities uses an allocation-free
    /// chain with the supplied ambient degree.
    ///
    /// # Errors
    ///
    /// Returns an error if a generator has a degree different from `degree`.
    pub fn build(degree: usize, generators: &[Permutation]) -> Result<Self, PermutationError> {
        for (index, generator) in generators.iter().enumerate() {
            if generator.degree() != degree {
                return Err(PermutationError::GeneratorDegreeMismatch {
                    generator: index,
                    expected: degree,
                    actual: generator.degree(),
                });
            }
        }
        let Some(first) = generators
            .iter()
            .position(|generator| !generator.is_identity())
        else {
            return Ok(Self {
                degree,
                levels: Vec::new(),
                generators: Vec::new(),
                order_factors: Vec::new(),
            });
        };
        let mut chain = Self {
            degree,
            levels: (0..degree)
                .map(|base| Level { base, orbit: None })
                .collect(),
            generators: Vec::new(),
            order_factors: Vec::new(),
        };
        let mut residue = vec![0; degree];
        for generator in &generators[first..] {
            residue.copy_from_slice(generator.images());
            // Each canceled transversal is already generated by the chain.
            // Keeping the residue therefore keeps the original generator in
            // the span while adding a generator only when an orbit can grow.
            if let Some(depth) = sift(&chain.levels, &mut residue) {
                chain.insert_generator(depth, &residue);
            }
        }

        let mut next = degree;
        while let Some(base) = next.checked_sub(1) {
            // An insertion can affect its own level and earlier levels only.
            if let Some(depth) = chain.check_schreier_generators(base, &mut residue) {
                chain.insert_generator(depth, &residue);
                next = depth + 1;
            } else {
                next = base;
            }
        }
        chain.order_factors = chain
            .levels
            .iter()
            .map(|level| level.points().len())
            .collect();
        Ok(chain)
    }

    /// Returns the degree of the action.
    pub fn degree(&self) -> usize {
        self.degree
    }

    /// Tests membership exactly. An element of another degree returns false.
    pub fn contains(&self, element: &Permutation) -> bool {
        if self.degree() != element.degree() {
            return false;
        }
        if self.levels.is_empty() {
            return element.is_identity();
        }
        sift(&self.levels, &mut element.images.clone()).is_none()
    }

    /// Returns the orbit lengths in base order.
    ///
    /// Nontrivial chains include singleton orbits. Trivial chains use an
    /// empty slice at any degree. The product is the group order.
    pub fn order_factors(&self) -> &[usize] {
        &self.order_factors
    }

    /// Returns the exact order as a decimal string.
    pub fn order_decimal(&self) -> String {
        self.order_factors
            .iter()
            .copied()
            .product::<Order>()
            .to_string()
    }

    /// Returns the orbit of `base` under the subgroup fixing every point
    /// below it, in discovery order with `base` first.
    ///
    /// Returns `None` if `base` is outside the point set.
    pub fn stabilizer_orbit(&self, base: usize) -> Option<Cow<'_, [usize]>> {
        if base >= self.degree() {
            return None;
        }
        if self.levels.is_empty() {
            return Some(Cow::Owned(vec![base]));
        }
        Some(Cow::Borrowed(self.levels[base].points()))
    }

    /// Returns the inverse discovery representative for `point` at this level.
    ///
    /// The permutation sends `point` to `base` and fixes all points below
    /// `base`. Together these representatives give one branch per orbit
    /// point when searching by right multiplication. Returns `None` if
    /// `point` is outside the orbit or the dense table cannot be reserved.
    pub fn inverse_transversal(&self, base: usize, point: usize) -> Option<Permutation> {
        if point < base || point >= self.degree {
            return None;
        }
        let suffix = if point == base {
            None
        } else {
            let orbit = self.levels.get(base)?.orbit.as_ref()?;
            let index = orbit.index[point - base];
            Some(&orbit.transversals.get(index)?.inverse)
        };
        let mut images = Vec::new();
        images.try_reserve_exact(self.degree).ok()?;
        if let Some(inverse) = suffix {
            images.extend(0..base);
            images.extend_from_slice(inverse);
        } else {
            images.extend(0..self.degree);
        }
        Some(Permutation { images })
    }

    /// Strong generators of the subgroup fixing all points below `base`.
    /// At or beyond the degree this is the trivial subgroup.
    pub fn stabilizer_generators(&self, base: usize) -> impl Iterator<Item = &Permutation> {
        self.generators
            .iter()
            .filter(move |g| g.first_moved >= base)
            .map(|g| &g.permutation)
    }

    /// Returns the strong generators in insertion order. Those fixing all
    /// points below `base` generate the corresponding pointwise stabilizer.
    pub fn strong_generators(&self) -> impl ExactSizeIterator<Item = &Permutation> + '_ {
        self.generators
            .iter()
            .map(|generator| &generator.permutation)
    }

    /// Returns the full group's point orbits in order of least point.
    ///
    /// Points within an orbit are in breadth-first discovery order. The
    /// result stores every point, including singletons.
    pub fn orbits(&self) -> Vec<Vec<usize>> {
        if self.levels.is_empty() {
            return (0..self.degree()).map(|point| vec![point]).collect();
        }
        let mut orbits = Vec::new();
        let mut seen = vec![false; self.degree()];
        for point in 0..self.degree() {
            if seen[point] {
                continue;
            }
            seen[point] = true;
            let mut orbit = vec![point];
            let mut head = 0;
            while head < orbit.len() {
                for generator in &self.generators {
                    let image = generator.permutation.images[orbit[head]];
                    if !seen[image] {
                        seen[image] = true;
                        orbit.push(image);
                    }
                }
                head += 1;
            }
            orbits.push(orbit);
        }
        orbits
    }

    fn insert_generator(&mut self, depth: usize, residue: &[usize]) {
        let degree = self.degree();
        self.levels[depth]
            .orbit
            .get_or_insert_with(|| Box::new(Orbit::new(depth, degree, &self.generators)));
        self.generators.push(StrongGenerator {
            first_moved: depth,
            permutation: Permutation {
                images: residue.to_vec(),
            },
        });
        for level in &mut self.levels[..=depth] {
            if let Some(orbit) = &mut level.orbit {
                orbit.add_generator(level.base, &self.generators);
            }
        }
    }

    fn check_schreier_generators(&mut self, base: usize, residue: &mut [usize]) -> Option<usize> {
        let (prefix, deeper) = self.levels.split_at_mut(base + 1);
        let orbit = prefix[base].orbit.as_mut()?;
        for (point, image) in residue[..base].iter_mut().enumerate() {
            *image = point;
        }
        for generator in &mut orbit.generators {
            let index = generator.index;
            let images = self.generators[index].permutation.images();
            for from in generator.checked_points..orbit.points.len() {
                // Even when a sift fails, adjoining its residue proves this
                // relation belongs to the subgroup generated at deeper levels.
                generator.checked_points = from + 1;
                let to = orbit.index[images[orbit.points[from]] - base];
                let target = &orbit.transversals[to];
                if (from == 0 && to == 0)
                    || target.edge
                        == Some(OrbitEdge {
                            parent: from,
                            generator: index,
                        })
                {
                    continue;
                }
                // Form t_from · g · t_to^-1 using the two stored inverses.
                for (offset, &source) in orbit.transversals[from].inverse.iter().enumerate() {
                    residue[source] = target.inverse[images[base + offset] - base];
                }
                if let Some(depth) = sift(deeper, residue) {
                    return Some(depth);
                }
            }
        }
        None
    }
}

impl Level {
    fn points(&self) -> &[usize] {
        match &self.orbit {
            Some(orbit) => &orbit.points,
            None => std::slice::from_ref(&self.base),
        }
    }
}

impl Orbit {
    fn new(base: usize, degree: usize, generators: &[StrongGenerator]) -> Self {
        let mut index = vec![MISSING; degree - base];
        index[0] = 0;
        let generators = generators
            .iter()
            .enumerate()
            .filter(|(_, generator)| generator.first_moved >= base)
            // These generators already fix the base of this singleton orbit.
            .map(|(index, _)| OrbitGenerator {
                index,
                checked_points: 1,
            })
            .collect();
        Self {
            points: vec![base],
            index,
            transversals: vec![Transversal {
                inverse: (base..degree).collect(),
                edge: None,
            }],
            generators,
        }
    }

    fn add_generator(&mut self, base: usize, generators: &[StrongGenerator]) {
        let index = generators.len() - 1;
        self.generators.push(OrbitGenerator {
            index,
            checked_points: 0,
        });

        // The old orbit is already closed under all earlier generators.
        let old_len = self.points.len();
        for from in 0..old_len {
            self.discover(base, from, index, &generators[index].permutation);
        }
        let mut from = old_len;
        while from < self.points.len() {
            for generator in 0..self.generators.len() {
                let index = self.generators[generator].index;
                self.discover(base, from, index, &generators[index].permutation);
            }
            from += 1;
        }
    }

    fn discover(&mut self, base: usize, from: usize, generator: usize, permutation: &Permutation) {
        let point = permutation.images[self.points[from]];
        if self.index[point - base] != MISSING {
            return;
        }
        self.index[point - base] = self.points.len();
        self.points.push(point);

        // Invert the discovery representative t_from · g.
        let parent = &self.transversals[from].inverse;
        let mut inverse = vec![0; parent.len()];
        for (offset, &image) in parent.iter().enumerate() {
            inverse[permutation.images[base + offset] - base] = image;
        }
        self.transversals.push(Transversal {
            inverse: inverse.into_boxed_slice(),
            edge: Some(OrbitEdge {
                parent: from,
                generator,
            }),
        });
    }
}

// For each level, cancel the base image by right multiplication with the
// inverse transversal. On failure, return the residue's first moved point.
fn sift(levels: &[Level], residue: &mut [usize]) -> Option<usize> {
    for level in levels {
        let base = level.base;
        let image = residue[base];
        if image == base {
            continue;
        }
        let Some(orbit) = &level.orbit else {
            return Some(base);
        };
        let index = orbit.index[image - base];
        if index == MISSING {
            return Some(base);
        }
        let inverse = &orbit.transversals[index].inverse;
        for image in &mut residue[base..] {
            *image = inverse[*image - base];
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn permutation(images: &[usize]) -> Permutation {
        Permutation::new(images.to_vec()).unwrap()
    }

    fn cycle(degree: usize) -> Permutation {
        Permutation::new((1..degree).chain([0]).collect()).unwrap()
    }

    fn swap(degree: usize, first: usize, second: usize) -> Permutation {
        let mut images: Vec<_> = (0..degree).collect();
        images.swap(first, second);
        Permutation::new(images).unwrap()
    }

    #[test]
    fn validates_images_and_composes_pushforwards() {
        assert_eq!(
            Permutation::new(vec![0, 3, 0]),
            Err(PermutationError::ImageOutOfBounds {
                point: 1,
                image: 3,
                degree: 3,
            })
        );
        assert_eq!(
            Permutation::new(vec![2, 0, 2]),
            Err(PermutationError::DuplicateImage { point: 2, image: 2 })
        );
        let a = permutation(&[1, 2, 0]);
        let b = permutation(&[1, 0, 2]);
        assert_eq!(a.then(&b).unwrap().images(), &[0, 2, 1]);
        assert_eq!(b.then(&a).unwrap().images(), &[2, 1, 0]);
        assert_eq!(a.inverse().images(), &[2, 0, 1]);
        assert_eq!(a.then(&a.inverse()).unwrap(), Permutation::identity(3));
        assert_eq!(
            a.then(&Permutation::identity(2)),
            Err(PermutationError::DegreeMismatch {
                expected: 3,
                actual: 2
            })
        );
    }

    #[test]
    fn trivial_groups_and_degree_mismatch() {
        for degree in [0, 1, 5] {
            let identity = Permutation::identity(degree);
            let chain = StabilizerChain::build(degree, &[]).unwrap();
            assert_eq!(chain.degree(), degree);
            assert!(chain.order_factors().is_empty());
            assert_eq!(chain.order_decimal(), "1");
            assert!(chain.contains(&identity));
            assert!(!chain.contains(&Permutation::identity(degree + 1)));
            assert_eq!(chain.strong_generators().len(), 0);
            assert_eq!(chain.stabilizer_orbit(degree), None);
            assert_eq!(
                chain.orbits(),
                (0..degree).map(|p| vec![p]).collect::<Vec<_>>()
            );
            assert_eq!(
                StabilizerChain::build(degree, &[identity, Permutation::identity(degree + 1)])
                    .unwrap_err(),
                PermutationError::GeneratorDegreeMismatch {
                    generator: 1,
                    expected: degree,
                    actual: degree + 1,
                }
            );
        }
        let empty = Permutation::new(Vec::new()).unwrap();
        assert_eq!(empty.inverse(), empty);
        assert_eq!(empty.then(&empty).unwrap(), empty);
        let identities = [Permutation::identity(3), Permutation::identity(3)];
        let chain = StabilizerChain::build(3, &identities).unwrap();
        assert!(chain.order_factors().is_empty());
        assert!(!chain.contains(&swap(3, 0, 1)));
    }

    #[test]
    fn empty_generators_preserve_an_unallocatable_degree() {
        let degree = usize::MAX;
        let chain = StabilizerChain::build(degree, &[]).unwrap();
        assert_eq!(chain.degree(), degree);
        assert!(chain.order_factors().is_empty());
        assert_eq!(chain.order_decimal(), "1");
        assert_eq!(chain.strong_generators().len(), 0);
        assert!(!chain.contains(&Permutation::identity(0)));
        assert_eq!(
            chain.stabilizer_orbit(degree - 1).as_deref(),
            Some([degree - 1].as_slice())
        );
        assert_eq!(chain.stabilizer_orbit(degree), None);
        assert!(chain.inverse_transversal(0, 0).is_none());
        assert!(chain.inverse_transversal(degree, degree).is_none());
    }

    #[test]
    fn cyclic_dihedral_and_alternating_groups() {
        let rotation = cycle(7);
        let reflection = permutation(&[0, 6, 5, 4, 3, 2, 1]);
        let cyclic = StabilizerChain::build(7, std::slice::from_ref(&rotation)).unwrap();
        assert_eq!(cyclic.order_factors(), &[7, 1, 1, 1, 1, 1, 1]);
        assert!(!cyclic.contains(&reflection));
        assert!(cyclic.contains(&rotation.inverse()));

        let dihedral = StabilizerChain::build(7, &[rotation, reflection]).unwrap();
        assert_eq!(dihedral.order_factors(), &[7, 2, 1, 1, 1, 1, 1]);
        assert_eq!(
            dihedral.stabilizer_orbit(1).as_deref(),
            Some([1, 6].as_slice())
        );
        assert!(!dihedral.contains(&swap(7, 0, 1)));

        let three_cycle = permutation(&[1, 2, 0, 3, 4]);
        let alternating = StabilizerChain::build(5, &[cycle(5), three_cycle]).unwrap();
        assert_eq!(alternating.order_factors(), &[5, 4, 3, 1, 1]);
        assert_eq!(alternating.order_decimal(), "60");
        assert!(!alternating.contains(&swap(5, 0, 1)));
        assert!(alternating.contains(&permutation(&[1, 0, 3, 2, 4])));
    }

    #[test]
    fn reduces_duplicates_and_preserves_intransitive_orbits() {
        let first = swap(6, 0, 3);
        let second = permutation(&[0, 4, 2, 3, 5, 1]);
        let product = first.then(&second).unwrap();
        let generators = [
            Permutation::identity(6),
            first.clone(),
            first.clone(),
            second.clone(),
            second.inverse(),
            product.clone(),
        ];
        let chain = StabilizerChain::build(6, &generators).unwrap();
        assert_eq!(
            chain.strong_generators().collect::<Vec<_>>(),
            [&first, &second]
        );
        assert_eq!(chain.order_factors(), &[2, 3, 1, 1, 1, 1]);
        assert_eq!(chain.orbits(), [vec![0, 3], vec![1, 4, 5], vec![2]]);
        assert!(chain.contains(&product));
        assert!(!chain.contains(&swap(6, 0, 1)));
    }

    #[test]
    fn matches_exhaustive_enumeration() {
        let candidates = all_permutations(5);
        let fixtures = [
            vec![0],
            vec![17],
            vec![18, 19],
            vec![1, 14, 53],
            vec![5, 9, 45, 54, 45],
            vec![33, 75, 4, 0],
            vec![70, 111],
            vec![111, 70],
        ];
        for fixture in fixtures {
            let generators: Vec<_> = fixture.iter().map(|&i| candidates[i].clone()).collect();
            let expected = enumerate(5, &generators);
            let chain = StabilizerChain::build(5, &generators).unwrap();
            assert_eq!(chain.order_decimal(), expected.len().to_string());
            for candidate in &candidates {
                assert_eq!(
                    chain.contains(candidate),
                    expected.contains(candidate.images()),
                    "fixture {fixture:?}, candidate {candidate:?}"
                );
            }
            for base in 0..5 {
                let expected_orbit: BTreeSet<_> = expected
                    .iter()
                    .filter(|images| images[..base].iter().copied().eq(0..base))
                    .map(|images| images[base])
                    .collect();
                let actual = chain.stabilizer_orbit(base).unwrap();
                let residual: Vec<_> = chain.stabilizer_generators(base).cloned().collect();
                let expected_residual: BTreeSet<_> = expected
                    .iter()
                    .filter(|images| images[..base].iter().copied().eq(0..base))
                    .cloned()
                    .collect();
                assert_eq!(enumerate(5, &residual), expected_residual);
                for point in 0..=5 {
                    let rep = chain.inverse_transversal(base, point);
                    assert_eq!(rep.is_some(), expected_orbit.contains(&point));
                    if let Some(rep) = rep {
                        assert_eq!(rep.images()[point], base);
                        assert!(expected_residual.contains(rep.images()));
                    }
                }
                assert_eq!(
                    actual.iter().copied().collect::<BTreeSet<_>>(),
                    expected_orbit
                );
                assert_eq!(
                    actual.len(),
                    chain.order_factors().get(base).copied().unwrap_or(1)
                );
            }
        }
    }

    fn all_permutations(degree: usize) -> Vec<Permutation> {
        fn visit(images: &mut [usize], first: usize, result: &mut Vec<Permutation>) {
            if first == images.len() {
                result.push(permutation(images));
                return;
            }
            for next in first..images.len() {
                images.swap(first, next);
                visit(images, first + 1, result);
                images.swap(first, next);
            }
        }
        let mut result = Vec::new();
        visit(&mut (0..degree).collect::<Vec<_>>(), 0, &mut result);
        result
    }

    fn enumerate(degree: usize, generators: &[Permutation]) -> BTreeSet<Vec<usize>> {
        let identity: Vec<_> = (0..degree).collect();
        let mut seen = BTreeSet::from([identity.clone()]);
        let mut pending = vec![identity];
        while let Some(element) = pending.pop() {
            for generator in generators {
                let product: Vec<_> = element.iter().map(|&p| generator.images()[p]).collect();
                if seen.insert(product.clone()) {
                    pending.push(product);
                }
            }
        }
        seen
    }

    #[test]
    fn symmetric_group_orders_beyond_machine_integer_sizes() {
        for (degree, order) in [
            (21, "51090942171709440000"),
            (
                64,
                "126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000",
            ),
        ] {
            let adjacent: Vec<_> = (1..degree)
                .map(|point| swap(degree, point - 1, point))
                .collect();
            let expected_factors: Vec<_> = (1..=degree).rev().collect();
            for generators in [&adjacent[..], &[cycle(degree), swap(degree, 0, 1)]] {
                let chain = StabilizerChain::build(degree, generators).unwrap();
                assert_eq!(chain.order_factors(), expected_factors);
                assert_eq!(chain.order_decimal(), order);
                assert!(chain.contains(&swap(degree, 0, degree - 1)));
            }
        }
    }
}
