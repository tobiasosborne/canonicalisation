//! Fourier coordinates for the local Bianchi relation. Internal arithmetic
//! is in Z[w], w^2 + w + 1 = 0. External coordinates are rational.

use super::{Error, MAX_DEGREE, Topology, canonicalise};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Scalar(i32, i32);

impl Scalar {
    const ONE: Self = Self(1, 0);

    fn times(self, Self(c, d): Self) -> Self {
        let Self(a, b) = self;
        Self(a * c - b * d, a * d + b * c - b * d)
    }

    fn trace(self) -> i32 {
        2 * self.0 - self.1
    }

    fn minus(self, other: Self) -> Self {
        Self(self.0 - other.0, self.1 - other.1)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Phase {
    pub(super) power: u8,
    negative: bool,
}

impl Phase {
    fn scalar(self) -> Scalar {
        let a = if self.negative { -1 } else { 1 };
        match self.power {
            0 => Scalar(a, 0),
            1 => Scalar(0, a),
            _ => Scalar(-a, -a),
        }
    }

    fn divide(self, other: Self) -> Self {
        Self {
            power: (self.power + 3 - other.power) % 3,
            negative: self.negative ^ other.negative,
        }
    }
}

// On the three cyclic pairings a local permutation induces j ↦ a + t*j.
// XOR identifies a pairing by the partner of slot zero. Parity is t.
#[derive(Clone, PartialEq, Eq)]
struct Action {
    flip: usize,
    ones: usize,
    twos: usize,
    destinations: [u8; MAX_DEGREE],
}

impl Action {
    fn new(flags: &[usize]) -> Self {
        let mut action = Self {
            flip: 0,
            ones: 0,
            twos: 0,
            destinations: [0; MAX_DEGREE],
        };
        for (i, slots) in flags.chunks_exact(4).enumerate() {
            let j = slots[0] / 4;
            action.destinations[i] = j as u8;
            let a = (slots[0] ^ slots[1]) - 1;
            let b = (slots[0] ^ slots[2]) - 1;
            if (a + 1) % 3 != b {
                action.flip |= 1 << j;
            }
            if a == 1 {
                action.ones |= 1 << j;
            }
            if a == 2 {
                action.twos |= 1 << j;
            }
        }
        action
    }

    fn negative(&self) -> bool {
        self.flip.count_ones() % 2 == 1
    }
}

// Split an input mask into two six-bit chunks. Each table entry packs
// an output mask in the low bits and its unreduced exponent above it.
// Output bits of distinct slots are disjoint, so addition cannot carry
// from the mask into the exponent. The largest exponent is 4 * 12.
const HALF: usize = MAX_DEGREE / 2;
const WIDTH: usize = 1 << HALF;
const MASK: u32 = (1 << MAX_DEGREE) - 1;

struct Transition {
    tables: [[u32; WIDTH]; 2],
    negative: bool,
}

impl Transition {
    fn new(g: &Action, n: usize) -> Self {
        let mut tables = [[0; WIDTH]; 2];
        for (i, &j) in g.destinations[..n].iter().enumerate() {
            let a = ((g.ones >> j) & 1) + 2 * ((g.twos >> j) & 1);
            let pack = |bit: u32| (bit << j) + ((a as u32 * (1 + bit)) << MAX_DEGREE);
            let flip = ((g.flip >> j) & 1) as u32;
            let table = &mut tables[i / HALF];
            let k = 1 << (i % HALF);
            for x in 0..k {
                table[x + k] = table[x] + pack(flip ^ 1);
                table[x] += pack(flip);
            }
        }
        Self {
            tables,
            negative: g.negative(),
        }
    }

    fn apply(&self, x: usize) -> (usize, Phase) {
        let packed = self.tables[0][x & (WIDTH - 1)] + self.tables[1][x >> HALF];
        (
            (packed & MASK) as usize,
            Phase {
                power: ((packed >> MAX_DEGREE) % 3) as u8,
                negative: self.negative,
            },
        )
    }
}

/// One explicit rational basis vector, relative to a topology's representative.
/// [`Self::expand`] gives ordinary contractions. The compact descriptor and
/// its ordering are deterministic, including under changes of lift.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BasisElement {
    degree: usize,
    root: usize,
    scalar: Scalar,
    half: bool,
}

/// Common-denominator expansion of a basis element in actual contractions.
/// Each pair is a bit mask and a signed numerator. Bit `i` set means use
/// `R_acdb` at vertex `i`, otherwise use `R_abcd`. The letters are the four
/// successive flags in [`Topology::mates`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expansion {
    pub denominator: i32,
    pub terms: Vec<(usize, i32)>,
}

impl BasisElement {
    /// Frequency mask, multiplier `a+b*w`, and whether the trace is halved.
    /// See the quartic proof for the explicit Fourier convention.
    pub fn descriptor(&self) -> (usize, i32, i32, bool) {
        (self.root, self.scalar.0, self.scalar.1, self.half)
    }

    /// Expand into at most `2^n` ordinary monomials using Bianchi at every vertex.
    pub fn expand(&self) -> Expansion {
        let mut coefficients = Vec::with_capacity(1 << self.degree);
        coefficients.push(self.scalar);
        for i in 0..self.degree {
            let s = if self.root & (1 << i) == 0 { 1 } else { 2 };
            let w = Phase {
                power: s,
                negative: false,
            }
            .scalar();
            let a = Scalar::ONE.minus(w);
            let b = w.times(w).minus(w);
            for j in 0..1 << i {
                let c = coefficients[j];
                coefficients.push(c.times(b));
                coefficients[j] = c.times(a);
            }
        }
        let terms = coefficients
            .into_iter()
            .enumerate()
            .filter_map(|(x, z)| (z.trace() != 0).then_some((x, z.trace())))
            .collect();
        Expansion {
            denominator: 3_i32.pow(self.degree as u32) * if self.half { 2 } else { 1 },
            terms,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Block {
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) self_conjugate: Option<Phase>,
}

/// Explicit rational basis of one topology, including a reusable reduction
/// table. A contradictory phase around a cycle kills its entire orbit.
#[derive(Clone, Debug)]
pub struct CurvatureBasis {
    pub(super) n: usize,
    elements: Vec<BasisElement>,
    pub(super) blocks: Vec<Block>,
    // Each block stores one orbit. For a conjugate pair the other
    // orbit follows by conjugation and is never needed independently.
    pub(super) words: Vec<(usize, Phase)>,
}

impl Topology {
    fn curvature_transitions(&self, generators: &[Vec<usize>]) -> Vec<Transition> {
        let mut actions = generators
            .iter()
            .map(|p| Action::new(p))
            .collect::<Vec<_>>();
        actions.dedup();
        actions
            .iter()
            .map(|g| Transition::new(g, self.degree()))
            .collect()
    }

    /// Solve the quotient by all local Bianchi and flag relations over Q.
    /// The reduction table has at most `2^n` entries.
    pub fn curvature_basis(&self) -> CurvatureBasis {
        self.basis_from_generators(&self.flag_generators())
    }

    // The glued calculation also needs these generators for its cut and signs.
    // Keep the unchecked route private to the crate.
    pub(crate) fn basis_from_generators(&self, generators: &[Vec<usize>]) -> CurvatureBasis {
        CurvatureBasis::new(self.degree(), &self.curvature_transitions(generators))
    }

    /// The complete equations on the nonconstant Fourier modes, before
    /// grouping complex conjugates. The number of surviving coordinates
    /// equals the dimension of the rational basis. This materialises every
    /// generator edge for independent replay. Use [`Self::curvature_basis`]
    /// for the compact rational elements and faster reduction.
    pub fn curvature_system(&self) -> crate::lines::System {
        use crate::lines::{Phase as Turn, Relation, System};
        let size = 1 << self.degree();
        let mut edges = Vec::new();
        for g in self.curvature_transitions(&self.flag_generators()) {
            for x in 0..size {
                let (y, step) = g.apply(x);
                // The coefficient of the destination divides by the
                // multiplier of the character in the pullback.
                let sixths = (6 + 3 * u64::from(step.negative) - 2 * u64::from(step.power)) % 6;
                let weight = Turn::new(sixths, 6).expect("sixth root of unity");
                edges.push(Relation::new(x, y, weight));
            }
        }
        System::new(size, edges).expect("Fourier masks stay in their degree")
    }
}

impl CurvatureBasis {
    /// Transport an ordered quartet at each input vertex along a flag
    /// pushforward already checked against this topology.
    pub(crate) fn transported(&self, transport: &[usize]) -> Vec<i32> {
        let local = Action::new(transport);
        self.project(local.ones, local.twos, local.negative())
    }

    fn new(n: usize, actions: &[Transition]) -> Self {
        let size = 1 << n;
        let mut basis = Self {
            n,
            elements: Vec::new(),
            blocks: Vec::new(),
            words: Vec::with_capacity(size),
        };
        let mut seen = vec![None; size];
        let complement = size - 1;
        for root in 0..size {
            if seen[root].is_some() || seen[root ^ complement].is_some() {
                continue;
            }
            let start = basis.words.len();
            basis.words.push((root, Phase::default()));
            seen[root] = Some(Phase::default());
            let mut consistent = true;
            let mut index = start;
            while index < basis.words.len() {
                let (x, label) = basis.words[index];
                index += 1;
                for g in actions {
                    let (y, phase) = g.apply(x);
                    let proposed = label.divide(phase);
                    if let Some(previous) = seen[y] {
                        consistent &= proposed == previous;
                    } else {
                        seen[y] = Some(proposed);
                        basis.words.push((y, proposed));
                    }
                }
            }
            if !consistent {
                basis.words.truncate(start);
                continue;
            }
            let self_conjugate = seen[root ^ complement];
            let end = basis.words.len();
            basis.blocks.push(Block {
                start,
                end,
                self_conjugate,
            });
            let mut push = |scalar| {
                basis.elements.push(BasisElement {
                    degree: n,
                    root,
                    scalar,
                    half: self_conjugate.is_some(),
                })
            };
            if let Some(eta) = self_conjugate {
                // bar(root) = eta * root. Choose lambda = eta * bar(lambda).
                let mu = Phase {
                    power: (2 * eta.power) % 3,
                    negative: false,
                }
                .scalar();
                push(if eta.negative {
                    mu.times(Scalar(1, 2))
                } else {
                    mu
                });
            } else {
                push(Scalar::ONE);
                push(Scalar(0, 1));
            }
        }
        basis
    }

    /// Ordered basis for this topology.
    pub fn elements(&self) -> &[BasisElement] {
        &self.elements
    }

    /// Rational dimension after imposing the algebraic curvature relations.
    pub fn dimension(&self) -> usize {
        self.elements.len()
    }

    /// Reduce a monomial on this topology. Entry `0`, `1` or `2` at a vertex
    /// selects `R_abcd`, `R_acdb` or `R_adbc` respectively. Wrong length or
    /// any other entry gives `None`. Results are integral in this basis.
    pub fn coordinates(&self, pairings: &[u8]) -> Option<Vec<i32>> {
        if pairings.len() != self.n || pairings.iter().any(|&x| x > 2) {
            return None;
        }
        let mut ones = 0;
        let mut twos = 0;
        for (i, &x) in pairings.iter().enumerate() {
            if x == 1 {
                ones |= 1 << i;
            }
            if x == 2 {
                twos |= 1 << i;
            }
        }
        Some(self.project(ones, twos, false))
    }

    fn project(&self, ones: usize, twos: usize, negative: bool) -> Vec<i32> {
        let mut output = Vec::with_capacity(self.dimension());
        let base = ones.count_ones() + 2 * twos.count_ones();
        for block in &self.blocks {
            let mut z = Scalar::default();
            for &(x, label) in &self.words[block.start..block.end] {
                let power = ((base
                    + (ones & x).count_ones()
                    + 2 * (twos & x).count_ones()
                    + u32::from(label.power))
                    % 3) as u8;
                let term = Phase {
                    power,
                    negative: negative ^ label.negative,
                }
                .scalar();
                z.0 += term.0;
                z.1 += term.1;
            }
            if let Some(eta) = block.self_conjugate {
                let t = z.times(
                    Phase {
                        power: eta.power,
                        negative: false,
                    }
                    .scalar(),
                );
                assert_eq!(t.1, if eta.negative { 2 * t.0 } else { 0 });
                output.push(t.0);
            } else {
                output.extend([z.0, z.1]);
            }
        }
        output
    }
}

/// A canonical topology, the input-to-representative flag map and exact
/// coordinates of an arbitrary Riemann contraction in the indicated basis.
#[derive(Clone, Debug)]
pub struct Reduction {
    pub topology: Topology,
    pub transport: Vec<usize>,
    pub basis: CurvatureBasis,
    pub coordinates: Vec<i32>,
    orientation: (usize, usize, bool),
}

impl Reduction {
    /// Select ordinary monomial representatives and return the input's
    /// signed rational coordinates on them.
    ///
    /// # Errors
    /// Propagates [`CurvatureBasis::monomial_basis`] failures.
    pub fn monomials(
        &self,
    ) -> Result<(super::MonomialBasis, Vec<super::Fraction>), super::MonomialError> {
        let basis = self.basis.monomial_basis()?;
        let (ones, twos, negative) = self.orientation;
        if (ones | twos) >> self.basis.n != 0 {
            return Err(super::MonomialError::Rank);
        }
        let coords = basis.project(ones, twos, negative);
        Ok((basis, coords))
    }
}

/// Interpret each input quartet as `R_abcd`. Reduce modulo dummy renaming,
/// factor exchange, pair antisymmetry, pair exchange and algebraic Bianchi.
///
/// # Errors
/// Returns the validation errors of [`canonicalise`].
pub fn reduce(input: &[usize]) -> Result<Reduction, Error> {
    let (topology, transport) = canonicalise(input)?;
    let local = Action::new(&transport);
    let basis = topology.curvature_basis();
    let coordinates = basis.project(local.ones, local.twos, local.negative());
    Ok(Reduction {
        topology,
        transport,
        basis,
        coordinates,
        orientation: (local.ones, local.twos, local.negative()),
    })
}
