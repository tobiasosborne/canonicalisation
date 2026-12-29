//! Connected and proper diagrams from products of power series.
//!
//! The variable `x` marks an open fermion line, `j` an external photon and `z`
//! a pair of vertices. A closed fermion loop has weight `flavours`. The steps
//! are numbered as in `docs/proofs/qed-counts.md`.

use super::field::{Field, Ring, Series};
use super::{Boundary, LoopRule};

/// Weighted numbers of diagrams for one boundary, prime and number of flavours.
///
/// Entry `k` belongs to `photons + 2 * k` vertices.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Weights {
    pub(super) connected: Series,
    pub(super) proper: Series,
}

/// A polynomial in `x` and `j` with series coefficients.
///
/// `rows[a][b]` belongs to `x^a j^b`. A grid keeps `a <= lines` and
/// `a + b <= degree`. The discarded monomials form an ideal.
#[derive(Clone, Debug)]
struct Grid {
    rows: Vec<Vec<Series>>,
}

impl Grid {
    fn zero(lines: usize, degree: usize) -> Self {
        assert!(lines <= degree);
        let rows = (0..=lines).map(|a| vec![Series::new(); degree - a + 1]);
        Self {
            rows: rows.collect(),
        }
    }

    /// An empty grid of the same shape.
    fn cleared(&self) -> Self {
        Self::zero(self.lines(), self.degree())
    }

    fn lines(&self) -> usize {
        self.rows.len() - 1
    }

    fn degree(&self) -> usize {
        self.rows[0].len() - 1
    }

    /// Exponents in order of total degree, then of the power of `x`.
    fn monomials(&self) -> impl Iterator<Item = (usize, usize)> + use<> {
        let lines = self.lines();
        (0..=self.degree())
            .flat_map(move |total| (0..=total.min(lines)).map(move |a| (a, total - a)))
    }

    fn mul(&self, other: &Self, ring: Ring) -> Self {
        let mut product = self.cleared();
        for (a, b) in self.monomials() {
            for c in 0..=self.lines() - a {
                for d in 0..(self.degree() + 1).saturating_sub(a + b + c) {
                    let term = ring.mul(&self.rows[a][b], &other.rows[c][d]);
                    ring.add_assign(&mut product.rows[a + c][b + d], &term);
                }
            }
        }
        product
    }

    /// Inverts a grid whose constant term has constant coefficient one.
    fn inverse(&self, ring: Ring) -> Self {
        let mut result = self.cleared();
        let constant = ring.inverse(&self.rows[0][0]);
        for (a, b) in self.monomials().skip(1) {
            let mut sum = Series::new();
            for c in 0..=a {
                for d in 0..=b {
                    // The missing term is still empty in `result`.
                    let known = if (c, d) == (0, 0) {
                        &constant
                    } else {
                        &result.rows[c][d]
                    };
                    ring.add_assign(&mut sum, &ring.mul(&self.rows[a - c][b - d], known));
                }
            }
            ring.sub_assign(&mut result.rows[a][b], &ring.mul(&constant, &sum));
        }
        result.rows[0][0] = constant;
        result
    }
}

/// Factorials, their inverses and binomial coefficients in a prime field.
struct Factorials {
    field: Field,
    direct: Vec<u64>,
    inverse: Vec<u64>,
}

impl Factorials {
    fn new(field: Field, top: usize) -> Self {
        let mut direct = vec![field.one()];
        for n in 1..=top {
            direct.push(field.mul(direct[n - 1], field.encode(n as u64)));
        }
        let mut inverse = vec![field.inverse(direct[top]); top + 1];
        for n in (0..top).rev() {
            inverse[n] = field.mul(inverse[n + 1], field.encode(n as u64 + 1));
        }
        Self {
            field,
            direct,
            inverse,
        }
    }

    fn choose(&self, n: usize, k: usize) -> u64 {
        let denominator = self.field.mul(self.inverse[k], self.inverse[n - k]);
        self.field.mul(self.direct[n], denominator)
    }
}

/// Counts with `boundary.photons + 2 * k` vertices for every `k < ring.len`.
pub(super) fn weights(ring: Ring, boundary: Boundary, rule: LoopRule, flavours: u64) -> Weights {
    let Boundary {
        fermion_lines: lines,
        photons,
    } = boundary;
    let factorials = Factorials::new(ring.field, lines + photons);
    let mut connected = connected(ring, boundary, rule, flavours, &factorials);
    let proper = proper(ring, boundary, rule, &connected, &factorials);
    let mut connected = std::mem::take(&mut connected.rows[lines][photons]);
    if (lines, photons) == (1, 0) {
        // The free electron has no vertex.
        connected[0] = ring.field.sub(connected[0], ring.field.one());
    }
    Weights { connected, proper }
}

/// Step 2. Weighted contractions of the fermion ends of `n` labelled vertices
/// and `lines` external lines, for every `n < count`.
fn fermion_contractions(
    field: Field,
    lines: usize,
    rule: LoopRule,
    flavours: u64,
    count: usize,
) -> Vec<u64> {
    let mut values =
        vec![(1..=lines as u64).fold(field.one(), |n, a| field.mul(n, field.encode(a)))];
    let open = field.encode(lines as u64);
    let ways = field.add(open, flavours);
    for n in 0..count.saturating_sub(1) {
        let next = match rule {
            // The new vertex enters one of n + lines edges or a new loop.
            LoopRule::All => field.mul(field.add(ways, field.encode(n as u64)), values[n]),
            // It is first on an open line, or it enters together with the
            // vertex before it.
            LoopRule::Furry => {
                let first = field.mul(open, values[n]);
                if n == 0 {
                    first
                } else {
                    let pair = field.mul(
                        field.encode(n as u64),
                        field.add(ways, field.encode(n as u64 - 1)),
                    );
                    field.add(first, field.mul(pair, values[n - 1]))
                }
            }
        };
        values.push(next);
    }
    values
}

/// Steps 3 to 5. Connected counts for every boundary that can occur as a piece.
///
/// The free electron is included. There is no free photon.
fn connected(
    ring: Ring,
    boundary: Boundary,
    rule: LoopRule,
    flavours: u64,
    factorials: &Factorials,
) -> Grid {
    let field = ring.field;
    let (lines, degree) = (
        boundary.fermion_lines,
        boundary.fermion_lines + boundary.photons,
    );

    // 1 / (2^k k!) for every k.
    let double_factorial = (1..ring.len as u64).fold(field.one(), |product, k| {
        field.mul(product, field.encode(2 * k))
    });
    let mut pairings = vec![field.inverse(double_factorial); ring.len];
    for k in (1..ring.len).rev() {
        pairings[k - 1] = field.mul(pairings[k], field.encode(2 * k as u64));
    }

    let mut all = Grid::zero(lines, degree);
    for (a, row) in all.rows.iter_mut().enumerate() {
        let count = degree - a + 2 * ring.len - 1;
        let fermions = fermion_contractions(field, a, rule, flavours, count);
        for (b, series) in row.iter_mut().enumerate() {
            let vertices = fermions[b..].iter().step_by(2);
            *series = vertices
                .zip(&pairings)
                .map(|(&n, &weight)| field.mul(n, weight))
                .collect();
        }
    }

    // Remove the components without external legs.
    let vacuum = ring.inverse(&all.rows[0][0]);
    for series in all.rows.iter_mut().flatten() {
        *series = ring.mul(series, &vacuum);
    }

    // Remove the components away from the first external leg.
    let mut connected = all.cleared();
    for (a, b) in all.monomials().skip(1) {
        let mut value = all.rows[a][b].clone();
        for c in a.min(1)..=a {
            for d in usize::from(a == 0)..=b {
                if (c, d) == (a, b) {
                    continue;
                }
                let choices = if a > 0 {
                    let sources = factorials.choose(a - 1, c - 1);
                    let sinks = factorials.choose(a, c);
                    field.mul(field.mul(sources, sinks), factorials.choose(b, d))
                } else {
                    factorials.choose(b - 1, d - 1)
                };
                let term = ring.mul(&connected.rows[c][d], &all.rows[a - c][b - d]);
                ring.sub_assign(&mut value, &ring.scale(&term, choices));
            }
        }
        connected.rows[a][b] = value;
    }
    connected
}

/// Steps 6 to 9. Diagrams without an internal bridge.
fn proper(
    ring: Ring,
    boundary: Boundary,
    rule: LoopRule,
    connected: &Grid,
    factorials: &Factorials,
) -> Series {
    let (lines, photons) = (boundary.fermion_lines, boundary.photons);

    // Step 6. A fermion edge can carry any number of tadpoles, which gives it
    // the weight 1 / bare. Charge conjugation removes them for `Furry`.
    let mut bare = ring.one();
    if rule == LoopRule::All {
        ring.sub_assign(&mut bare, &ring.shift(connected.rows[0][1].clone()));
    }
    let Branches { root, line, photon } =
        Branches::new(ring, boundary, connected, &bare, factorials);

    let target = match lines {
        0 => (0, photons - 1),
        _ => (lines - 1, photons),
    };
    let coefficient = substituted_coefficient(ring, root, &line, &photon, target);
    let labelled = [target.0, target.1, lines]
        .iter()
        .fold(coefficient, |series, &n| {
            ring.scale(&series, factorials.direct[n])
        });
    match rule {
        LoopRule::All => without_tadpoles(ring, &labelled, &bare),
        LoopRule::Furry => labelled,
    }
}

/// Step 7. What the legs of the proper piece at the first external leg can carry.
///
/// The first leg is an electron if there is one, and a photon otherwise.
struct Branches {
    /// All connected diagrams, seen from the first leg.
    root: Grid,
    /// Both ends of an open line.
    line: Grid,
    photon: Grid,
}

impl Branches {
    fn new(
        ring: Ring,
        boundary: Boundary,
        connected: &Grid,
        bare: &[u64],
        factorials: &Factorials,
    ) -> Self {
        let field = ring.field;
        let (lines, photons) = (boundary.fermion_lines, boundary.photons);
        // Without tadpoles, and with legs divided by the factorials of their
        // number. Every fermion edge and vertex takes one factor `bare`.
        let mut powers = vec![ring.one()];
        for n in 0..lines + photons {
            powers.push(ring.mul(&powers[n], bare));
        }
        let term = |c: usize, d: usize, divisors: [usize; 3]| {
            let weight = divisors.iter().fold(field.one(), |weight, &n| {
                field.mul(weight, factorials.inverse[n])
            });
            let series = ring.mul(&connected.rows[c][d], &powers[c + d]);
            ring.scale(&series, weight)
        };
        // A photon branch adds a pair of vertices to the piece that carries it.
        let step = ring.shift(ring.inverse(&ring.mul(bare, bare)));

        let empty = Grid::zero(lines.saturating_sub(1), lines + photons - 1);
        let mut photon = empty.clone();
        for (a, b) in empty.monomials().skip(1) {
            photon.rows[a][b] = ring.mul(&term(a, b + 1, [a, a, b]), &step);
        }
        if empty.degree() > 0 {
            ring.add_assign(&mut photon.rows[0][1], &ring.one());
        }

        let mut root = empty.clone();
        let mut line = empty.clone();
        if lines == 0 {
            for (a, b) in empty.monomials() {
                root.rows[a][b] = term(a, b + 1, [a, a, b]);
            }
        } else {
            let mut electron = empty.clone();
            for (a, b) in empty.monomials() {
                electron.rows[a][b] = term(a + 1, b, [a, a + 1, b]);
            }
            for (a, row) in electron.inverse(ring).rows.iter().enumerate() {
                for (b, series) in row.iter().enumerate() {
                    ring.sub_assign(&mut root.rows[a][b], series);
                }
            }
            ring.add_assign(&mut root.rows[0][0], &ring.one());
            let ends = electron.mul(&electron, ring);
            for a in 1..lines {
                let kept = line.rows[a].len();
                line.rows[a].clone_from_slice(&ends.rows[a - 1][..kept]);
            }
        }
        Self { root, line, photon }
    }
}

/// Step 8. One coefficient of the polynomial `g` with `g(line, photon) = root`.
///
/// `line` has the leading monomial `x` and `photon` has `j`. Monomials are
/// compared by total degree, then by the power of `x`.
fn substituted_coefficient(
    ring: Ring,
    mut root: Grid,
    line: &Grid,
    photon: &Grid,
    target: (usize, usize),
) -> Series {
    // powers[a][b] is line^a * photon^b.
    let mut powers: Vec<Vec<Grid>> = vec![Vec::new(); root.lines() + 1];
    for (a, b) in root.monomials() {
        let power = if b > 0 {
            powers[a][b - 1].mul(photon, ring)
        } else if a > 0 {
            powers[a - 1][0].mul(line, ring)
        } else {
            let mut one = root.cleared();
            one.rows[0][0] = ring.one();
            one
        };
        let coefficient = ring.mul(&root.rows[a][b], &ring.inverse(&power.rows[a][b]));
        if (a, b) == target {
            return coefficient;
        }
        for (c, row) in power.rows.iter().enumerate() {
            for (d, series) in row.iter().enumerate() {
                let term = ring.mul(&coefficient, series);
                ring.sub_assign(&mut root.rows[c][d], &term);
            }
        }
        powers[a].push(power);
    }
    unreachable!("the target is one of the monomials")
}

/// Step 9. The coefficients of `value` in powers of `z / bare^2`.
///
/// Lagrange's formula gives coefficient `k` as that of `z^k` in
/// `value * (1 - 2 * z * bare' / bare) * bare^(2 * k)`. Writing `k` as
/// `small + stride * large` needs about `2 * sqrt(len)` products.
fn without_tadpoles(ring: Ring, value: &[u64], bare: &[u64]) -> Series {
    let field = ring.field;
    let derivative: Series = (0..)
        .zip(bare)
        .map(|(k, &x)| field.mul(field.encode(2 * k), x))
        .collect();
    let mut correction = ring.one();
    ring.sub_assign(&mut correction, &ring.mul(&derivative, &ring.inverse(bare)));
    let square = ring.mul(bare, bare);

    let stride = (1..).find(|n| n * n >= ring.len).expect("finite length");
    let mut small = vec![ring.mul(value, &correction)];
    let mut jump = square.clone();
    for n in 1..stride {
        small.push(ring.mul(&small[n - 1], &square));
        jump = ring.mul(&jump, &square);
    }
    let mut large = ring.one();
    let mut coefficients = Series::with_capacity(ring.len);
    for block in 0..ring.len.div_ceil(stride) {
        if block > 0 {
            large = ring.mul(&large, &jump);
        }
        let reversed: Series = large.iter().rev().copied().collect();
        for start in small.iter().take(ring.len - block * stride) {
            let k = coefficients.len();
            coefficients.push(field.dot(&start[..=k], &reversed[ring.len - 1 - k..]));
        }
    }
    coefficients
}
