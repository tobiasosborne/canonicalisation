//! Curvature of explicit metrics, modulo a prime.
//!
//! The coefficients of a polynomial metric are residues. Differentiation and
//! inversion of the metric at the origin need no division except by two, so
//! every identity between scalars with rational coefficients has to hold here,
//! unless the prime divides a denominator. This tests the signs, slots and
//! remainders of all relations without using any of them. Conversely, scalars
//! whose values on some metrics are linearly independent modulo the prime are
//! independent over the rationals.

use std::collections::HashMap;

use super::Error;
use super::case::MAX_SLOTS;
use super::contraction::{Connected, Contraction, Monomial};
use super::modular::{PRIME, Residues, add, inverse, mul, neg};

/// Limit on the number of components of one tensor.
pub const MAX_COMPONENTS: usize = 1 << 20;

/// The curvature and its covariant derivatives at one point of a metric.
///
/// Components refer to an orthonormal frame, so positions of indices do not
/// matter. The commutator is `T(c;a,b) - T(c;b,a) = R(b,a,c,e) T(e)`, and the
/// Ricci tensor `R(a,e,b,e)` of a round sphere is positive.
#[derive(Clone, Debug)]
pub struct Geometry {
    dimension: usize,
    // Entry `k` has the components of the derivative of order `k`.
    curvatures: Vec<Vec<u64>>,
    form: Vec<u64>,
}

/// Polynomials in the coordinates, truncated by total degree.
struct Series {
    variables: usize,
    // `sizes[k]` monomials have degree at most `k`. They come first.
    sizes: Vec<usize>,
    // Triples `(a, b, c)` with `x^a x^b = x^c`, sorted by the degree of `c`.
    products: Vec<(u32, u32, u32)>,
    // Number of such triples up to each degree.
    ends: Vec<usize>,
    // `raise[v][a]` is the monomial `x_v x^a`, and its exponent of `x_v`.
    raise: Vec<Vec<(usize, u64)>>,
}

impl Series {
    fn new(variables: usize, degree: usize) -> Self {
        let mut monomials: Vec<Vec<u8>> = vec![vec![0; variables]];
        let mut sizes = vec![1];
        let mut start = 0;
        for _ in 0..degree {
            let end = monomials.len();
            for i in start..end {
                // Raise only at or after the last variable that occurs.
                let last = monomials[i].iter().rposition(|&e| e > 0).unwrap_or(0);
                for v in last..variables {
                    let mut next = monomials[i].clone();
                    next[v] += 1;
                    monomials.push(next);
                }
            }
            start = end;
            sizes.push(monomials.len());
        }
        let index: HashMap<&[u8], usize> = monomials.iter().map(Vec::as_slice).zip(0..).collect();
        let sum = |a: &[u8], b: &[u8]| -> Vec<u8> { a.iter().zip(b).map(|(x, y)| x + y).collect() };
        let mut products = Vec::new();
        for (a, x) in monomials.iter().enumerate() {
            for (b, y) in monomials.iter().enumerate() {
                if let Some(&c) = index.get(sum(x, y).as_slice()) {
                    products.push((a as u32, b as u32, c as u32));
                }
            }
        }
        products.sort_unstable_by_key(|&(a, b, c)| (c, a, b));
        let ends = (sizes.iter())
            .map(|&size| products.partition_point(|&(_, _, c)| (c as usize) < size))
            .collect();
        let raise = (0..variables)
            .map(|v| {
                monomials
                    .iter()
                    .filter_map(|m| {
                        let mut next = m.clone();
                        next[v] += 1;
                        index.get(next.as_slice()).map(|&i| (i, u64::from(next[v])))
                    })
                    .collect()
            })
            .collect();
        drop(index);
        Self {
            variables,
            sizes,
            products,
            ends,
            raise,
        }
    }

    /// Adds `factor * a * b` up to a degree.
    fn add_product(&self, out: &mut [u64], factor: u64, a: &[u64], b: &[u64], degree: usize) {
        for &(i, j, k) in &self.products[..self.ends[degree]] {
            let (x, y) = (a[i as usize], b[j as usize]);
            if x != 0 && y != 0 {
                let value = mul(factor, mul(x, y));
                out[k as usize] = add(out[k as usize], value);
            }
        }
    }

    /// The derivative along a variable, up to one degree less than given.
    fn derivative(&self, a: &[u64], variable: usize, degree: usize) -> Vec<u64> {
        (0..self.sizes[degree - 1])
            .map(|i| {
                let (j, exponent) = self.raise[variable][i];
                mul(exponent, a[j])
            })
            .collect()
    }
}

impl Geometry {
    /// Chooses a metric at random and differentiates its curvature.
    ///
    /// The metric is the identity at the origin plus a polynomial without
    /// constant term, of degree `derivatives + 2`. Its first derivatives do
    /// not vanish. The antisymmetric tensor has arbitrary components, except
    /// that it is the volume form in dimension four.
    ///
    /// # Errors
    ///
    /// Fails if the dimension is zero or the last derivative has more than
    /// [`MAX_COMPONENTS`] components.
    pub fn random(dimension: usize, derivatives: usize, seed: u64) -> Result<Self, Error> {
        let size = (u32::try_from(derivatives).ok())
            .and_then(|k| dimension.checked_pow(k.checked_add(4)?))
            .filter(|&size| size <= MAX_COMPONENTS && derivatives < MAX_SLOTS);
        if dimension == 0 || size.is_none() {
            return Err(Error::Components);
        }
        let n = dimension;
        let top = derivatives + 2;
        let series = Series::new(n, top);
        let mut random = Residues::new(seed);
        let zero = |degree: usize| vec![0_u64; series.sizes[degree]];
        // The metric and its deviation from the identity.
        let mut deviation = vec![zero(top); n * n];
        for i in 0..n {
            for j in i..n {
                let values: Vec<u64> = (1..series.sizes[top]).map(|_| random.next()).collect();
                deviation[i * n + j][1..].copy_from_slice(&values);
                deviation[j * n + i][1..].copy_from_slice(&values);
            }
        }
        let minus = PRIME - 1;
        // The inverse satisfies h = 1 - deviation * h. Each pass fixes one degree.
        let identity = |i: usize, j: usize, degree: usize| {
            let mut one = zero(degree);
            one[0] = u64::from(i == j);
            one
        };
        let mut raised: Vec<Vec<u64>> = (0..n * n)
            .map(|k| identity(k / n, k % n, top - 1))
            .collect();
        for _ in 1..top {
            raised = (0..n * n)
                .map(|k| {
                    let mut out = identity(k / n, k % n, top - 1);
                    for l in 0..n {
                        let (a, b) = (&deviation[k / n * n + l], &raised[l * n + k % n]);
                        series.add_product(&mut out, minus, a, b, top - 1);
                    }
                    out
                })
                .collect();
        }
        // First kind [k; i j] and then the connection with k raised.
        let half = inverse(2);
        let slope: Vec<Vec<u64>> = (0..n * n * n)
            .map(|k| series.derivative(&deviation[k % (n * n)], k / (n * n), top))
            .collect();
        let first: Vec<Vec<u64>> = (0..n * n * n)
            .map(|index| {
                let (k, i, j) = (index / (n * n), index / n % n, index % n);
                let term = |v: usize, a: usize, b: usize| &slope[(v * n + a) * n + b];
                (0..series.sizes[top - 1])
                    .map(|m| {
                        let sum = add(term(i, j, k)[m], term(j, i, k)[m]);
                        mul(half, add(sum, neg(term(k, i, j)[m])))
                    })
                    .collect()
            })
            .collect();
        let connection: Vec<Vec<u64>> = (0..n * n * n)
            .map(|index| {
                let mut out = zero(top - 1);
                for l in 0..n {
                    let lower = &first[l * n * n + index % (n * n)];
                    series.add_product(
                        &mut out,
                        1,
                        &raised[index / (n * n) * n + l],
                        lower,
                        top - 1,
                    );
                }
                out
            })
            .collect();
        let gamma = |k: usize, i: usize, j: usize| &connection[(k * n + i) * n + j];
        // R(a,b,c)^d = d_b G^d_ac - d_a G^d_bc + G^e_ac G^d_be - G^e_bc G^d_ae.
        let mixed: Vec<Vec<u64>> = (0..n.pow(4))
            .map(|index| {
                let [a, b, c, d] = digits(index, n);
                let plus = series.derivative(gamma(d, a, c), b, top - 1);
                let subtract = series.derivative(gamma(d, b, c), a, top - 1);
                let mut out: Vec<u64> = plus
                    .iter()
                    .zip(&subtract)
                    .map(|(&x, &y)| add(x, neg(y)))
                    .collect();
                for e in 0..n {
                    series.add_product(&mut out, 1, gamma(e, a, c), gamma(d, b, e), top - 2);
                    series.add_product(&mut out, minus, gamma(e, b, c), gamma(d, a, e), top - 2);
                }
                out
            })
            .collect();
        let mut tensor: Vec<Vec<u64>> = (0..n.pow(4))
            .map(|index| {
                let (rest, d) = (index / n * n, index % n);
                let mut out = mixed[index].clone();
                for e in 0..n {
                    series.add_product(
                        &mut out,
                        1,
                        &mixed[rest + e],
                        &deviation[e * n + d],
                        top - 2,
                    );
                }
                out
            })
            .collect();
        let mut curvatures = vec![tensor.iter().map(|s| s[0]).collect()];
        for k in 1..=derivatives {
            let degree = derivatives - k;
            tensor = (0..n.pow(4 + k as u32))
                .map(|index| {
                    let (old, e) = (index / n, index % n);
                    let mut out = series.derivative(&tensor[old], e, degree + 1);
                    let mut stride = 1;
                    for _ in 0..3 + k {
                        let slot = old / stride % n;
                        for f in 0..n {
                            let other = old - slot * stride + f * stride;
                            let (g, t) = (gamma(f, e, slot), &tensor[other]);
                            series.add_product(&mut out, minus, g, t, degree);
                        }
                        stride *= n;
                    }
                    out
                })
                .collect();
            curvatures.push(tensor.iter().map(|s| s[0]).collect());
        }
        debug_assert_eq!(series.variables, n);
        let mut form = vec![0; n.pow(4)];
        for index in 0..form.len() {
            let mut slots: [usize; 4] = digits(index, n);
            let mut odd = false;
            for i in 1..4 {
                for j in (0..i).rev() {
                    if slots[j] > slots[j + 1] {
                        slots.swap(j, j + 1);
                        odd = !odd;
                    }
                }
            }
            if slots.windows(2).all(|w| w[0] < w[1]) {
                let sorted = slots.iter().fold(0, |sum, &s| sum * n + s);
                if sorted == index {
                    // In dimension four this is the volume form.
                    form[index] = if n == 4 { 1 } else { random.next() };
                } else {
                    form[index] = if odd { neg(form[sorted]) } else { form[sorted] };
                }
            }
        }
        Ok(Self {
            dimension,
            curvatures,
            form,
        })
    }

    /// The dimension of the manifold.
    pub fn dimension(&self) -> usize {
        self.dimension
    }

    /// The components of the curvature with this many derivatives.
    ///
    /// The four slots of the curvature come first, then the derivatives from
    /// the innermost. The last index varies fastest.
    pub fn components(&self, derivatives: usize) -> Option<&[u64]> {
        self.curvatures.get(derivatives).map(Vec::as_slice)
    }

    /// The value of a product as a residue modulo `2^61 - 1`.
    ///
    /// Returns `None` if some factor has more derivatives than available, or
    /// some intermediate tensor more than [`MAX_COMPONENTS`] components.
    pub fn evaluate(&self, contraction: &Contraction) -> Option<u64> {
        let mut tensors = Vec::new();
        for factor in contraction.factors() {
            let values = self.curvatures.get(factor.len() - 4)?;
            tensors.push(self.trace(factor, values));
        }
        if let Some(slots) = contraction.alternating() {
            tensors.push(self.trace(&slots, &self.form));
        }
        // The empty product is one.
        let mut product = Partial {
            names: Vec::new(),
            values: vec![1],
        };
        while !tensors.is_empty() {
            // Continue with the factor that brings the fewest new names.
            let new = |t: &Partial| {
                t.names
                    .iter()
                    .filter(|n| !product.names.contains(n))
                    .count()
            };
            let next = (0..tensors.len())
                .min_by_key(|&i| new(&tensors[i]))
                .expect("nonempty");
            product = self.contract(&product, &tensors.swap_remove(next))?;
        }
        Some(product.values[0])
    }

    /// The value of a product of connected scalars.
    ///
    /// Returns `None` under the conditions of [`Self::evaluate`].
    pub fn evaluate_monomial(&self, monomial: &Monomial) -> Option<u64> {
        monomial
            .parts()
            .iter()
            .try_fold(1, |value, part: &Connected| {
                Some(mul(value, self.evaluate(&part.contraction())?))
            })
    }

    /// Sums over the names that occur twice in one factor.
    fn trace(&self, slots: &[u8], values: &[u64]) -> Partial {
        let twice = |name: &u8| slots.iter().filter(|n| *n == name).count() == 2;
        let names: Vec<u8> = slots.iter().copied().filter(|n| !twice(n)).collect();
        if names.len() == slots.len() {
            return Partial {
                names,
                values: values.to_vec(),
            };
        }
        let mut sums: Vec<u8> = slots.iter().copied().filter(twice).collect();
        sums.sort_unstable();
        sums.dedup();
        let kept = self.strides(&names, slots);
        let summed = self.strides(&sums, slots);
        let inner = self.offsets(&summed);
        let values = (self.offsets(&kept).iter())
            .map(|&base| inner.iter().fold(0, |sum, &i| add(sum, values[base + i])))
            .collect();
        Partial { names, values }
    }

    fn contract(&self, a: &Partial, b: &Partial) -> Option<Partial> {
        let (shared, mut names): (Vec<u8>, Vec<u8>) =
            a.names.iter().partition(|n| b.names.contains(n));
        let first = names.len();
        names.extend(b.names.iter().filter(|n| !a.names.contains(n)));
        (self.dimension.checked_pow(names.len() as u32)).filter(|&size| size <= MAX_COMPONENTS)?;
        let left = self.offsets(&self.strides(&names[..first], &a.names));
        let right = self.offsets(&self.strides(&names[first..], &b.names));
        let inner: Vec<(usize, usize)> =
            (self.offsets(&self.strides(&shared, &a.names)).into_iter())
                .zip(self.offsets(&self.strides(&shared, &b.names)))
                .collect();
        let mut values = Vec::with_capacity(left.len() * right.len());
        for &i in &left {
            for &j in &right {
                values.push(inner.iter().fold(0, |sum, &(k, l)| {
                    add(sum, mul(a.values[i + k], b.values[j + l]))
                }));
            }
        }
        Some(Partial { names, values })
    }

    /// The step in memory for each name, summed over its occurrences.
    fn strides(&self, names: &[u8], slots: &[u8]) -> Vec<usize> {
        names
            .iter()
            .map(|name| {
                let mut step = 1;
                let mut total = 0;
                for slot in slots.iter().rev() {
                    total += if slot == name { step } else { 0 };
                    step *= self.dimension;
                }
                total
            })
            .collect()
    }

    /// Memory offsets for all values of some names. The last varies fastest.
    fn offsets(&self, strides: &[usize]) -> Vec<usize> {
        strides.iter().fold(vec![0], |all, &stride| {
            (all.iter())
                .flat_map(|&base| (0..self.dimension).map(move |x| base + x * stride))
                .collect()
        })
    }
}

/// A tensor with distinct names on its slots.
struct Partial {
    names: Vec<u8>,
    values: Vec<u64>,
}

fn digits(index: usize, base: usize) -> [usize; 4] {
    [
        index / base.pow(3),
        index / base.pow(2) % base,
        index / base % base,
        index % base,
    ]
}
