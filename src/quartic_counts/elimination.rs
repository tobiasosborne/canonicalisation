//! Variable elimination for the formal Gaussian generating function.
//!
//! Give `X_j` weight `j / 4`. Before any variable is integrated, every
//! monomial `z^k X_1^{e_1} X_2^{e_2} ...` has weight at most `k`. Integration
//! removes a variable and preserves this bound, so all exponents stay finite
//! below a chosen power of `z`.

use std::collections::HashMap;

use super::modular::Field;
use super::vertex::Monomials;

/// The summand `coefficient * z^degree * X^power` in the exponent.
struct LocalTerm {
    coefficient: u64,
    degree: usize,
    power: usize,
}

/// Exponents of the open variables, packed in ascending order of variable.
type Key = u128;

/// Returns the coefficients of `z^0` through `z^max` modulo the prime.
pub(super) fn generating_function(field: &Field, vertex: &Monomials, max: usize) -> Vec<u64> {
    let elimination = Elimination::new(field, vertex, max);
    let mut total = vec![0; max + 1];
    total[0] = field.one();
    for component in components(vertex, max) {
        let factor = elimination.component(&component);
        total = truncated_product(field, &total, &factor);
    }
    total.iter().map(|&value| field.decode(value)).collect()
}

/// Splits the variables into independent sets, each in ascending order.
///
/// Variable `j` is coupled to `2j` and `3j` when the corresponding monomial
/// occurs with a power of `z` up to `max`.
fn components(vertex: &Monomials, max: usize) -> Vec<Vec<usize>> {
    let limit = 4 * max;
    let mut assigned = vec![false; limit + 1];
    let mut components = Vec::new();
    for start in 1..=limit {
        if assigned[start] {
            continue;
        }
        assigned[start] = true;
        let mut component = vec![start];
        let mut next = 0;
        while next < component.len() {
            let j = component[next];
            next += 1;
            let mut visit = |other: usize| {
                if !std::mem::replace(&mut assigned[other], true) {
                    component.push(other);
                }
            };
            if vertex.p211 != 0 {
                if j <= max {
                    visit(2 * j);
                }
                if j % 2 == 0 && j / 2 <= max {
                    visit(j / 2);
                }
            }
            if vertex.p31 != 0 {
                if j <= max {
                    visit(3 * j);
                }
                if j % 3 == 0 && j / 3 <= max {
                    visit(j / 3);
                }
            }
        }
        component.sort_unstable();
        components.push(component);
    }
    components
}

fn truncated_product(field: &Field, left: &[u64], right: &[u64]) -> Vec<u64> {
    let reversed: Vec<u64> = right.iter().rev().copied().collect();
    let length = left.len();
    (1..=length)
        .map(|terms| field.dot(&left[..terms], &reversed[length - terms..]))
        .collect()
}

struct Elimination<'a> {
    field: &'a Field,
    vertex: &'a Monomials,
    max: usize,
    // Entry `i` is the inverse of `i`. Entry zero is unused.
    inverses: Vec<u64>,
}

impl<'a> Elimination<'a> {
    fn new(field: &'a Field, vertex: &'a Monomials, max: usize) -> Self {
        assert!(field.prime() > 4 * max as u64 + 24);
        let inverses = std::iter::once(0)
            .chain((1..=4 * max.max(6)).map(|value| field.inverse(field.encode(value as u64))))
            .collect();
        Self {
            field,
            vertex,
            max,
            inverses,
        }
    }

    /// Returns `weight / (24 r)`, the coefficient of a monomial of a vertex cycle.
    fn coefficient(&self, weight: i64, r: usize) -> u64 {
        let field = self.field;
        let scale = field.mul(self.inverses[24], self.inverses[r]);
        field.mul(field.encode_signed(weight), scale)
    }

    /// Returns `coefficient^i / i!` for `i` from zero to `count`.
    fn exponential(&self, coefficient: u64, count: usize) -> Vec<u64> {
        let mut terms = vec![self.field.one()];
        for i in 1..=count {
            let step = self.field.mul(coefficient, self.inverses[i]);
            terms.push(self.field.mul(terms[i - 1], step));
        }
        terms
    }

    /// Returns the Gaussian moments of `X_j` with mean `[2 | j]` and variance `j`.
    fn moments(&self, j: usize) -> Vec<u64> {
        let field = self.field;
        let variance = field.encode(j as u64);
        let mut moments = vec![field.one()];
        for power in 1..=4 * self.max / j {
            let mut moment = if j % 2 == 0 { moments[power - 1] } else { 0 };
            if power >= 2 {
                let choices = field.mul(field.encode(power as u64 - 1), variance);
                moment = field.add(moment, field.mul(choices, moments[power - 2]));
            }
            moments.push(moment);
        }
        moments
    }

    /// Lists the summands of the exponent that involve no variable except `X_j`.
    fn local_terms(&self, j: usize) -> Vec<LocalTerm> {
        let vertex = self.vertex;
        let mut terms = Vec::new();
        let mut push = |weight: i64, r: usize, power: usize| {
            if weight != 0 && r <= self.max {
                terms.push(LocalTerm {
                    coefficient: self.coefficient(weight, r),
                    degree: r,
                    power,
                });
            }
        };
        push(vertex.p1111, j, 4);
        push(vertex.p11, j, 2);
        push(vertex.unit, j, 0);
        if j % 2 == 0 {
            push(vertex.p22, j / 2, 2);
            push(vertex.p2, j / 2, 1);
        }
        if j % 4 == 0 {
            push(vertex.p4, j / 4, 1);
        }
        terms
    }

    /// Integrates out one connected set of variables, least index first.
    fn component(&self, component: &[usize]) -> Vec<u64> {
        // The field of `X_j` begins at `offsets[j]` relative to its own component.
        let mut offsets = HashMap::with_capacity(component.len());
        let mut offset = 0;
        for &j in component {
            offsets.insert(j, offset);
            offset += bits(4 * self.max / j);
        }

        let mut one = vec![0; self.max + 1];
        one[0] = self.field.one();
        let mut state = HashMap::from([(0, one)]);
        for (index, &j) in component.iter().enumerate() {
            let shift = |other: usize| offsets.get(&other).map(|offset| offset - offsets[&j]);
            let open = &component[index..];
            state = self.integrate(state, open, shift(2 * j), shift(3 * j));
        }
        state.remove(&0).unwrap_or_else(|| vec![0; self.max + 1])
    }

    /// Integrates over the first open variable.
    ///
    /// Each row holds the coefficients of `z^0` through `z^max`.
    fn integrate(
        &self,
        state: HashMap<Key, Vec<u64>>,
        open: &[usize],
        double: Option<u32>,
        triple: Option<u32>,
    ) -> HashMap<Key, Vec<u64>> {
        let j = open[0];
        let width = bits(4 * self.max / j);
        let mask = (1 << width) - 1;
        let moments = self.moments(j);
        let local_terms = self.local_terms(j);
        let link = |weight: i64, target: Option<u32>| {
            let links = if weight != 0 && target.is_some() {
                self.max / j
            } else {
                0
            };
            let coefficient = if links == 0 {
                0
            } else {
                self.coefficient(weight, j)
            };
            self.exponential(coefficient, links)
        };
        let doubles = link(self.vertex.p211, double);
        let triples = link(self.vertex.p31, triple);
        let double = double.unwrap_or(0);
        let triple = triple.unwrap_or(0);

        let mut groups: HashMap<Key, Vec<(usize, Vec<u64>)>> = HashMap::new();
        for (key, row) in state {
            let group = groups.entry(key >> width).or_default();
            group.push(((key & mask) as usize, row));
        }

        let mut result: HashMap<Key, Vec<u64>> = HashMap::new();
        for (rest, rows) in groups {
            let table = Table::new(self, j, weight(rest, &open[1..], self.max), &rows);
            let table = table.multiply(&local_terms);
            let reach = (self.max - table.least) / j;
            let most = if doubles.len() > 1 { 2 * reach } else { reach };
            for power in 0..=most {
                let mut integral = Vec::new();
                // Take `c` factors X_j^2 X_{2j} and `d` factors X_j X_{3j}.
                for c in power.saturating_sub(triples.len() - 1).div_ceil(2)
                    ..=(power / 2).min(doubles.len() - 1)
                {
                    let d = power - 2 * c;
                    if d >= triples.len() || c + d > reach {
                        continue;
                    }
                    if integral.is_empty() {
                        // The least degree added by any choice of `c` and `d`.
                        let added = if doubles.len() > 1 {
                            power.div_ceil(2)
                        } else {
                            power
                        };
                        integral = table.integral(&moments[power..], self.max - j * added);
                    }
                    let key = (rest << width) + ((c as Key) << double) + ((d as Key) << triple);
                    let factor = self.field.mul(doubles[c], triples[d]);
                    let added = j * (c + d);
                    let target = result
                        .entry(key >> width)
                        .or_insert_with(|| vec![0; self.max + 1]);
                    let start = table.least;
                    self.field.add_scaled(
                        &mut target[start + added..],
                        factor,
                        &integral[..=self.max - added - start],
                    );
                }
            }
        }
        result
    }
}

/// Returns the least bit width that holds `value`.
fn bits(value: usize) -> u32 {
    usize::BITS - value.leading_zeros()
}

/// Returns the sum of `variable * exponent` over the packed exponents.
fn weight(mut key: Key, variables: &[usize], max: usize) -> usize {
    let mut weight = 0;
    for &variable in variables {
        if key == 0 {
            break;
        }
        let width = bits(4 * max / variable);
        weight += variable * (key & ((1 << width) - 1)) as usize;
        key >>= width;
    }
    weight
}

/// Coefficients in `z` and the next variable, with all others at fixed exponents.
struct Table<'a> {
    elimination: &'a Elimination<'a>,
    variable: usize,
    // Four times the weight carried by the other open variables.
    rest: usize,
    // Least possible degree in `z`.
    least: usize,
    stride: usize,
    // Row `k - least` lists the powers of the variable at degree `k`.
    entries: Vec<u64>,
}

impl<'a> Table<'a> {
    fn new(
        elimination: &'a Elimination<'a>,
        variable: usize,
        rest: usize,
        rows: &[(usize, Vec<u64>)],
    ) -> Self {
        let max = elimination.max;
        let least = rest.div_ceil(4);
        let stride = (4 * max - rest) / variable + 1;
        let mut entries = vec![0; stride * (max + 1 - least)];
        for (power, row) in rows {
            for (degree, &value) in row[least..].iter().enumerate() {
                entries[degree * stride + power] = value;
            }
        }
        Self {
            elimination,
            variable,
            rest,
            least,
            stride,
            entries,
        }
    }

    /// Returns the number of powers that can occur at degree `least + row`.
    fn length(&self, row: usize) -> usize {
        (4 * (self.least + row) - self.rest) / self.variable + 1
    }

    /// Multiplies by the exponential of the sum of the terms.
    fn multiply(mut self, terms: &[LocalTerm]) -> Self {
        let last = self.elimination.max - self.least;
        for term in terms {
            let exponential = self
                .elimination
                .exponential(term.coefficient, last / term.degree);
            // Descending order leaves every source row unmodified.
            for row in (term.degree..=last).rev() {
                let (sources, target) = self.entries.split_at_mut(row * self.stride);
                for (count, &factor) in exponential.iter().enumerate().skip(1) {
                    let Some(source) = row.checked_sub(count * term.degree) else {
                        break;
                    };
                    let length = (4 * (self.least + source) - self.rest) / self.variable + 1;
                    let start = source * self.stride;
                    self.elimination.field.add_scaled(
                        &mut target[count * term.power..self.stride],
                        factor,
                        &sources[start..start + length],
                    );
                }
            }
        }
        self
    }

    /// Pairs the powers of the variable with consecutive moments.
    ///
    /// The result lists the degrees `least` through `last`.
    fn integral(&self, moments: &[u64], last: usize) -> Vec<u64> {
        (0..=last - self.least)
            .map(|row| {
                let start = row * self.stride;
                let entries = &self.entries[start..start + self.length(row)];
                self.elimination.field.dot(entries, moments)
            })
            .collect()
    }
}
