use super::{Cycles, Filter, Process, SizeError, generate};
use crate::order::Order;
use std::collections::BTreeMap;
use std::ops::ControlFlow;

/// A bin with constant symmetry factor and fermion cycle type.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Sector {
    /// Lengths after inserting the external photons, sorted increasingly.
    pub cycles: Vec<usize>,
    /// Whether deletion of every single internal edge preserves connectivity.
    pub one_pi: bool,
    /// Order of the vertex stabiliser. The unsigned weight per class is 1/order.
    pub order: usize,
}

/// Unsigned diagram counts separated by their relative fermionic sign.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Multiplicity {
    pub positive: Order,
    pub negative: Order,
}

impl Multiplicity {
    /// The sum of both sign counts.
    pub fn total(&self) -> Order {
        let mut sum = self.positive.clone();
        sum += &self.negative;
        sum
    }
}

/// Exact histogram of filtered connected classes.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Census {
    vertices: usize,
    rows: BTreeMap<Sector, Multiplicity>,
}

impl Census {
    /// Keep exactly this many closed fermion cycles in the final histogram.
    /// The selection also applies to [`Self::total`] and [`Self::labelled`].
    #[must_use]
    pub fn with_closed_loops(mut self, count: usize) -> Self {
        self.rows.retain(|sector, _| sector.cycles.len() == count);
        self
    }

    /// Counts by final closed-loop lengths, bridge status and automorphism order.
    pub fn rows(&self) -> &BTreeMap<Sector, Multiplicity> {
        &self.rows
    }

    /// Total number of isomorphism classes.
    pub fn total(&self) -> Order {
        let mut sum = Order::zero();
        for row in self.rows.values() {
            sum += &row.positive;
            sum += &row.negative;
        }
        sum
    }

    /// Assign distinct vertex names, multiplying each count by n!/|Aut|.
    /// Dividing the returned pair by n! gives the exact positive and
    /// negative symmetry masses, also for vacuum graphs.
    pub fn labelled(&self) -> Multiplicity {
        let mut positive = Order::zero();
        let mut negative = Order::zero();
        let factorial: Order = (2..=self.vertices).product();
        for (sector, counts) in &self.rows {
            let mut orbit = factorial.clone();
            orbit.div_exact_assign(sector.order);
            positive += &(&orbit * &counts.positive);
            negative += &(&orbit * &counts.negative);
        }
        Multiplicity { positive, negative }
    }
}

type Table = BTreeMap<Sector, Order>;

impl Process {
    /// Enumerate connected cores and sum all boundary label assignments
    /// and photon insertions exactly, with arbitrary-size integer counts.
    ///
    /// # Errors
    /// Returns [`SizeError`] for unrepresentable dimensions.
    pub fn census(self, filter: Filter) -> Result<Census, SizeError> {
        let Some(size) = self.size(filter)? else {
            return Ok(Census::default());
        };
        let mut table = Table::new();
        let mut key = Sector {
            cycles: Vec::new(),
            one_pi: false,
            order: 1,
        };
        let one = Order::one();
        let _: ControlFlow<()> = generate::cores(self, filter, size, |core| {
            key.cycles.clear();
            key.cycles.extend_from_slice(core.cycles);
            key.cycles.sort_unstable();
            key.one_pi = core.one_pi;
            key.order = core.order;
            if let Some(count) = table.get_mut(&key) {
                *count += &one;
            } else {
                table.insert(key.clone(), one.clone());
            }
            ControlFlow::Continue(())
        });
        for n in size.core..size.n {
            table = insert(table, self.pairs, n, filter.one_pi);
        }

        // Fermion 0 pins the first source, all sinks remain free.
        // For f >= 2 a fixed sink transposition pairs opposite signs.
        let mut factor: Order = (2..=self.pairs).chain(2..self.pairs).product();
        if self.pairs >= 2 {
            factor.div_exact_assign(2);
        }
        let mut result = Census {
            vertices: size.n,
            rows: BTreeMap::new(),
        };
        for (sector, count) in table {
            if filter.cycles == Cycles::Even && sector.cycles.iter().any(|k| k % 2 != 0) {
                continue;
            }
            let mass = &count * &factor;
            let (positive, negative) = if self.pairs >= 2 {
                (mass.clone(), mass)
            } else if sector.cycles.len() % 2 == 0 {
                (mass, Order::zero())
            } else {
                (Order::zero(), mass)
            };
            result
                .rows
                .insert(sector, Multiplicity { positive, negative });
        }
        Ok(result)
    }
}

// One labelled insertion step. Subdividing any internal arc preserves bridge
// status. Extending an open end creates a bridge. A circle of length k has
// k choices, including the formerly single arc of a self-loop.
fn insert(table: Table, pairs: usize, n: usize, only_proper: bool) -> Table {
    let mut next = Table::new();
    for (sector, count) in table {
        let mut add = |key, choices| {
            if choices != 0 {
                let mut scaled = count.clone();
                scaled *= choices;
                *next.entry(key).or_default() += &scaled;
            }
        };
        let mut open = n - pairs;
        for (i, &length) in sector.cycles.iter().enumerate() {
            open -= length;
            let mut child = sector.clone();
            child.cycles[i] += 1;
            child.cycles.sort_unstable();
            add(child, length);
        }
        if !only_proper && pairs != 0 {
            add(
                Sector {
                    one_pi: false,
                    ..sector.clone()
                },
                2 * pairs,
            );
        }
        add(sector, open);
    }
    next
}
