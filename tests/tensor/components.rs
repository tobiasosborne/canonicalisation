//! Monomials evaluated on random tensors that obey their declarations.
//!
//! A component is a matrix over an exterior algebra. An odd tensor has odd
//! components, so that two of them anticommute. An ordered one has arbitrary
//! 2 × 2 matrices, the others have multiples of the unit matrix. A product is
//! multiplied out in the order in which it is written and summed over all
//! values of the contracted indices. The canonical form has to give the same
//! value with its sign. A zero has to vanish for every choice of components.

use std::collections::BTreeSet;

use canonicalisation::Sign;
use canonicalisation::tensor::{Declarations, Grade, Metric, Monomial, Space, TensorKind};

use crate::random::{Limits, Random, problem};

const PRIME: u64 = 2_147_483_647;
/// The number of generators of the exterior algebra.
const ODD_DIRECTIONS: usize = 4;
const FORMS: usize = 1 << ODD_DIRECTIONS;

type Value = [[u64; FORMS]; 4];

fn unit() -> Value {
    let mut value = [[0; FORMS]; 4];
    value[0][0] = 1;
    value[3][0] = 1;
    value
}

/// The sign of moving the directions of `b` past the greater ones of `a`.
fn reorders_oddly(a: usize, b: usize) -> bool {
    let passed = (0..ODD_DIRECTIONS).filter(|bit| b >> bit & 1 == 1);
    passed.map(|bit| (a >> (bit + 1)).count_ones()).sum::<u32>() % 2 == 1
}

fn multiply(a: &Value, b: &Value) -> Value {
    let mut result = [[0; FORMS]; 4];
    for entry in 0..8 {
        let (row, middle, column) = (entry >> 2, entry >> 1 & 1, entry & 1);
        let (left, right) = (&a[2 * row + middle], &b[2 * middle + column]);
        for (i, &x) in left.iter().enumerate().filter(|&(_, &x)| x != 0) {
            for (j, &y) in right
                .iter()
                .enumerate()
                .filter(|&(j, &y)| y != 0 && i & j == 0)
            {
                let term = x * y % PRIME;
                let term = if reorders_oddly(i, j) {
                    PRIME - term
                } else {
                    term
                };
                let sum = &mut result[2 * row + column][i | j];
                *sum = (*sum + term) % PRIME;
            }
        }
    }
    result
}

fn add_scaled(sum: &mut Value, value: &Value, negative: bool) {
    for (sum, value) in sum.iter_mut().flatten().zip(value.iter().flatten()) {
        let term = if negative {
            (PRIME - value) % PRIME
        } else {
            *value
        };
        *sum = (*sum + term) % PRIME;
    }
}

/// How many values an index has, and how many a contraction sums over.
fn dimensions(metric: Metric) -> (usize, usize) {
    match metric {
        Metric::Symmetric => (3, 3),
        Metric::Antisymmetric => (2, 2),
        // Upper and lower indices belong to different spaces.
        Metric::None => (4, 2),
    }
}

/// The signed slot permutations of a tensor.
fn slot_group(kind: &TensorKind) -> Vec<(bool, Vec<usize>)> {
    let one = (false, (0..kind.slots.len()).collect::<Vec<_>>());
    let mut group = BTreeSet::from([one.clone()]);
    let mut open = vec![one];
    while let Some((negative, positions)) = open.pop() {
        for slot_move in &kind.moves {
            let next = (
                negative ^ slot_move.negative,
                slot_move
                    .positions
                    .iter()
                    .map(|&slot| positions[slot])
                    .collect(),
            );
            if group.insert(next.clone()) {
                open.push(next);
            }
        }
    }
    group.into_iter().collect()
}

/// All components of one tensor, with the last slot running fastest.
struct Table {
    sizes: Vec<usize>,
    values: Vec<Value>,
}

impl Table {
    fn index(&self, components: &[usize]) -> usize {
        let pairs = components.iter().zip(&self.sizes);
        pairs.fold(0, |index, (component, size)| index * size + component)
    }

    fn random(random: &mut Random, declarations: &Declarations, kind: &TensorKind) -> Self {
        let sizes: Vec<_> = kind
            .slots
            .iter()
            .map(|&index_type| dimensions(declarations.types[index_type]).0)
            .collect();
        let count = sizes.iter().product();
        let parity = u32::from(kind.grade == Grade::Odd);
        let raw = (0..count)
            .map(|_| {
                let mut value = [[0; FORMS]; 4];
                for form in (0..FORMS).filter(|form| form.count_ones() % 2 == parity) {
                    if kind.ordered {
                        value
                            .iter_mut()
                            .for_each(|entry| entry[form] = random.below(1 << 30) as u64);
                    } else {
                        value[0][form] = random.below(1 << 30) as u64;
                        value[3][form] = value[0][form];
                    }
                }
                value
            })
            .collect();
        let raw = Self { sizes, values: raw };
        // Averaging over the slot group makes the symmetry exact.
        let group = slot_group(kind);
        let mut values = vec![[[0; FORMS]; 4]; count];
        let mut components = vec![0; kind.slots.len()];
        for value in &mut values {
            for (negative, positions) in &group {
                let moved: Vec<_> = positions.iter().map(|&slot| components[slot]).collect();
                add_scaled(value, &raw.values[raw.index(&moved)], *negative);
            }
            for (component, size) in components.iter_mut().zip(&raw.sizes).rev() {
                *component += 1;
                if *component < *size {
                    break;
                }
                *component = 0;
            }
        }
        Self {
            sizes: raw.sizes,
            values,
        }
    }
}

fn evaluate(
    declarations: &Declarations,
    tables: &[Table],
    names: &[usize],
    monomial: &Monomial,
) -> Value {
    let metrics: Vec<_> = declarations
        .types
        .iter()
        .zip(&monomial.pairs)
        .flat_map(|(&metric, &pairs)| std::iter::repeat_n(metric, pairs))
        .collect();
    let mut sum = [[0; FORMS]; 4];
    let mut summed = vec![0; metrics.len()];
    loop {
        let mut negative = false;
        let mut product = unit();
        for factor in &monomial.factors {
            let components: Vec<_> = factor
                .labels
                .iter()
                .map(|&label| {
                    let Some(end) = label.checked_sub(names.len()) else {
                        return names[label];
                    };
                    let value = summed[end / 2];
                    match (metrics[end / 2], end % 2) {
                        (Metric::Antisymmetric, 1) => {
                            // Lower the index by the form with entries 1, -1.
                            negative ^= value % 2 == 1;
                            value ^ 1
                        }
                        (Metric::None, 1) => value + 2,
                        _ => value,
                    }
                })
                .collect();
            let table = &tables[factor.kind];
            product = multiply(&product, &table.values[table.index(&components)]);
        }
        add_scaled(&mut sum, &product, negative);
        // Count through all values, and stop after the last one.
        let mut pair = 0;
        while pair < summed.len() {
            summed[pair] += 1;
            if summed[pair] < dimensions(metrics[pair]).1 {
                break;
            }
            summed[pair] = 0;
            pair += 1;
        }
        if pair == summed.len() {
            return sum;
        }
    }
}

fn sweep(seed: u64, cases: usize, limits: &Limits) {
    let mut random = Random(seed);
    let mut nonzero = [0; 2];
    let mut zero = 0;
    for _ in 0..cases {
        let (declarations, monomial) = problem(&mut random, limits);
        let tables: Vec<_> = declarations
            .kinds
            .iter()
            .map(|kind| Table::random(&mut random, &declarations, kind))
            .collect();
        let names: Vec<_> = declarations
            .names
            .iter()
            .map(|name| random.below(dimensions(declarations.types[name.index_type]).0))
            .collect();
        let space = Space::new(declarations.clone()).unwrap();
        let result = space.canonicalise(&monomial, 1_000_000).unwrap();
        let value = evaluate(&declarations, &tables, &names, &monomial);
        let context = format!("{declarations:?}\n{monomial:?}");
        if result.sign() == Sign::Zero {
            assert_eq!(value, [[0; FORMS]; 4], "{context}");
            zero += 1;
            continue;
        }
        let canonical = evaluate(&declarations, &tables, &names, result.monomial());
        let mut signed = [[0; FORMS]; 4];
        add_scaled(&mut signed, &canonical, result.sign() == Sign::Negative);
        assert_eq!(value, signed, "{context}");
        nonzero[usize::from(value != [[0; FORMS]; 4])] += 1;
    }
    // In a low dimension some nonzero monomials vanish as well.
    assert!(
        zero > cases / 20 && nonzero[1] > cases / 4,
        "{zero} {nonzero:?}"
    );
}

#[test]
fn values_of_small_products() {
    sweep(
        0x7e_0201,
        400,
        &Limits {
            types: 3,
            kinds: 3,
            factors: 4,
            rank: 2,
            width: 8,
        },
    );
}

#[test]
fn values_with_larger_ranks() {
    sweep(
        0x7e_0202,
        200,
        &Limits {
            types: 2,
            kinds: 2,
            factors: 3,
            rank: 4,
            width: 8,
        },
    );
}
