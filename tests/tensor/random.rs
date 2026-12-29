//! Seeded declarations, monomials and rewritings of a monomial.

use canonicalisation::blocks::SlotMove;
use canonicalisation::tensor::{
    Declarations, Factor, Grade, Metric, Monomial, Name, TensorKind, symmetry,
};

pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % bound
    }

    pub fn flip(&mut self) -> bool {
        self.below(2) == 1
    }

    pub fn pick<T: Clone>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())].clone()
    }

    pub fn shuffle<T>(&mut self, items: &mut [T]) {
        for last in (1..items.len()).rev() {
            items.swap(last, self.below(last + 1));
        }
    }
}

fn slot_move(negative: bool, positions: &[usize]) -> SlotMove {
    SlotMove {
        negative,
        positions: positions.to_vec(),
    }
}

/// A random slot group, usually one that occurs in practice.
fn slot_moves(random: &mut Random, rank: usize) -> Vec<SlotMove> {
    // A lone sign makes the tensor zero. It should occur, but not often.
    if random.below(25) == 0 {
        let identity: Vec<_> = (0..rank).collect();
        return vec![slot_move(true, &identity)];
    }
    let mut menu = vec![
        Vec::new(),
        symmetry::symmetric(rank),
        symmetry::antisymmetric(rank),
    ];
    if rank >= 2 {
        let shift: Vec<_> = (1..=rank).map(|slot| slot % rank).collect();
        menu.push(vec![slot_move(random.flip(), &shift)]);
        let mut any: Vec<_> = (0..rank).collect();
        random.shuffle(&mut any);
        menu.push(vec![slot_move(random.flip(), &any)]);
        // These two generate all permutations. The signs may contradict each
        // other, and then a product of moves changes just the sign.
        let mut exchange: Vec<_> = (0..rank).collect();
        exchange.swap(0, 1);
        menu.push(vec![
            slot_move(random.flip(), &exchange),
            slot_move(random.flip(), &shift),
        ]);
    }
    if rank == 4 {
        menu.push(symmetry::riemann());
        menu.push(vec![
            slot_move(random.flip(), &[1, 0, 2, 3]),
            slot_move(random.flip(), &[2, 3, 0, 1]),
        ]);
    }
    random.pick(&menu)
}

pub struct Limits {
    pub types: usize,
    pub kinds: usize,
    pub factors: usize,
    pub rank: usize,
    pub width: usize,
}

/// A random problem. All features of the declarations occur.
pub fn problem(random: &mut Random, limits: &Limits) -> (Declarations, Monomial) {
    let types: Vec<_> = (0..1 + random.below(limits.types))
        .map(|_| random.pick(&[Metric::Symmetric, Metric::Antisymmetric, Metric::None]))
        .collect();
    let kinds: Vec<_> = (0..1 + random.below(limits.kinds))
        .map(|_| {
            let rank = random.below(limits.rank + 1);
            // Mostly one type, so that slot moves stay possible.
            let slots = if random.below(3) == 0 {
                (0..rank).map(|_| random.below(types.len())).collect()
            } else {
                vec![random.below(types.len()); rank]
            };
            let mut moves = slot_moves(random, rank);
            moves.retain(|slot_move| {
                let mixes = |(slot, &source): (usize, &usize)| slots[slot] != slots[source];
                !slot_move.positions.iter().enumerate().any(mixes)
            });
            let grade = random.pick(&[Grade::Even, Grade::Odd]);
            let kind = TensorKind::new(slots, moves, grade);
            if random.below(4) == 0 {
                kind.ordered()
            } else {
                kind
            }
        })
        .collect();

    let mut factors: Vec<usize> = Vec::new();
    let mut width = 0;
    for _ in 0..random.below(limits.factors + 1) {
        let kind = random.below(kinds.len());
        if width + kinds[kind].slots.len() <= limits.width {
            width += kinds[kind].slots.len();
            factors.push(kind);
        }
    }

    // Join slots of one type in pairs. The rest get names.
    let mut names: Vec<Name> = Vec::new();
    let mut pairs = vec![0; types.len()];
    let slots: Vec<(usize, usize)> = factors
        .iter()
        .flat_map(|&kind| kinds[kind].slots.iter().copied())
        .enumerate()
        .map(|(slot, index_type)| (index_type, slot))
        .collect();
    let dense = random.below(4);
    enum Use {
        Name(usize),
        End(usize, usize, usize),
    }
    let mut uses: Vec<Option<Use>> = (0..slots.len()).map(|_| None).collect();
    for (index_type, pair_count) in pairs.iter_mut().enumerate() {
        let mut open: Vec<_> = slots
            .iter()
            .filter(|&&(slot_type, _)| slot_type == index_type)
            .map(|&(_, slot)| slot)
            .collect();
        random.shuffle(&mut open);
        while let Some(slot) = open.pop() {
            if !open.is_empty() && random.below(4) < dense.max(1) {
                let other = open.pop().unwrap();
                uses[slot] = Some(Use::End(index_type, *pair_count, 0));
                uses[other] = Some(Use::End(index_type, *pair_count, 1));
                *pair_count += 1;
                continue;
            }
            let component = (0..names.len())
                .find(|&name| names[name].component && names[name].index_type == index_type);
            uses[slot] = Some(Use::Name(match component {
                Some(name) if random.flip() => name,
                _ => {
                    names.push(Name {
                        index_type,
                        component: random.below(3) == 0,
                    });
                    names.len() - 1
                }
            }));
        }
    }
    let mut labels = uses.into_iter().map(|usage| match usage.unwrap() {
        Use::Name(name) => name,
        Use::End(index_type, pair, end) => {
            names.len() + 2 * (pairs[..index_type].iter().sum::<usize>() + pair) + end
        }
    });
    let factors = factors
        .into_iter()
        .map(|kind| Factor {
            kind,
            labels: labels.by_ref().take(kinds[kind].slots.len()).collect(),
        })
        .collect();
    drop(labels);
    (
        Declarations {
            types,
            kinds,
            names,
        },
        Monomial { pairs, factors },
    )
}

/// All monomials that one rule makes of a written product, with signs.
pub fn rewritings(declarations: &Declarations, monomial: &Monomial) -> Vec<(Monomial, bool)> {
    let mut result = Vec::new();
    let mut push = |negative, change: &dyn Fn(&mut Monomial)| {
        let mut copy = monomial.clone();
        change(&mut copy);
        result.push((copy, negative));
    };
    let kind = |factor: &Factor| &declarations.kinds[factor.kind];
    for (index, factor) in monomial.factors.iter().enumerate() {
        for slot_move in &kind(factor).moves {
            push(slot_move.negative, &|copy| {
                let labels = slot_move.positions.iter().map(|&slot| factor.labels[slot]);
                copy.factors[index].labels = labels.collect();
            });
        }
    }
    for index in 1..monomial.factors.len() {
        let [a, b] = [&monomial.factors[index - 1], &monomial.factors[index]].map(kind);
        if !(a.ordered && b.ordered) {
            let negative = a.grade == Grade::Odd && b.grade == Grade::Odd;
            push(negative, &|copy| copy.factors.swap(index - 1, index));
        }
    }
    let rename = |copy: &mut Monomial, from: usize, to: usize| {
        for label in copy
            .factors
            .iter_mut()
            .flat_map(|factor| &mut factor.labels)
        {
            if *label == from {
                *label = to;
            } else if *label == to {
                *label = from;
            }
        }
    };
    let mut first = declarations.names.len();
    for (metric, &pairs) in declarations.types.iter().zip(&monomial.pairs) {
        for pair in 0..pairs {
            let end = first + 2 * pair;
            if *metric != Metric::None {
                push(*metric == Metric::Antisymmetric, &|copy| {
                    rename(copy, end, end + 1);
                });
            }
            if pair > 0 {
                push(false, &|copy| {
                    rename(copy, end - 2, end);
                    rename(copy, end - 1, end + 1);
                });
            }
        }
        first += 2 * pairs;
    }
    result
}

/// Applies random rules and returns the sign they give.
pub fn scramble(
    random: &mut Random,
    declarations: &Declarations,
    monomial: &Monomial,
    steps: usize,
) -> (Monomial, bool) {
    let mut current = monomial.clone();
    let mut negative = false;
    for _ in 0..steps {
        let mut next = rewritings(declarations, &current);
        if next.is_empty() {
            break;
        }
        let (chosen, odd) = next.swap_remove(random.below(next.len()));
        current = chosen;
        negative ^= odd;
    }
    (current, negative)
}
