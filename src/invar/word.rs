//! Least words under the slot symmetries of curvature factors.
//!
//! Read the slots from left to right and call each contracted pair by the
//! position of its first end among all first ends. The resulting word is the
//! usual notation with names `a, b, c, ...` in the order of appearance.
//! Its slot group is the product of the eight signed symmetries of each
//! Riemann tensor, exchanges of factors with equally many derivatives, and
//! all permutations of an antisymmetric tensor. Derivatives do not commute.
//!
//! The part of a word on the first factors depends on the contractions among
//! those factors only. It follows that a least word extends least prefixes.
//! Both the search for one word and the enumeration of all words use this.

use super::case::{Case, MAX_FACTORS, MAX_SLOTS};

/// Marks a slot without a mate among the factors under consideration.
pub(super) const OPEN: u8 = u8::MAX;
/// Mark the slots of two sets that a dimension identity antisymmetrises.
pub(super) const MARKS: [u8; 2] = [u8::MAX - 1, u8::MAX - 2];
/// The letters of the two sets in a word. They follow all names, of which
/// there are at most 14 next to four marked slots.
pub(super) const LETTERS: [u8; 2] = [14, 15];
const NONE: u8 = u8::MAX;

/// Slot pullbacks of the Riemann tensor with their signs.
pub(super) const RIEMANN: [([u8; 4], bool); 8] = [
    ([0, 1, 2, 3], false),
    ([1, 0, 2, 3], true),
    ([0, 1, 3, 2], true),
    ([1, 0, 3, 2], false),
    ([2, 3, 0, 1], false),
    ([3, 2, 0, 1], true),
    ([2, 3, 1, 0], true),
    ([3, 2, 1, 0], false),
];

/// All pullbacks of a totally antisymmetric tensor with their signs.
const ALTERNATING: [([u8; 4], bool); 24] = alternating();

const fn alternating() -> [([u8; 4], bool); 24] {
    let mut out = [([0; 4], false); 24];
    let mut count = 0;
    let mut code = 0;
    while code < 256 {
        let p = [
            (code >> 6) as u8,
            ((code >> 4) & 3) as u8,
            ((code >> 2) & 3) as u8,
            (code & 3) as u8,
        ];
        let mut seen = 0;
        let mut inversions = 0;
        let mut i = 0;
        while i < 4 {
            seen |= 1 << p[i];
            let mut j = 0;
            while j < i {
                if p[j] > p[i] {
                    inversions += 1;
                }
                j += 1;
            }
            i += 1;
        }
        if seen == 15 {
            out[count] = (p, inversions % 2 == 1);
            count += 1;
        }
        code += 1;
    }
    out
}

/// First slot and derivative order of each factor of a case.
#[derive(Clone, Debug)]
pub(super) struct Layout {
    pub(super) orders: [u8; MAX_FACTORS],
    pub(super) starts: [u8; MAX_FACTORS + 1],
    pub(super) degree: usize,
    pub(super) dual: bool,
}

impl Layout {
    pub(super) fn new(case: &Case) -> Self {
        let mut orders = [0; MAX_FACTORS];
        let mut starts = [0; MAX_FACTORS + 1];
        for (i, &k) in case.orders().iter().enumerate() {
            orders[i] = k;
            starts[i + 1] = starts[i] + 4 + k;
        }
        Self {
            orders,
            starts,
            degree: case.degree(),
            dual: case.is_dual(),
        }
    }

    /// The first slot of the antisymmetric tensor, or the number of slots.
    pub(super) fn curvature_slots(&self) -> usize {
        usize::from(self.starts[self.degree])
    }

    /// Number of tensors, including the antisymmetric one.
    pub(super) fn factors(&self) -> usize {
        self.degree + usize::from(self.dual)
    }

    pub(super) fn slots(&self) -> usize {
        self.curvature_slots() + 4 * usize::from(self.dual)
    }

    /// The factor containing each slot. The antisymmetric tensor is last.
    pub(super) fn factor_of(&self) -> [u8; MAX_SLOTS] {
        let mut owner = [self.degree as u8; MAX_SLOTS];
        for i in 0..self.degree {
            let range = usize::from(self.starts[i])..usize::from(self.starts[i + 1]);
            owner[range].fill(i as u8);
        }
        owner
    }

    /// Order of the slot group.
    pub(super) fn group_order(&self) -> u64 {
        let mut order = if self.dual { 24 } else { 1 };
        let mut run = 0;
        for i in 0..self.degree {
            run = if i > 0 && self.orders[i] == self.orders[i - 1] {
                run + 1
            } else {
                1
            };
            order *= 8 * run;
        }
        order
    }
}

/// A partial placement. Every state in one generation has the same word.
#[derive(Clone, Copy)]
struct State {
    names: [u8; MAX_SLOTS],
    route: [u8; MAX_FACTORS + 1],
    used: u16,
    next: u8,
    negative: bool,
    // Whether the two marked sets have exchanged their letters.
    exchanged: bool,
}

/// The least word, together with every placement that attains it.
#[derive(Clone, Debug)]
pub(super) struct Least {
    pub(super) word: [u8; MAX_SLOTS],
    /// Number of placements. This is the order of the stabiliser.
    pub(super) stabiliser: u64,
    /// The sign of the first placement.
    pub(super) negative: bool,
    /// Whether placements of both signs exist.
    pub(super) vanishes: bool,
    route: [u8; MAX_FACTORS + 1],
    opposite: [u8; MAX_FACTORS + 1],
}

impl Least {
    /// The input slot read at each slot of the least word.
    pub(super) fn pullback(&self, layout: &Layout) -> Vec<usize> {
        pullback(&self.route, layout)
    }

    /// The same for a placement of the other sign, if there is one.
    pub(super) fn opposite(&self, layout: &Layout) -> Option<Vec<usize>> {
        self.vanishes.then(|| pullback(&self.opposite, layout))
    }
}

fn pullback(route: &[u8; MAX_FACTORS + 1], layout: &Layout) -> Vec<usize> {
    let mut map = Vec::with_capacity(layout.slots());
    for (position, &step) in route[..layout.degree].iter().enumerate() {
        let start = usize::from(layout.starts[usize::from(step >> 3)]);
        let turn = RIEMANN[usize::from(step & 7)].0;
        map.extend(turn.iter().map(|&i| start + usize::from(i)));
        map.extend((0..usize::from(layout.orders[position])).map(|i| start + 4 + i));
    }
    if layout.dual {
        let start = layout.curvature_slots();
        let turn = ALTERNATING[usize::from(route[layout.degree])].0;
        map.extend(turn.iter().map(|&i| start + usize::from(i)));
    }
    map
}

/// Reusable memory for [`Search::least`].
#[derive(Default)]
pub(super) struct Search {
    states: Vec<State>,
    extended: Vec<State>,
}

impl Search {
    /// Finds the least word on the first `factors` tensors.
    ///
    /// The antisymmetric tensor of a dual case counts as the last one. Slots
    /// marked [`OPEN`] get a new name each. The two sets of [`MARKS`] can be
    /// exchanged, and each is antisymmetric in its slots. With a `target`, returns `None` as
    /// soon as some word is smaller. The target has to be the word of `mates`
    /// itself.
    pub(super) fn least(
        &mut self,
        layout: &Layout,
        mates: &[u8; MAX_SLOTS],
        factors: usize,
        target: Option<&[u8; MAX_SLOTS]>,
    ) -> Option<Least> {
        let mut word = target.copied().unwrap_or([NONE; MAX_SLOTS]);
        self.states.clear();
        let marked = mates.iter().any(|mate| MARKS.contains(mate));
        for exchanged in [false, true] {
            if exchanged && !marked {
                break;
            }
            self.states.push(State {
                names: [NONE; MAX_SLOTS],
                route: [0; MAX_FACTORS + 1],
                used: 0,
                next: 0,
                negative: false,
                exchanged,
            });
        }
        for position in 0..factors.min(layout.degree) {
            let order = layout.orders[position];
            let start = usize::from(layout.starts[position]);
            let best = &mut word[start..start + 4 + usize::from(order)];
            self.extended.clear();
            for state in &mut self.states {
                for factor in 0..factors.min(layout.degree) {
                    if layout.orders[factor] != order || state.used & (1 << factor) != 0 {
                        continue;
                    }
                    let first = layout.starts[factor];
                    for (turn, (slots, negative)) in RIEMANN.iter().enumerate() {
                        let Some((smaller, next)) = place(state, mates, first, slots, best) else {
                            continue;
                        };
                        if smaller {
                            if target.is_some() {
                                return None;
                            }
                            self.extended.clear();
                        }
                        let mut accepted = *state;
                        accepted.next = next;
                        accepted.used |= 1 << factor;
                        accepted.negative ^= negative;
                        accepted.route[position] = (factor as u8) << 3 | turn as u8;
                        self.extended.push(accepted);
                    }
                    clear(state, first, best.len());
                }
            }
            std::mem::swap(&mut self.states, &mut self.extended);
        }
        if factors > layout.degree {
            let first = layout.starts[layout.degree];
            let start = usize::from(first);
            let best = &mut word[start..start + 4];
            self.extended.clear();
            for state in &mut self.states {
                for (turn, (slots, negative)) in ALTERNATING.iter().enumerate() {
                    let Some((smaller, next)) = place(state, mates, first, slots, best) else {
                        continue;
                    };
                    if smaller {
                        if target.is_some() {
                            return None;
                        }
                        self.extended.clear();
                    }
                    let mut accepted = *state;
                    accepted.next = next;
                    accepted.negative ^= negative;
                    accepted.route[layout.degree] = turn as u8;
                    self.extended.push(accepted);
                }
            }
            std::mem::swap(&mut self.states, &mut self.extended);
        }
        if marked && factors == layout.factors() {
            for state in &mut self.states {
                let order = pullback(&state.route, layout);
                for mark in MARKS {
                    let slots = order.iter().filter(|&&s| mates[s] == mark);
                    let inversions: usize = (slots.clone().enumerate())
                        .map(|(i, s)| slots.clone().take(i).filter(|t| *t > s).count())
                        .sum();
                    state.negative ^= inversions % 2 == 1;
                }
            }
        }
        let first = self.states[0];
        let other = self.states.iter().find(|s| s.negative != first.negative);
        Some(Least {
            word,
            stabiliser: self.states.len() as u64,
            negative: first.negative,
            vanishes: other.is_some(),
            route: first.route,
            opposite: other.unwrap_or(&first).route,
        })
    }
}

/// Names the slots of one factor in the given order of its first four slots.
///
/// Returns whether these names precede `best`, which they then replace, and
/// the next free name. Returns `None` if they follow it. Names of this
/// factor from an earlier attempt are overwritten.
#[inline]
fn place(
    state: &mut State,
    mates: &[u8; MAX_SLOTS],
    first: u8,
    slots: &[u8; 4],
    best: &mut [u8],
) -> Option<(bool, u8)> {
    let mut smaller = false;
    let mut next = state.next;
    let range = first..first + best.len() as u8;
    // Slots of this factor that have a name in this attempt.
    let mut named = 0_u32;
    for i in 0..best.len() {
        let offset = if i < 4 { slots[i] } else { i as u8 };
        let slot = usize::from(first + offset);
        let mate = mates[slot];
        let known = if mate == OPEN {
            NONE
        } else if mate == MARKS[0] {
            LETTERS[usize::from(state.exchanged)]
        } else if mate == MARKS[1] {
            LETTERS[usize::from(!state.exchanged)]
        } else if range.contains(&mate) && named >> (mate - first) & 1 == 0 {
            NONE
        } else {
            state.names[usize::from(mate)]
        };
        let name = if known == NONE {
            next += 1;
            next - 1
        } else {
            known
        };
        state.names[slot] = name;
        named |= 1 << offset;
        if smaller {
            best[i] = name;
        } else if name > best[i] {
            return None;
        } else if name < best[i] {
            smaller = true;
            best[i] = name;
        }
    }
    Some((smaller, next))
}

/// Removes the names that attempts with one factor have left behind.
fn clear(state: &mut State, first: u8, slots: usize) {
    let first = usize::from(first);
    state.names[first..first + slots].fill(NONE);
}

/// Packs a word of a case into an integer with the same order.
pub(super) fn pack(word: &[u8]) -> u128 {
    word.iter()
        .fold(0, |code, &name| code << 4 | u128::from(name))
}

/// Inverse of [`pack`] for a known length.
pub(super) fn unpack(code: u128, slots: usize) -> [u8; MAX_SLOTS] {
    let mut word = [NONE; MAX_SLOTS];
    for (i, name) in word[..slots].iter_mut().enumerate() {
        *name = (code >> (4 * (slots - 1 - i)) & 15) as u8;
    }
    word
}

/// The mate of each slot of a complete word.
pub(super) fn mates(word: &[u8]) -> [u8; MAX_SLOTS] {
    let mut first = [NONE; 16];
    let mut mates = [OPEN; MAX_SLOTS];
    for (slot, &name) in word.iter().enumerate() {
        let other = &mut first[usize::from(name)];
        if *other == NONE {
            *other = slot as u8;
        } else {
            mates[slot] = *other;
            mates[usize::from(*other)] = slot as u8;
        }
    }
    mates
}
