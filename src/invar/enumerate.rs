//! All least words of a case, without forming all contractions.

use std::ops::ControlFlow;

use super::case::{Case, MAX_SLOTS};
use super::modular::Residues;
use super::word::{LETTERS, Layout, MARKS, OPEN, Search, pack};
use crate::order::Order;

/// One orbit of contractions under the slot symmetries.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Orbit {
    pub(super) word: u128,
    pub(super) stabiliser: u64,
    /// Whether a symmetry of the contraction changes its sign.
    pub(super) vanishes: bool,
}

/// The orbits of a case with evidence that none is missing.
///
/// ```
/// use canonicalisation::invar::Census;
///
/// let census = Census::new(&"0,1,3".parse()?, false);
/// assert_eq!((census.surviving, census.vanishing), (3237, 4902));
/// assert_eq!(census.covered.to_string(), "2027025"); // 15 * 13 * 11 * ... * 1
/// assert!(census.is_complete());
/// # Ok::<(), canonicalisation::invar::Error>(())
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Census {
    /// Orbits with a definite sign.
    pub surviving: usize,
    /// Orbits that contain a contraction and its negative.
    pub vanishing: usize,
    /// The sum of the sizes of all orbits. Each is the order of the slot group
    /// divided by the number of placements that attain the least word.
    pub covered: Order,
    /// The number of all contractions, without reference to orbits.
    pub contractions: Order,
}

impl Census {
    /// Enumerates the least words of a case.
    ///
    /// With `connected`, only contractions that are not products count.
    pub fn new(case: &Case, connected: bool) -> Self {
        let order = Layout::new(case).group_order();
        let mut census = Self {
            surviving: 0,
            vanishing: 0,
            covered: Order::zero(),
            contractions: if connected {
                connected_matchings(case)
            } else {
                matchings(case.slots())
            },
        };
        let _ = orbits(case, connected, 0, &mut |orbit| {
            debug_assert_eq!(order % orbit.stabiliser, 0);
            census.covered += &Order::from(order / orbit.stabiliser);
            if orbit.vanishes {
                census.vanishing += 1;
            } else {
                census.surviving += 1;
            }
            ControlFlow::Continue(())
        });
        census
    }

    /// Whether the orbits contain every contraction.
    ///
    /// Distinct least words belong to disjoint orbits. Hence equal numbers
    /// show that the orbits found are all orbits.
    pub fn is_complete(&self) -> bool {
        self.covered == self.contractions
    }
}

struct Generator<'a> {
    layout: Layout,
    owner: [u8; MAX_SLOTS],
    slots: usize,
    connected: bool,
    // Slots still to be marked in each of the two sets.
    marks: [usize; 2],
    search: Search,
    word: [u8; MAX_SLOTS],
    mates: [u8; MAX_SLOTS],
    // First end of each pair in the order of names.
    opened: Vec<u8>,
    visit: &'a mut dyn FnMut(Orbit) -> ControlFlow<()>,
}

/// Calls `visit` once per orbit, in increasing order of words.
///
/// With `connected`, contractions that split into two products are left out.
/// For a positive number of `marks`, two exchangeable antisymmetric sets of so
/// many slots stay uncontracted. They carry [`LETTERS`] in the word. The
/// visitor can end the enumeration early.
pub(super) fn orbits(
    case: &Case,
    connected: bool,
    marks: usize,
    visit: &mut dyn FnMut(Orbit) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let layout = Layout::new(case);
    let mut generator = Generator {
        owner: layout.factor_of(),
        slots: layout.slots(),
        layout,
        connected,
        marks: [marks; 2],
        search: Search::default(),
        word: [0; MAX_SLOTS],
        mates: [OPEN; MAX_SLOTS],
        opened: Vec::with_capacity(MAX_SLOTS / 2),
        visit,
    };
    if 2 * marks > generator.slots {
        return ControlFlow::Continue(());
    }
    generator.fill(0, 0)
}

impl Generator<'_> {
    fn fill(&mut self, slot: usize, open: usize) -> ControlFlow<()> {
        if slot > 0 && (slot == self.slots || self.owner[slot] != self.owner[slot - 1]) {
            let done = usize::from(self.owner[slot - 1]) + 1;
            if self.connected && !self.can_connect(slot) {
                return ControlFlow::Continue(());
            }
            let Some(least) = self
                .search
                .least(&self.layout, &self.mates, done, Some(&self.word))
            else {
                return ControlFlow::Continue(());
            };
            if slot == self.slots {
                return (self.visit)(Orbit {
                    word: pack(&self.word[..slot]),
                    stabiliser: least.stabiliser,
                    vanishes: least.vanishes,
                });
            }
        }
        if open > 0 {
            for name in 0..self.opened.len() {
                let first = usize::from(self.opened[name]);
                if self.mates[first] != OPEN {
                    continue;
                }
                self.mates[first] = slot as u8;
                self.mates[slot] = first as u8;
                self.word[slot] = name as u8;
                let flow = self.fill(slot + 1, open - 1);
                self.mates[first] = OPEN;
                self.mates[slot] = OPEN;
                flow?;
            }
        }
        // The remaining slots have to close all pairs and take all marks.
        let needed = open + self.marks[0] + self.marks[1];
        let left = self.slots - slot;
        if needed + 1 < left {
            self.word[slot] = self.opened.len() as u8;
            self.opened.push(slot as u8);
            let flow = self.fill(slot + 1, open + 1);
            self.opened.pop();
            flow?;
        }
        for set in 0..2 {
            if self.marks[set] > 0 {
                self.marks[set] -= 1;
                self.mates[slot] = MARKS[set];
                self.word[slot] = LETTERS[set];
                let flow = self.fill(slot + 1, open);
                self.mates[slot] = OPEN;
                self.marks[set] += 1;
                flow?;
            }
        }
        ControlFlow::Continue(())
    }

    /// Whether later factors can still join all components so far.
    fn can_connect(&self, slots: usize) -> bool {
        let mut component = [0_u8; MAX_SLOTS / 4 + 2];
        for (i, c) in component.iter_mut().enumerate() {
            *c = i as u8;
        }
        let mut open = 0_u16;
        for slot in 0..slots {
            let mate = self.mates[slot];
            if mate == OPEN || MARKS.contains(&mate) {
                continue;
            }
            let a = component[usize::from(self.owner[slot])];
            let b = component[usize::from(self.owner[usize::from(mate)])];
            if a != b {
                for c in &mut component {
                    if *c == b {
                        *c = a;
                    }
                }
            }
        }
        for slot in 0..slots {
            if self.mates[slot] == OPEN {
                open |= 1 << component[usize::from(self.owner[slot])];
            }
        }
        let factors = usize::from(self.owner[slots - 1]) + 1;
        if slots == self.slots {
            component[..factors].iter().all(|&c| c == component[0])
        } else {
            component[..factors].iter().all(|&c| open & (1 << c) != 0)
        }
    }
}

/// Draws words with marked slots at random, in a reproducible order.
///
/// Every contraction is equally likely, so large orbits come up more often.
/// Vanishing words are left out.
pub(super) fn sample(
    case: &Case,
    marks: usize,
    draws: usize,
    visit: &mut dyn FnMut(u128) -> ControlFlow<()>,
) -> ControlFlow<()> {
    let layout = Layout::new(case);
    let slots = layout.slots();
    if 2 * marks > slots {
        return ControlFlow::Continue(());
    }
    let mut random = Residues::new(slots as u64);
    let mut search = Search::default();
    let mut order: Vec<usize> = (0..slots).collect();
    for _ in 0..draws {
        for i in (1..slots).rev() {
            order.swap(i, (random.next() % (i as u64 + 1)) as usize);
        }
        let mut mates = [OPEN; MAX_SLOTS];
        for (i, &slot) in order[..2 * marks].iter().enumerate() {
            mates[slot] = MARKS[i % 2];
        }
        for pair in order[2 * marks..].chunks_exact(2) {
            mates[pair[0]] = pair[1] as u8;
            mates[pair[1]] = pair[0] as u8;
        }
        let least = (search.least(&layout, &mates, layout.factors(), None))
            .expect("a search without target finds a word");
        if !least.vanishes {
            visit(pack(&least.word[..slots]))?;
        }
    }
    ControlFlow::Continue(())
}

/// The product of the odd numbers below `slots`. This counts all contractions.
fn matchings(slots: usize) -> Order {
    (1..slots).step_by(2).product()
}

/// Counts contractions of labelled factors that do not split.
///
/// Remove the component containing the first factor from the count of all
/// contractions, for each possible set of factors in that component.
fn connected_matchings(case: &Case) -> Order {
    let mut sizes: Vec<usize> = case.orders().iter().map(|&k| 4 + usize::from(k)).collect();
    if case.is_dual() {
        sizes.push(4);
    }
    let total = |set: usize| -> usize {
        (0..sizes.len())
            .filter(|i| set >> i & 1 == 1)
            .map(|i| sizes[i])
            .sum()
    };
    let mut connected = vec![Order::zero(); 1 << sizes.len()];
    for set in 1..1_usize << sizes.len() {
        if total(set) % 2 == 1 {
            continue;
        }
        let mut count = matchings(total(set));
        let first = set & set.wrapping_neg();
        let others = set ^ first;
        // Proper subsets that contain the first factor.
        let mut rest = others;
        while rest != 0 {
            if total(rest) % 2 == 0 {
                let product = &connected[set ^ rest] * &matchings(total(rest));
                count = count.checked_sub(&product).expect("a part of the count");
            }
            rest = (rest - 1) & others;
        }
        connected[set] = count;
    }
    connected.pop().expect("nonempty")
}
