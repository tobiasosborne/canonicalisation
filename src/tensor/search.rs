//! A search over the arrangements of slots, with dummy names given greedily.
//!
//! The least word can be read from left to right. A name has its own label.
//! The first end of a pair gets the next free label of its type, since that
//! is the least one it can have, and this decides the label of its other end.
//! So only the arrangement of the factors and of their slots is searched.
//!
//! A state describes all arrangements that give the same word so far and
//! agree in some decisions. It leaves open which of several factors with the
//! same pattern stands at which place, and which of several slot moves was
//! used, until a later label depends on it. Every decision has the form "this
//! input slot is at this position". Two states with the same word and the same
//! decisions are equal, which is why the symmetries form a chain.
//!
//! If all slots of a tensor can be exchanged, its permutations are not listed.
//! Its names, its contractions with itself and parallel lines between two such
//! tensors keep a fixed order. Their exchanges are known symmetries.
//!
//! [Proof](../../../docs/proofs/tensor-model.md)

use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;

use super::compile::{Arranged, sorts_oddly};
use super::group::{Elements, Listed, SlotGroup, members};
use super::{Declarations, Grade, Metric, Space, Symmetry};
use crate::coset::CosetError;

const NONE: usize = usize::MAX;

/// The largest number of choices for one tensor whose slots are not listed.
const MAX_CHOICES: usize = 1 << 10;

/// The image of a position under a symmetry.
fn image(fixer: &Symmetry, slot: usize) -> usize {
    fixer
        .slots
        .binary_search_by_key(&slot, |&(from, _)| from)
        .map_or(slot, |index| fixer.slots[index].1)
}

/// Where each factor of the input goes, and by which slot permutation.
#[derive(Clone, Debug, Default)]
struct Arrangement {
    places: Vec<usize>,
    /// The new slot of each input slot, counted within its factor.
    slots: Vec<usize>,
    /// The sign of each slot permutation.
    negative: Vec<bool>,
}

/// The slots of a factor that can all be exchanged.
struct Full {
    /// Whether an exchange changes the sign.
    negative: bool,
    /// The slots with names, sorted by name and then by slot.
    names: Vec<usize>,
    /// The two ends of each contraction within the factor.
    loops: Vec<[usize; 2]>,
    /// The slots contracted with other factors.
    lines: Vec<usize>,
}

/// What is left open about the slots of a factor.
#[derive(Clone, Copy, Debug)]
enum Slots {
    /// One of these permutations applies.
    Listed(Elements),
    /// The slots of a [`Full`] factor in the order names, decided second ends,
    /// loops from the first position on, and first ends. `next` has the first
    /// undecided position among the first ends. Without a metric the upper
    /// ends come before the lower ones.
    Full { loops: usize, next: [usize; 2] },
}

/// The least word with an arrangement that attains it and all symmetries.
pub(super) struct Outcome {
    pub(super) word: Vec<usize>,
    /// The position of each input slot in the least word.
    pub(super) targets: Vec<usize>,
    pub(super) places: Vec<usize>,
    pub(super) negative: bool,
    pub(super) fixers: Vec<Symmetry>,
    /// Factors of the number of unsigned symmetries.
    pub(super) stabiliser_factors: Vec<usize>,
    pub(super) visited: usize,
}

/// The unchanging data of one input.
struct Input<'a> {
    space: &'a Space,
    arranged: &'a Arranged,
    groups: Vec<&'a SlotGroup>,
    /// The slots of each factor whose permutations are not listed.
    full: Vec<Option<Full>>,
    /// The line before each line in a bundle of parallel lines between two
    /// such factors. A line stands for its slot in either factor.
    previous: Vec<usize>,
    /// The factor at each position.
    owner: Vec<usize>,
    /// The position with the other end of the same pair.
    partner: Vec<usize>,
    /// The index type at each position.
    types: Vec<usize>,
    /// The first label of the first pair of each type.
    bases: Vec<usize>,
    /// The rank of each factor's least pattern among those of its kind.
    patterns: Vec<usize>,
    /// The slot permutations that give this pattern.
    relaxed: Vec<Slots>,
    /// The index of the root cell that each place belongs to. Later cells are
    /// split off, so this one keeps the factors for the remaining places.
    root_cells: Vec<usize>,
}

/// Factors that are exchangeable as far as the word shows.
#[derive(Clone, Debug, Default)]
struct Cell {
    /// Finished places whose factor is not decided, in increasing order.
    places: Vec<usize>,
    /// Factors without a decided place, by pattern and then by index. Those
    /// with the first pattern can have the finished places.
    factors: Vec<usize>,
}

#[derive(Clone, Debug)]
struct State {
    word: Vec<usize>,
    /// The next label for a first end of each type.
    next: Vec<usize>,
    cells: Vec<Cell>,
    cell_of: Vec<usize>,
    places: Vec<usize>,
    /// What is left open for each factor with a decided place.
    slots: Vec<Slots>,
    /// The new slot of each decided line of a [`Full`] factor. This is empty if
    /// there is no such factor.
    lines: Vec<usize>,
}

/// One way to continue a state at its next place.
#[derive(Clone, Debug)]
struct Choice {
    factor: usize,
    slots: Slots,
    ends: Ends,
}

/// The second ends of a block whose partners are in other factors.
#[derive(Clone, Debug, Default)]
struct Ends {
    /// The input slots at these ends, which determines everything else.
    decisions: Vec<usize>,
    /// The new slot of the partner of each, counted within its factor.
    firsts: Vec<usize>,
    /// The factors of the partners, with their places and what is left open.
    decided: Vec<(usize, usize, Slots)>,
}

/// The place where a partner is put, and what that leaves open.
struct First {
    label: usize,
    factor: usize,
    place: usize,
    slot: usize,
    slots: Slots,
}

impl Ends {
    fn push(&mut self, slot: usize, first: &First) {
        self.decisions.push(slot);
        self.firsts.push(first.slot);
        let new = (first.factor, first.place, first.slots);
        match self.decided.iter_mut().find(|old| old.0 == first.factor) {
            Some(old) => *old = new,
            None => self.decided.push(new),
        }
    }
}

/// The least labels for the next place and all ways to attain them. There is
/// no choice if this decides nothing.
struct Step {
    block: Vec<usize>,
    choices: Vec<Choice>,
}

/// A place at which the path has several choices.
struct Level {
    place: usize,
    state: State,
    choices: Rc<[Choice]>,
    chosen: usize,
    /// Choices whose words are all greater than the least word.
    worse: Vec<bool>,
}

enum Probe {
    /// All words are greater than the least one.
    Worse,
    /// Another arrangement gives the least word.
    Equal(Arrangement),
    /// A smaller block follows these levels, at this state and place.
    Better(Vec<Level>, State, usize),
}

/// Scratch space for one factor and slot permutation.
#[derive(Default)]
struct Trial {
    block: Vec<usize>,
    next: Vec<usize>,
    ends: Ends,
}

/// The least block of a [`Full`] factor with all ways to get it.
struct FullBlock {
    block: Vec<usize>,
    slots: Slots,
    ends: Vec<Ends>,
}

/// A bound that a block is compared with while it is read.
struct Bound<'a> {
    labels: Option<&'a [usize]>,
    order: Ordering,
}

impl<'a> Bound<'a> {
    /// Without labels everything is less.
    fn new(labels: Option<&'a [usize]>) -> Self {
        let order = labels.map_or(Ordering::Less, |_| Ordering::Equal);
        Self { labels, order }
    }

    /// Adds a label to a block. Returns false if the block is now too large.
    #[inline]
    fn push(&mut self, block: &mut Vec<usize>, label: usize) -> bool {
        if let (Ordering::Equal, Some(labels)) = (self.order, self.labels) {
            self.order = label.cmp(&labels[block.len()]);
        }
        block.push(label);
        self.order != Ordering::Greater
    }
}

impl<'a> Input<'a> {
    fn new(space: &'a Space, arranged: &'a Arranged) -> Option<Self> {
        let Arranged {
            layout,
            frame,
            word,
            pairs,
            names,
        } = arranged;
        let groups: Vec<_> = frame
            .iter()
            .map(|&kind| space.groups[kind].as_ref())
            .collect::<Option<_>>()?;
        let mut owner = vec![0; word.len()];
        for factor in 0..frame.len() {
            owner[layout.slots(factor)].fill(factor);
        }
        let mut position = vec![NONE; arranged.visible()];
        for (slot, &label) in word.iter().enumerate() {
            position[label] = slot;
        }
        let partner = word
            .iter()
            .map(|&label| match label.checked_sub(*names) {
                Some(end) => position[names + (end ^ 1)],
                None => NONE,
            })
            .collect();
        let mut bases = vec![*names];
        for count in pairs {
            bases.push(bases[bases.len() - 1] + 2 * count);
        }
        let kinds = &space.declarations.kinds;
        let mut input = Self {
            space,
            arranged,
            groups,
            owner,
            partner,
            types: frame
                .iter()
                .flat_map(|&kind| kinds[kind].slots.iter().copied())
                .collect(),
            bases,
            patterns: vec![0; frame.len()],
            relaxed: vec![Slots::Listed(0); frame.len()],
            root_cells: Vec::with_capacity(frame.len()),
            full: Vec::with_capacity(frame.len()),
            previous: vec![NONE; word.len()],
        };
        let mut cell = 0;
        for place in 0..frame.len() {
            cell += usize::from(place > 0 && !arranged.exchangeable(space, place - 1));
            input.root_cells.push(cell);
        }
        for factor in 0..frame.len() {
            let full = match input.groups[factor] {
                SlotGroup::Listed(_) => None,
                SlotGroup::Full { negative, .. } => Some(input.sort_slots(factor, *negative)),
            };
            input.full.push(full);
        }
        input.bundle_lines();
        input.compare_patterns();
        Some(input)
    }

    fn sort_slots(&self, factor: usize, negative: bool) -> Full {
        let mut full = Full {
            negative,
            names: Vec::new(),
            loops: Vec::new(),
            lines: Vec::new(),
        };
        for slot in self.arranged.layout.slots(factor) {
            let partner = self.partner[slot];
            if partner == NONE {
                full.names.push(slot);
            } else if self.owner[partner] != factor {
                full.lines.push(slot);
            } else if slot < partner {
                let ends = [slot, partner];
                let upper = self.direction(slot);
                full.loops.push([ends[upper], ends[1 - upper]]);
            }
        }
        let word = &self.arranged.word;
        full.names.sort_by_key(|&slot| word[slot]);
        full
    }

    /// Orders parallel lines by their slots in the factor that comes first.
    fn bundle_lines(&mut self) {
        let mut last: HashMap<(usize, usize, usize), usize> = HashMap::new();
        for (factor, full) in self.full.iter().enumerate() {
            for &slot in full.iter().flat_map(|full| &full.lines) {
                let partner = self.partner[slot];
                let other = self.owner[partner];
                if factor < other && self.full[other].is_some() {
                    let bundle = (factor, other, self.direction(slot));
                    if let Some(before) = last.insert(bundle, slot) {
                        self.previous[slot] = before;
                        self.previous[partner] = self.partner[before];
                    }
                }
            }
        }
    }

    /// Without a metric this is 0 for an upper end and 1 for a lower one.
    fn direction(&self, slot: usize) -> usize {
        if self.space.declarations.types[self.types[slot]] == Metric::None {
            (self.arranged.word[slot] - self.arranged.names) % 2
        } else {
            0
        }
    }

    /// Finds the least block of each factor with all outside ends unmatched.
    fn compare_patterns(&mut self) {
        let empty = State {
            word: Vec::new(),
            next: self.bases.clone(),
            cells: vec![Cell::default()],
            cell_of: vec![0; self.groups.len()],
            places: vec![NONE; self.groups.len()],
            slots: Vec::new(),
            lines: Vec::new(),
        };
        let mut blocks: Vec<Vec<usize>> = Vec::with_capacity(self.groups.len());
        let mut trial = Trial::default();
        for factor in 0..self.groups.len() {
            let mut best: Option<Vec<usize>> = None;
            match self.groups[factor] {
                SlotGroup::Listed(group) => {
                    let mut elements: Elements = 0;
                    for element in 0..group.order {
                        let bound = Bound::new(best.as_deref());
                        let order =
                            self.try_place(&empty, factor, group, element, bound, &mut trial);
                        if order == Ordering::Less {
                            best = Some(trial.block.clone());
                            elements = 0;
                        }
                        if order != Ordering::Greater {
                            elements |= 1 << element;
                        }
                    }
                    self.relaxed[factor] = Slots::Listed(elements);
                }
                SlotGroup::Full { .. } => {
                    let full = self.full[factor].as_ref().expect("its slots are sorted");
                    if let Ok(Some((read, _))) = self.place_full(&empty, full, Bound::new(None)) {
                        best = Some(read.block);
                        self.relaxed[factor] = read.slots;
                    }
                }
            }
            blocks.push(best.expect("a group has an identity"));
        }
        let mut sorted: Vec<_> = blocks.iter().collect();
        sorted.sort_unstable();
        sorted.dedup();
        for (pattern, block) in self.patterns.iter_mut().zip(&blocks) {
            *pattern = sorted.binary_search(&block).expect("each block is listed");
        }
    }

    fn other_end(&self, label: usize, index_type: usize) -> usize {
        let base = self.bases[index_type];
        base + ((label - base) ^ 1)
    }

    /// Reads the labels that a factor gets at the next place, each as small as
    /// the state allows, and compares them with a bound. The trial is complete
    /// unless the result is `Greater`.
    fn try_place(
        &self,
        state: &State,
        factor: usize,
        group: &Listed,
        element: usize,
        mut bound: Bound,
        trial: &mut Trial,
    ) -> Ordering {
        let start = self.arranged.layout.starts[factor];
        trial.block.clear();
        trial.next.clone_from(&state.next);
        trial.ends.decisions.clear();
        trial.ends.firsts.clear();
        trial.ends.decided.clear();
        for slot in 0..group.rank() {
            let source = start + group.source(element, slot);
            let partner = self.partner[source];
            let index_type = self.types[source];
            let label = if partner == NONE {
                self.arranged.word[source]
            } else {
                let first = if self.owner[partner] == factor {
                    let place = group.target(element, partner - start);
                    (place < slot).then(|| trial.block[place])
                } else {
                    let first = self.find_first(state, partner, &trial.ends.decided);
                    first.map(|first| {
                        trial.ends.push(source, &first);
                        first.label
                    })
                };
                if let Some(first) = first {
                    self.other_end(first, index_type)
                } else {
                    trial.next[index_type] += 2;
                    trial.next[index_type] - 2 + self.direction(source)
                }
            };
            if !bound.push(&mut trial.block, label) {
                break;
            }
        }
        bound.order
    }

    /// Reads the least labels of a factor whose slots can all be exchanged.
    /// Returns nothing if they exceed the bound, and an error if there are too
    /// many ways to get them.
    fn place_full(
        &self,
        state: &State,
        full: &Full,
        mut bound: Bound,
    ) -> Result<Option<(FullBlock, Ordering)>, TooManyChoices> {
        let mut block = Vec::new();
        for &slot in &full.names {
            if !bound.push(&mut block, self.arranged.word[slot]) {
                return Ok(None);
            }
        }

        // All second ends come before new pairs. Keep every way to get the
        // least label, one slot after the other.
        let mut ways = vec![Ends::default()];
        loop {
            let mut least = NONE;
            let mut longer: Vec<Ends> = Vec::new();
            for ends in &ways {
                for &slot in &full.lines {
                    let previous = self.previous[slot];
                    if ends.decisions.contains(&slot)
                        || (previous != NONE && !ends.decisions.contains(&previous))
                    {
                        continue;
                    }
                    let Some(first) = self.find_first(state, self.partner[slot], &ends.decided)
                    else {
                        continue;
                    };
                    let label = self.other_end(first.label, self.types[slot]);
                    if label > least {
                        continue;
                    }
                    if label < least {
                        least = label;
                        longer.clear();
                    }
                    if longer.len() == MAX_CHOICES {
                        return Err(TooManyChoices);
                    }
                    let mut ends = ends.clone();
                    ends.push(slot, &first);
                    longer.push(ends);
                }
            }
            if longer.is_empty() {
                break;
            }
            if !bound.push(&mut block, least) {
                return Ok(None);
            }
            ways = longer;
        }

        // The directions of the decided ends agree since their labels do.
        let loops = block.len();
        let mut count = [0; 2];
        for &slot in &full.lines {
            if !ways[0].decisions.contains(&slot) {
                count[self.direction(slot)] += 1;
            }
        }
        if let Some(&slot) = full
            .lines
            .first()
            .or(full.loops.first().map(|ends| &ends[0]))
        {
            let mut next = state.next[self.types[slot]];
            let ends = std::iter::repeat_n([0, 1].as_slice(), full.loops.len())
                .chain(std::iter::repeat_n([0].as_slice(), count[0]))
                .chain(std::iter::repeat_n([1].as_slice(), count[1]));
            for pair in ends {
                for end in pair {
                    if !bound.push(&mut block, next + end) {
                        return Ok(None);
                    }
                }
                next += 2;
            }
        }
        let first = loops + 2 * full.loops.len();
        let read = FullBlock {
            block,
            slots: Slots::Full {
                loops,
                next: [first, first + count[0]],
            },
            ends: ways,
        };
        Ok(Some((read, bound.order)))
    }

    /// Puts an input slot as early as possible among the finished places, if
    /// some other factors are decided already. Returns nothing if its factor
    /// has to come later.
    fn find_first(
        &self,
        state: &State,
        slot: usize,
        decided: &[(usize, usize, Slots)],
    ) -> Option<First> {
        let factor = self.owner[slot];
        let starts = &self.arranged.layout.starts;
        let known = decided.iter().find(|decided| decided.0 == factor);
        let (place, mut slots) = if let Some(&(_, place, slots)) = known {
            (place, slots)
        } else if state.places[factor] != NONE {
            (state.places[factor], state.slots[factor])
        } else {
            let cell = &state.cells[state.cell_of[factor]];
            // Factors decided for this block have taken the first places.
            let taken = decided
                .iter()
                .filter(|decided| {
                    state.places[decided.0] == NONE
                        && state.cell_of[decided.0] == state.cell_of[factor]
                })
                .count();
            let &place = cell.places.get(taken)?;
            if self.patterns[factor] != self.patterns[cell.factors[0]] {
                return None;
            }
            (place, self.relaxed[factor])
        };
        let target = match (&mut slots, self.groups[factor]) {
            (Slots::Listed(elements), SlotGroup::Listed(group)) => {
                let (target, least) = group.least_target(*elements, slot - starts[factor]);
                *elements = least;
                target
            }
            (Slots::Full { next, .. }, _) => {
                let next = &mut next[self.direction(slot)];
                *next += 1;
                *next - 1
            }
            (Slots::Listed(_), SlotGroup::Full { .. }) => {
                unreachable!("these slots are not listed")
            }
        };
        Some(First {
            label: state.word[starts[place] + target],
            factor,
            place,
            slot: target,
            slots,
        })
    }

    fn root(&self) -> State {
        let count = self.groups.len();
        let mut cells = vec![Cell::default(); self.root_cells.last().map_or(0, |last| last + 1)];
        for (factor, &cell) in self.root_cells.iter().enumerate() {
            cells[cell].factors.push(factor);
        }
        for cell in &mut cells {
            cell.factors.sort_by_key(|&factor| self.patterns[factor]);
        }
        State {
            word: Vec::with_capacity(self.owner.len()),
            next: self.bases.clone(),
            cells,
            cell_of: self.root_cells.clone(),
            places: vec![NONE; count],
            slots: vec![Slots::Listed(0); count],
            lines: if self.full.iter().any(Option::is_some) {
                vec![NONE; self.owner.len()]
            } else {
                Vec::new()
            },
        }
    }

    /// Finds the least labels for the next place.
    fn step(&self, state: &State, place: usize, trial: &mut Trial) -> Result<Step, TooManyChoices> {
        let cell = &state.cells[self.root_cells[place]];
        let mut best: Option<Vec<usize>> = None;
        let mut choices: Vec<Choice> = Vec::new();
        // The place that the first label of the best block points to.
        let mut bound: Option<usize> = None;
        for (index, &factor) in cell.factors.iter().enumerate() {
            let (link, named) = self.first_link(state, factor);
            // Labels grow with the place of the other end.
            if !named && bound.zip(link).is_some_and(|(bound, link)| link > bound) {
                continue;
            }
            // Without a link to the word so far, the first pattern is least.
            if link.is_none() && index > 0 {
                continue;
            }
            let group = match self.groups[factor] {
                SlotGroup::Listed(group) => group,
                SlotGroup::Full { .. } => {
                    let full = self.full[factor].as_ref().expect("its slots are sorted");
                    let limit = Bound::new(best.as_deref());
                    let Some((read, order)) = self.place_full(state, full, limit)? else {
                        continue;
                    };
                    if order == Ordering::Less {
                        best = Some(read.block);
                        choices.clear();
                        bound = (full.names.is_empty())
                            .then(|| read.ends[0].decided.first())
                            .flatten()
                            .map(|first| first.1);
                    }
                    let slots = read.slots;
                    let ways = read.ends.into_iter();
                    choices.extend(ways.filter(|ends| !ends.decisions.is_empty()).map(|ends| {
                        Choice {
                            factor,
                            slots,
                            ends,
                        }
                    }));
                    continue;
                }
            };
            let elements = match self.relaxed[factor] {
                Slots::Listed(relaxed) if link.is_none() => 1 << relaxed.trailing_zeros(),
                _ => group.all(),
            };
            // Only choices of the same factor can have the same decisions.
            let mut own = choices.len();
            for element in members(elements) {
                let limit = Bound::new(best.as_deref());
                match self.try_place(state, factor, group, element, limit, trial) {
                    Ordering::Greater => continue,
                    Ordering::Equal => {}
                    Ordering::Less => {
                        best = Some(trial.block.clone());
                        choices.clear();
                        own = 0;
                        let first = self.arranged.layout.starts[factor];
                        bound = (group.rank() > 0)
                            .then(|| first + group.source(element, 0))
                            .filter(|slot| trial.ends.decisions.first() == Some(slot))
                            .map(|_| trial.ends.decided[0].1);
                    }
                }
                if trial.ends.decisions.is_empty() {
                    continue;
                }
                let known = choices[own..]
                    .iter_mut()
                    .find(|choice| choice.ends.decisions == trial.ends.decisions);
                if let Some(Choice {
                    slots: Slots::Listed(elements),
                    ..
                }) = known
                {
                    *elements |= 1 << element;
                } else {
                    choices.push(Choice {
                        factor,
                        slots: Slots::Listed(1 << element),
                        ends: trial.ends.clone(),
                    });
                }
            }
        }
        Ok(Step {
            block: best.expect("each remaining place has a factor"),
            choices,
        })
    }

    /// The first finished place that a contraction of this factor can lead to,
    /// and whether the factor has a name in some slot.
    fn first_link(&self, state: &State, factor: usize) -> (Option<usize>, bool) {
        let mut named = false;
        let mut first: Option<usize> = None;
        for &partner in &self.partner[self.arranged.layout.slots(factor)] {
            if partner == NONE {
                named = true;
                continue;
            }
            let other = self.owner[partner];
            let place = if other == factor {
                None
            } else if state.places[other] != NONE {
                Some(state.places[other])
            } else {
                let cell = &state.cells[state.cell_of[other]];
                cell.places
                    .first()
                    .copied()
                    .filter(|_| self.patterns[other] == self.patterns[cell.factors[0]])
            };
            first = first.into_iter().chain(place).min();
        }
        (first, named)
    }

    /// Finishes a place with the given labels.
    fn apply(&self, state: &mut State, place: usize, block: &[usize], choice: Option<&Choice>) {
        for (&label, &index_type) in block.iter().zip(&self.types[state.word.len()..]) {
            if label >= state.next[index_type] {
                state.next[index_type] += 2;
            }
        }
        state.word.extend(block);
        let current = self.root_cells[place];
        if let Some(Choice {
            factor,
            slots,
            ends,
        }) = choice
        {
            if let Some(full) = &self.full[*factor] {
                for (index, &slot) in ends.decisions.iter().enumerate() {
                    state.lines[slot] = full.names.len() + index;
                }
            }
            for (&slot, &first) in ends.decisions.iter().zip(&ends.firsts) {
                if let Some(line) = state.lines.get_mut(self.partner[slot]) {
                    *line = first;
                }
            }
            for &(factor, place, slots) in ends.decided.iter().chain([&(*factor, place, *slots)]) {
                state.slots[factor] = slots;
                if state.places[factor] == NONE {
                    state.places[factor] = place;
                    let cell = &mut state.cells[state.cell_of[factor]];
                    cell.factors.retain(|&other| other != factor);
                    cell.places.retain(|&other| other != place);
                }
            }
        } else {
            state.cells[current].places.push(place);
        }

        // Once the finished places use up a pattern, its factors are there.
        let index = state.cells.len();
        let cell = &mut state.cells[current];
        let alike = cell
            .factors
            .partition_point(|&factor| self.patterns[factor] == self.patterns[cell.factors[0]]);
        if alike == cell.places.len() && alike < cell.factors.len() {
            let rest = cell.factors.split_off(alike);
            let closed = std::mem::replace(
                cell,
                Cell {
                    places: Vec::new(),
                    factors: rest,
                },
            );
            for &factor in &closed.factors {
                state.cell_of[factor] = index;
            }
            state.cells.push(closed);
        }
    }

    /// Finishes a place by the first choice. Returns the place as a new level
    /// if there are several.
    fn proceed(
        &self,
        state: &mut State,
        place: usize,
        block: &[usize],
        choices: Vec<Choice>,
    ) -> Option<Level> {
        let before = (choices.len() > 1).then(|| state.clone());
        self.apply(state, place, block, choices.first());
        before.map(|state| Level {
            place,
            state,
            worse: vec![false; choices.len()],
            choices: choices.into(),
            chosen: 0,
        })
    }

    /// The state after one choice of a level. All give the same labels.
    fn follow(&self, level: &Level, choice: usize, word: &[usize]) -> State {
        let mut state = level.state.clone();
        let block = &word[self.arranged.layout.slots(level.place)];
        self.apply(&mut state, level.place, block, Some(&level.choices[choice]));
        state
    }

    /// Picks an arrangement of a state. Factors without a place, and lines of
    /// [`Full`] factors that are not decided, follow another arrangement. This
    /// fails if such a line would then be at another position.
    fn arrangement(&self, state: &State, like: &Arrangement) -> Option<Arrangement> {
        let mut places = state.places.clone();
        for cell in &state.cells {
            for (&place, &factor) in cell.places.iter().zip(&cell.factors) {
                places[factor] = place;
            }
        }
        let mut arrangement = Arrangement {
            slots: vec![NONE; self.owner.len()],
            negative: vec![false; places.len()],
            places,
        };
        for factor in 0..self.groups.len() {
            let range = self.arranged.layout.slots(factor);
            if arrangement.places[factor] == NONE {
                arrangement.places[factor] = like.places[factor];
                arrangement.slots[range.clone()].copy_from_slice(&like.slots[range]);
                arrangement.negative[factor] = like.negative[factor];
                continue;
            }
            let slots = if state.places[factor] == NONE {
                self.relaxed[factor]
            } else {
                state.slots[factor]
            };
            match (slots, self.groups[factor], &self.full[factor]) {
                (Slots::Full { loops, .. }, _, Some(full)) => {
                    for (index, &slot) in full.names.iter().enumerate() {
                        arrangement.slots[slot] = index;
                    }
                    for (index, &slot) in full.loops.iter().flatten().enumerate() {
                        arrangement.slots[slot] = loops + index;
                    }
                    for &slot in &full.lines {
                        arrangement.slots[slot] = if state.lines[slot] != NONE {
                            state.lines[slot]
                        } else if like.places.get(factor) == Some(&arrangement.places[factor]) {
                            like.slots[slot]
                        } else {
                            return None;
                        };
                    }
                    arrangement.negative[factor] =
                        full.negative && sorts_oddly(&arrangement.slots[range]);
                }
                (Slots::Listed(elements), SlotGroup::Listed(group), _) => {
                    let element = elements.trailing_zeros() as usize;
                    self.set_element(&mut arrangement, factor, group, element);
                }
                _ => unreachable!("these slots are not listed"),
            }
        }
        Some(arrangement)
    }

    fn set_element(
        &self,
        arrangement: &mut Arrangement,
        factor: usize,
        group: &Listed,
        element: usize,
    ) {
        for (index, slot) in self.arranged.layout.slots(factor).enumerate() {
            arrangement.slots[slot] = group.target(element, index);
        }
        arrangement.negative[factor] = group.is_odd(element);
    }

    /// The position to which an arrangement takes an input slot.
    fn target(&self, arrangement: &Arrangement, slot: usize) -> usize {
        let place = arrangement.places[self.owner[slot]];
        self.arranged.layout.starts[place] + arrangement.slots[slot]
    }

    /// The symmetries that the fixed order of names, loops and parallel lines
    /// hides, and factors of their number.
    fn hidden_symmetries(&self, arrangement: &Arrangement) -> (Vec<Symmetry>, Vec<usize>) {
        let mut symmetries = Vec::new();
        let mut factors = Vec::new();
        let mut other = arrangement.clone();
        // Exchange pairs of slots, each within one factor.
        let mut exchange = |pairs: &[[usize; 2]]| {
            let mut owners: Vec<_> = pairs.iter().map(|pair| self.owner[pair[0]]).collect();
            let swap = |other: &mut Arrangement| {
                for (pair, &owner) in pairs.iter().zip(&owners) {
                    other.slots.swap(pair[0], pair[1]);
                    let full = self.full[owner].as_ref();
                    other.negative[owner] ^= full.is_some_and(|full| full.negative);
                }
            };
            swap(&mut other);
            let mut changed = owners.clone();
            changed.sort_unstable();
            changed.dedup();
            symmetries.push(self.fixer(arrangement, &other, &changed));
            swap(&mut other);
            owners.clear();
        };
        for full in self.full.iter().flatten() {
            let mut run = 1;
            for pair in full.names.windows(2) {
                if self.arranged.word[pair[0]] == self.arranged.word[pair[1]] {
                    run += 1;
                    factors.push(run);
                    exchange(&[[pair[0], pair[1]]]);
                } else {
                    run = 1;
                }
            }
            for (index, ends) in full.loops.iter().enumerate() {
                if self.space.declarations.types[self.types[ends[0]]] != Metric::None {
                    factors.push(2);
                    exchange(&[*ends]);
                }
                if let Some(before) = index.checked_sub(1).map(|before| full.loops[before]) {
                    factors.push(index + 1);
                    exchange(&[[before[0], ends[0]], [before[1], ends[1]]]);
                }
            }
            for &slot in &full.lines {
                let partner = self.partner[slot];
                if slot < partner && self.previous[slot] != NONE {
                    let mut size = 1;
                    let mut line = slot;
                    while self.previous[line] != NONE {
                        line = self.previous[line];
                        size += 1;
                    }
                    factors.push(size);
                    let before = self.previous[slot];
                    exchange(&[[before, slot], [self.partner[before], partner]]);
                }
            }
        }
        (symmetries, factors)
    }

    /// The symmetry that takes one arrangement of the least word to another.
    /// They differ in the given factors only, which are sorted.
    fn fixer(&self, from: &Arrangement, to: &Arrangement, factors: &[usize]) -> Symmetry {
        let Declarations { types, kinds, .. } = &self.space.declarations;
        let Arranged { layout, frame, .. } = self.arranged;
        let mut at_place: Vec<_> = factors.iter().map(|&f| (to.places[f], f)).collect();
        at_place.sort_unstable();
        let mut fixer = Symmetry {
            negative: false,
            slots: Vec::new(),
            factors: Vec::new(),
        };
        let mut odd_images = Vec::new();
        for &factor in factors {
            let index = at_place
                .binary_search_by_key(&from.places[factor], |&(place, _)| place)
                .expect("both arrangements use the same places");
            let image = at_place[index].1;
            if image != factor {
                fixer.factors.push((factor, image));
            }
            if kinds[frame[factor]].grade == Grade::Odd {
                odd_images.push(image);
            }
            fixer.negative ^= from.negative[factor] ^ to.negative[factor];
            let images = layout.slots(image);
            for source in layout.slots(factor) {
                let same = |&slot: &usize| to.slots[slot] == from.slots[source];
                let target = (images.clone().find(same)).expect("a factor fills its block");
                if source != target {
                    fixer.slots.push((source, target));
                }
                let partner = self.partner[source];
                if partner != NONE
                    && types[self.types[source]] == Metric::Antisymmetric
                    && (source < partner || factors.binary_search(&self.owner[partner]).is_err())
                {
                    fixer.negative ^= (self.target(from, source) < self.target(from, partner))
                        ^ (self.target(to, source) < self.target(to, partner));
                }
            }
        }
        fixer.negative ^= sorts_oddly(&odd_images);
        fixer
    }

    /// The sign of an arrangement as a move of the input.
    fn is_odd(&self, arrangement: &Arrangement) -> bool {
        let Declarations { types, kinds, .. } = &self.space.declarations;
        let frame = &self.arranged.frame;
        let odd_places: Vec<_> = (0..frame.len())
            .filter(|&factor| kinds[frame[factor]].grade == Grade::Odd)
            .map(|factor| arrangement.places[factor])
            .collect();
        let mut odd = sorts_oddly(&odd_places);
        for negative in &arrangement.negative {
            odd ^= negative;
        }
        for (slot, &partner) in self.partner.iter().enumerate() {
            // The upper end has the even number.
            if partner != NONE
                && types[self.types[slot]] == Metric::Antisymmetric
                && (self.arranged.word[slot] - self.arranged.names) % 2 == 0
            {
                odd ^= self.target(arrangement, slot) > self.target(arrangement, partner);
            }
        }
        odd
    }
}

/// Exchangeable slots lead to more choices than are worth listing.
#[derive(Debug)]
struct TooManyChoices;

struct Search<'a> {
    input: Input<'a>,
    best: Vec<usize>,
    /// The places on the way to the least word that have several choices.
    path: Vec<Level>,
    /// The level whose chosen decision involves each input slot.
    level_of: Vec<usize>,
    leaf: State,
    arrangement: Arrangement,
    /// Symmetries with the first level whose decisions they do not fix.
    fixers: Vec<(Symmetry, usize)>,
    visited: usize,
    budget: usize,
    trial: Trial,
}

/// Finds the least word of a monomial. Returns nothing if one of its slot
/// groups is neither full nor listed.
pub(super) fn solve(
    space: &Space,
    arranged: &Arranged,
    budget: usize,
) -> Option<Result<Outcome, CosetError>> {
    let input = Input::new(space, arranged)?;
    let root = input.root();
    let mut search = Search {
        best: Vec::new(),
        path: Vec::new(),
        level_of: vec![NONE; input.owner.len()],
        leaf: root.clone(),
        arrangement: Arrangement::default(),
        fixers: Vec::new(),
        visited: 0,
        budget,
        trial: Trial::default(),
        input,
    };
    Some(search.run(root).map(|()| search.finish()))
}

impl Search<'_> {
    fn run(&mut self, root: State) -> Result<(), CosetError> {
        self.descend(root, 0)?;
        let mut depth = self.path.len();
        while depth > 0 {
            if self.settle(depth - 1)? {
                depth = self.path.len();
            } else {
                depth -= 1;
            }
        }
        Ok(())
    }

    fn step(&mut self, state: &State, place: usize) -> Result<Step, CosetError> {
        let exceeded = CosetError::NodeBudgetExceeded {
            node_budget: self.budget,
        };
        if self.visited == self.budget {
            return Err(exceeded);
        }
        self.visited += 1;
        let step = self.input.step(state, place, &mut self.trial);
        step.map_err(|TooManyChoices| exceeded)
    }

    /// Follows the least labels to a complete word, which becomes the best.
    fn descend(&mut self, mut state: State, first: usize) -> Result<(), CosetError> {
        for place in first..self.input.groups.len() {
            let step = self.step(&state, place)?;
            let next = self
                .input
                .proceed(&mut state, place, &step.block, step.choices);
            self.path.extend(next);
        }
        self.best.clone_from(&state.word);
        self.arrangement = (self.input)
            .arrangement(&state, &Arrangement::default())
            .expect("a complete word decides all lines");
        self.leaf = state;

        self.level_of.fill(NONE);
        for (index, level) in self.path.iter().enumerate() {
            for &slot in &level.choices[level.chosen].ends.decisions {
                self.level_of[slot] = index;
            }
        }
        let known = std::mem::take(&mut self.fixers);
        for (fixer, _) in known {
            self.retain(fixer);
        }
        self.retain_free();
        Ok(())
    }

    fn retain(&mut self, fixer: Symmetry) {
        let moved = fixer.slots.iter().map(|&(slot, _)| self.level_of[slot]);
        let depth = moved.min().unwrap_or(NONE);
        self.fixers.push((fixer, depth));
    }

    /// Records the symmetries behind everything that the leaf leaves open.
    fn retain_free(&mut self) {
        let mut other = self.arrangement.clone();
        let mut free = Vec::new();
        for cell in &self.leaf.cells {
            for pair in cell.factors.windows(2) {
                let mut pair = [pair[0], pair[1]];
                pair.sort_unstable();
                other.places.swap(pair[0], pair[1]);
                free.push(self.input.fixer(&self.arrangement, &other, &pair));
                other.places.swap(pair[0], pair[1]);
            }
        }
        for (factor, group) in self.input.groups.iter().enumerate() {
            let (SlotGroup::Listed(group), Slots::Listed(elements)) =
                (group, self.free_slots(factor))
            else {
                continue;
            };
            for element in group.coset_generators(elements) {
                self.input.set_element(&mut other, factor, group, element);
                free.push(self.input.fixer(&self.arrangement, &other, &[factor]));
            }
            let first = elements.trailing_zeros() as usize;
            self.input.set_element(&mut other, factor, group, first);
        }
        for fixer in free {
            self.retain(fixer);
        }
    }

    /// The slot permutations of a factor that all give the least word.
    fn free_slots(&self, factor: usize) -> Slots {
        if self.leaf.places[factor] == NONE {
            self.input.relaxed[factor]
        } else {
            self.leaf.slots[factor]
        }
    }

    /// Settles all other choices at one level of the path. Returns whether a
    /// smaller word has replaced the best one.
    fn settle(&mut self, depth: usize) -> Result<bool, CosetError> {
        let choices = Rc::clone(&self.path[depth].choices);
        let mut classes = self.classes(&choices, depth, &[]);
        while let Some(other) = classes.unsettled(&self.path[depth]) {
            match self.probe(depth, other)? {
                Probe::Worse => self.path[depth].worse[other] = true,
                Probe::Equal(arrangement) => {
                    let factors: Vec<_> = (0..self.input.groups.len()).collect();
                    let fixer = self.input.fixer(&self.arrangement, &arrangement, &factors);
                    classes.join_images(&fixer);
                    self.retain(fixer);
                }
                Probe::Better(levels, state, place) => {
                    self.path.truncate(depth + 1);
                    let level = &mut self.path[depth];
                    // Its subtree was settled, so it has only greater words.
                    level.worse[level.chosen] = true;
                    level.chosen = other;
                    self.path.extend(levels);
                    self.descend(state, place)?;
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Joins choices by the known symmetries that fix the decisions of the
    /// path above a level and some further decided slots.
    fn classes<'a>(&self, choices: &'a [Choice], depth: usize, decided: &[usize]) -> Classes<'a> {
        let mut classes = Classes::new(choices);
        for (fixer, fixed) in &self.fixers {
            if *fixed >= depth && decided.iter().all(|&slot| image(fixer, slot) == slot) {
                classes.join_images(fixer);
            }
        }
        classes
    }

    /// Returns another choice for the last level of a branch, which starts
    /// with a given choice at a level of the path.
    fn next_choice(&self, depth: usize, other: usize, branch: &[Level]) -> Option<usize> {
        let (last, before) = branch.split_last()?;
        let mut decided = self.path[depth].choices[other].ends.decisions.clone();
        for level in before {
            decided.extend(&level.choices[level.chosen].ends.decisions);
        }
        self.classes(&last.choices, depth, &decided).unsettled(last)
    }

    /// Searches below another choice of a level until its outcome is known.
    fn probe(&mut self, depth: usize, other: usize) -> Result<Probe, CosetError> {
        let level = &self.path[depth];
        let mut place = level.place + 1;
        let mut state = self.input.follow(level, other, &self.best);
        let mut levels: Vec<Level> = Vec::new();
        while place < self.input.groups.len() {
            let step = self.step(&state, place)?;
            let range = self.input.arranged.layout.slots(place);
            match step.block[..].cmp(&self.best[range]) {
                Ordering::Less => return Ok(Probe::Better(levels, state, place)),
                Ordering::Equal => {
                    let next = self
                        .input
                        .proceed(&mut state, place, &step.block, step.choices);
                    levels.extend(next);
                    place += 1;
                    if let Some(arrangement) = self.rejoin(&state, place) {
                        return Ok(Probe::Equal(arrangement));
                    }
                }
                Ordering::Greater => loop {
                    let Some(level) = levels.last_mut() else {
                        return Ok(Probe::Worse);
                    };
                    level.worse[level.chosen] = true;
                    if let Some(next) = self.next_choice(depth, other, &levels) {
                        let level = levels.last_mut().expect("the last level is still there");
                        level.chosen = next;
                        state = self.input.follow(level, next, &self.best);
                        place = level.place + 1;
                        break;
                    }
                    levels.pop();
                },
            }
        }
        let arrangement = self.input.arrangement(&state, &self.arrangement);
        Ok(Probe::Equal(
            arrangement.expect("a complete word decides all lines"),
        ))
    }

    /// Completes a state by the best arrangement, if it has used the same
    /// factors and has put every end that is still open at the same position.
    /// The remaining labels are then the same as well.
    fn rejoin(&self, state: &State, place: usize) -> Option<Arrangement> {
        let used = |factor: usize| {
            state.places[factor] != NONE || !state.cells[state.cell_of[factor]].places.is_empty()
        };
        let count = self.input.groups.len();
        if (0..count).any(|factor| used(factor) != (self.arrangement.places[factor] < place)) {
            return None;
        }
        let arrangement = self.input.arrangement(state, &self.arrangement)?;
        let is_alike = |(slot, &partner): (usize, &usize)| {
            partner == NONE
                || used(self.input.owner[slot]) == used(self.input.owner[partner])
                || self.input.target(&arrangement, slot)
                    == self.input.target(&self.arrangement, slot)
        };
        let alike = self.input.partner.iter().enumerate().all(is_alike);
        alike.then_some(arrangement)
    }

    /// Reads the result off the settled path.
    fn finish(self) -> Outcome {
        let mut stabiliser_factors = Vec::new();
        // Below the last level the leaf describes all symmetries.
        for cell in &self.leaf.cells {
            stabiliser_factors.extend(2..=cell.factors.len());
        }
        for factor in 0..self.input.groups.len() {
            if let Slots::Listed(elements) = self.free_slots(factor) {
                stabiliser_factors.push(elements.count_ones() as usize);
            }
        }
        let mut needed: Vec<bool> = self
            .fixers
            .iter()
            .map(|&(_, fixed)| fixed == NONE)
            .collect();
        for (depth, level) in self.path.iter().enumerate() {
            let mut classes = Classes::new(&level.choices);
            let mut joined = Vec::new();
            for (index, (fixer, fixed)) in self.fixers.iter().enumerate() {
                if *fixed >= depth {
                    let new = classes.join_images(fixer);
                    joined.extend(new.into_iter().map(|choice| (index, choice)));
                }
            }
            let chosen = classes.root(level.chosen);
            for (index, choice) in joined {
                needed[index] |= classes.root(choice) == chosen;
            }
            let alike = (0..level.choices.len()).filter(|&choice| classes.root(choice) == chosen);
            stabiliser_factors.push(alike.count());
        }
        let (hidden, hidden_factors) = self.input.hidden_symmetries(&self.arrangement);
        stabiliser_factors.extend(hidden_factors);
        stabiliser_factors.retain(|&factor| factor > 1);

        let negative = self.input.is_odd(&self.arrangement);
        let targets = (0..self.input.owner.len())
            .map(|slot| self.input.target(&self.arrangement, slot))
            .collect();
        let mut keep = needed.into_iter();
        Outcome {
            word: self.best,
            targets,
            places: self.arrangement.places,
            negative,
            fixers: self
                .fixers
                .into_iter()
                .map(|(fixer, _)| fixer)
                .filter(|_| keep.next() == Some(true))
                .chain(hidden)
                .collect(),
            stabiliser_factors,
            visited: self.visited,
        }
    }
}

/// The choices of a level up to known symmetries.
struct Classes<'a> {
    choices: &'a [Choice],
    /// The choices sorted by their decisions, which determine them.
    sorted: Vec<usize>,
    /// Each decided slot with a choice that involves it, sorted.
    by_slot: Vec<(usize, usize)>,
    roots: Vec<usize>,
}

impl<'a> Classes<'a> {
    fn new(choices: &'a [Choice]) -> Self {
        let mut sorted: Vec<_> = (0..choices.len()).collect();
        sorted.sort_unstable_by_key(|&index| &choices[index].ends.decisions);
        let mut by_slot: Vec<_> = choices
            .iter()
            .enumerate()
            .flat_map(|(index, choice)| {
                choice.ends.decisions.iter().map(move |&slot| (slot, index))
            })
            .collect();
        by_slot.sort_unstable();
        Self {
            choices,
            sorted,
            by_slot,
            roots: (0..choices.len()).collect(),
        }
    }

    fn root(&self, mut choice: usize) -> usize {
        while self.roots[choice] != choice {
            choice = self.roots[choice];
        }
        choice
    }

    /// Finds a choice that no symmetry takes to the chosen one or to one
    /// known to be worse.
    fn unsettled(&self, level: &Level) -> Option<usize> {
        let mut settled = vec![false; self.choices.len()];
        settled[self.root(level.chosen)] = true;
        for choice in 0..settled.len() {
            settled[self.root(choice)] |= level.worse[choice];
        }
        (0..settled.len()).find(|&choice| !settled[self.root(choice)])
    }

    /// Joins each choice with its image under a symmetry that fixes all
    /// earlier decisions. Returns the choices for which this was new.
    fn join_images(&mut self, fixer: &Symmetry) -> Vec<usize> {
        let mut new = Vec::new();
        for &(moved, _) in &fixer.slots {
            let first = self.by_slot.partition_point(|&(slot, _)| slot < moved);
            for index in first..self.by_slot.len() {
                let (slot, choice) = self.by_slot[index];
                if slot != moved {
                    break;
                }
                let decisions = &self.choices[choice].ends.decisions;
                let place = self
                    .sorted
                    .binary_search_by(|&other| {
                        let images = decisions.iter().map(|&slot| image(fixer, slot));
                        self.choices[other]
                            .ends
                            .decisions
                            .iter()
                            .copied()
                            .cmp(images)
                    })
                    .expect("a symmetry of the state permutes its choices");
                let roots = [self.root(choice), self.root(self.sorted[place])];
                if roots[0] != roots[1] {
                    self.roots[roots[0].max(roots[1])] = roots[0].min(roots[1]);
                    new.push(choice);
                }
            }
        }
        new
    }
}
