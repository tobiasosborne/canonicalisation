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
//! [Proof](../../../docs/proofs/tensor-model.md)

use std::cmp::Ordering;
use std::rc::Rc;

use super::compile::{Arranged, sorts_oddly};
use super::group::{Elements, SlotGroup, members};
use super::{Declarations, Grade, Metric, Space, Symmetry};
use crate::coset::CosetError;

const NONE: usize = usize::MAX;

/// The image of a position under a symmetry.
fn image(fixer: &Symmetry, slot: usize) -> usize {
    fixer
        .slots
        .binary_search_by_key(&slot, |&(from, _)| from)
        .map_or(slot, |index| fixer.slots[index].1)
}

/// Where each factor of the input goes, and by which slot permutation.
#[derive(Clone, Debug)]
pub(super) struct Arrangement {
    pub(super) places: Vec<usize>,
    pub(super) elements: Vec<usize>,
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
    relaxed: Vec<Elements>,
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
    /// The slot permutations left for each factor with a decided place.
    elements: Vec<Elements>,
}

/// One way to continue a state at its next place.
#[derive(Clone, Debug)]
struct Choice {
    factor: usize,
    elements: Elements,
    /// The input slots put at the second ends of pairs, which decides them.
    decisions: Vec<usize>,
    /// Earlier factors that this decides, with their places and elements.
    decided: Vec<(usize, usize, Elements)>,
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
    decisions: Vec<usize>,
    decided: Vec<(usize, usize, Elements)>,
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
            relaxed: vec![0; frame.len()],
            root_cells: Vec::with_capacity(frame.len()),
        };
        let mut cell = 0;
        for place in 0..frame.len() {
            cell += usize::from(place > 0 && !arranged.exchangeable(space, place - 1));
            input.root_cells.push(cell);
        }
        input.compare_patterns();
        Some(input)
    }

    /// Finds the least block of each factor with all outside ends unmatched.
    fn compare_patterns(&mut self) {
        let empty = State {
            word: Vec::new(),
            next: self.bases.clone(),
            cells: vec![Cell::default()],
            cell_of: vec![0; self.groups.len()],
            places: vec![NONE; self.groups.len()],
            elements: Vec::new(),
        };
        let mut blocks: Vec<Vec<usize>> = Vec::with_capacity(self.groups.len());
        let mut trial = Trial::default();
        for factor in 0..self.groups.len() {
            let mut best: Option<Vec<usize>> = None;
            for element in 0..self.groups[factor].order {
                let order = self.try_place(&empty, factor, element, best.as_deref(), &mut trial);
                if order == Ordering::Less {
                    best = Some(trial.block.clone());
                    self.relaxed[factor] = 0;
                }
                if order != Ordering::Greater {
                    self.relaxed[factor] |= 1 << element;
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
    /// the state allows, and compares them with a bound. The result is `Less`
    /// without a bound, and the trial is complete unless it is `Greater`.
    fn try_place(
        &self,
        state: &State,
        factor: usize,
        element: usize,
        bound: Option<&[usize]>,
        trial: &mut Trial,
    ) -> Ordering {
        let group = self.groups[factor];
        let start = self.arranged.layout.starts[factor];
        let mut order = if bound.is_some() {
            Ordering::Equal
        } else {
            Ordering::Less
        };
        trial.block.clear();
        trial.next.clone_from(&state.next);
        trial.decisions.clear();
        trial.decided.clear();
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
                    self.find_first(state, partner, trial)
                };
                if let Some(first) = first {
                    if self.owner[partner] != factor {
                        trial.decisions.push(source);
                    }
                    self.other_end(first, index_type)
                } else {
                    let label = trial.next[index_type];
                    trial.next[index_type] += 2;
                    if self.space.declarations.types[index_type] == Metric::None {
                        label + (self.arranged.word[source] - self.arranged.names) % 2
                    } else {
                        label
                    }
                }
            };
            if let (Ordering::Equal, Some(bound)) = (order, bound) {
                order = label.cmp(&bound[slot]);
                if order == Ordering::Greater {
                    return order;
                }
            }
            trial.block.push(label);
        }
        order
    }

    /// Puts an input slot as early as possible among the finished places.
    /// Returns its label, or nothing if its factor has to come later.
    fn find_first(&self, state: &State, slot: usize, trial: &mut Trial) -> Option<usize> {
        let factor = self.owner[slot];
        let starts = &self.arranged.layout.starts;
        let group = self.groups[factor];
        let known = trial.decided.iter().position(|decided| decided.0 == factor);
        let (place, elements) = if let Some(index) = known {
            (trial.decided[index].1, trial.decided[index].2)
        } else if state.places[factor] != NONE {
            (state.places[factor], state.elements[factor])
        } else {
            let cell = &state.cells[state.cell_of[factor]];
            // Factors decided in this trial have taken the first places.
            let taken = trial
                .decided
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
        let (target, elements) = group.least_target(elements, slot - starts[factor]);
        if let Some(index) = known {
            trial.decided[index].2 = elements;
        } else {
            trial.decided.push((factor, place, elements));
        }
        Some(state.word[starts[place] + target])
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
            elements: vec![0; count],
        }
    }

    /// Finds the least labels for the next place.
    fn step(&self, state: &State, place: usize, trial: &mut Trial) -> Step {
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
            let elements = if link.is_some() {
                self.groups[factor].all()
            } else if index == 0 {
                1 << self.relaxed[factor].trailing_zeros()
            } else {
                continue;
            };
            // Only choices of the same factor can have the same decisions.
            let mut own = choices.len();
            for element in members(elements) {
                match self.try_place(state, factor, element, best.as_deref(), trial) {
                    Ordering::Greater => continue,
                    Ordering::Equal => {}
                    Ordering::Less => {
                        best = Some(trial.block.clone());
                        choices.clear();
                        own = 0;
                        let first = self.arranged.layout.starts[factor];
                        bound = (self.groups[factor].rank() > 0)
                            .then(|| first + self.groups[factor].source(element, 0))
                            .filter(|slot| trial.decisions.first() == Some(slot))
                            .map(|_| trial.decided[0].1);
                    }
                }
                if trial.decisions.is_empty() {
                    continue;
                }
                let known = choices[own..]
                    .iter_mut()
                    .find(|choice| choice.decisions == trial.decisions);
                if let Some(choice) = known {
                    choice.elements |= 1 << element;
                } else {
                    choices.push(Choice {
                        factor,
                        elements: 1 << element,
                        decisions: trial.decisions.clone(),
                        decided: trial.decided.clone(),
                    });
                }
            }
        }
        Step {
            block: best.expect("each remaining place has a factor"),
            choices,
        }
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
        if let Some(choice) = choice {
            let own = (choice.factor, place, choice.elements);
            for &(factor, place, elements) in choice.decided.iter().chain([&own]) {
                state.elements[factor] = elements;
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

    fn arrangement(&self, state: &State) -> Arrangement {
        let mut arrangement = Arrangement {
            places: state.places.clone(),
            elements: state
                .elements
                .iter()
                .map(|elements| elements.trailing_zeros() as usize)
                .collect(),
        };
        for cell in &state.cells {
            for (&place, &factor) in cell.places.iter().zip(&cell.factors) {
                arrangement.places[factor] = place;
                arrangement.elements[factor] = self.relaxed[factor].trailing_zeros() as usize;
            }
        }
        arrangement
    }

    /// The position to which an arrangement takes an input slot.
    fn target(&self, arrangement: &Arrangement, slot: usize) -> usize {
        let factor = self.owner[slot];
        let starts = &self.arranged.layout.starts;
        let element = arrangement.elements[factor];
        starts[arrangement.places[factor]]
            + self.groups[factor].target(element, slot - starts[factor])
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
            let group = self.groups[factor];
            let elements = [from.elements[factor], to.elements[image]];
            fixer.negative ^=
                group.is_odd(from.elements[factor]) ^ group.is_odd(to.elements[factor]);
            for slot in 0..group.rank() {
                let source = layout.starts[factor] + slot;
                let target = layout.starts[image]
                    + group.source(elements[1], group.target(elements[0], slot));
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
        for (group, &element) in self.groups.iter().zip(&arrangement.elements) {
            odd ^= group.is_odd(element);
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

/// Finds the least word of a monomial. Returns nothing if the elements of one
/// of its slot groups are not listed.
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
        arrangement: input.arrangement(&root),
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
        if self.visited == self.budget {
            return Err(CosetError::NodeBudgetExceeded {
                node_budget: self.budget,
            });
        }
        self.visited += 1;
        Ok(self.input.step(state, place, &mut self.trial))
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
        self.arrangement = self.input.arrangement(&state);
        self.leaf = state;

        self.level_of.fill(NONE);
        for (index, level) in self.path.iter().enumerate() {
            for &slot in &level.choices[level.chosen].decisions {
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
            for element in group.coset_generators(self.free_elements(factor)) {
                other.elements[factor] = element;
                free.push(self.input.fixer(&self.arrangement, &other, &[factor]));
            }
            other.elements[factor] = self.arrangement.elements[factor];
        }
        for fixer in free {
            self.retain(fixer);
        }
    }

    /// The slot permutations of a factor that all give the least word.
    fn free_elements(&self, factor: usize) -> Elements {
        if self.leaf.places[factor] == NONE {
            self.input.relaxed[factor]
        } else {
            self.leaf.elements[factor]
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
        let mut decided = self.path[depth].choices[other].decisions.clone();
        for level in before {
            decided.extend(&level.choices[level.chosen].decisions);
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
        Ok(Probe::Equal(self.input.arrangement(&state)))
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
        let mut arrangement = self.input.arrangement(state);
        for factor in (0..count).filter(|&factor| !used(factor)) {
            arrangement.places[factor] = self.arrangement.places[factor];
            arrangement.elements[factor] = self.arrangement.elements[factor];
        }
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
            stabiliser_factors.push(self.free_elements(factor).count_ones() as usize);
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
        sorted.sort_unstable_by_key(|&index| &choices[index].decisions);
        let mut by_slot: Vec<_> = choices
            .iter()
            .enumerate()
            .flat_map(|(index, choice)| choice.decisions.iter().map(move |&slot| (slot, index)))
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
                let decisions = &self.choices[choice].decisions;
                let place = self
                    .sorted
                    .binary_search_by(|&other| {
                        let images = decisions.iter().map(|&slot| image(fixer, slot));
                        self.choices[other].decisions.iter().copied().cmp(images)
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
