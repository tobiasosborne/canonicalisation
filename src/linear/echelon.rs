//! Sparse elimination modulo a word-sized prime.
//!
//! The pivot of a row is its greatest remaining column. A row becomes a
//! substitution rule for its pivot, so reduction only moves to smaller
//! columns and one descending pass finishes it.

use super::field::Field;

const NONE: u32 = u32::MAX;

/// The rule `column = sum values[i] * columns[i]`, by descending column.
#[derive(Clone, Debug, Default)]
pub(super) struct Rule {
    pub(super) column: u32,
    pub(super) columns: Vec<u32>,
    pub(super) values: Vec<u64>,
    // The columns again, as bits of words.
    support: Vec<(u32, u64)>,
}

impl Rule {
    fn new(column: u32, columns: Vec<u32>, values: Vec<u64>) -> Self {
        let mut support: Vec<(u32, u64)> = Vec::new();
        for c in &columns {
            let (word, bit) = (c / 64, 1 << (c % 64));
            match support.last_mut() {
                Some((last, bits)) if *last == word => *bits |= bit,
                _ => support.push((word, bit)),
            }
        }
        Self {
            column,
            columns,
            values,
            support,
        }
    }
}

pub(super) struct Echelon {
    field: Field,
    // Column to index in `rules`, or NONE.
    lookup: Vec<u32>,
    rules: Vec<Rule>,
    // Unreduced sums of products, see `Field::accumulate`.
    entries: Vec<u128>,
    front: Front,
}

impl Echelon {
    pub(super) fn new(field: Field, columns: usize) -> Self {
        Self {
            field,
            lookup: vec![NONE; columns],
            rules: Vec::new(),
            entries: vec![0; columns],
            front: Front::new(columns),
        }
    }

    pub(super) fn rules(&self) -> &[Rule] {
        &self.rules
    }

    fn add(&mut self, column: u32, value: u64) {
        let entry = &mut self.entries[column as usize];
        *entry = self.field.accumulate(*entry, self.field.one(), value);
        self.front.insert(column / 64, 1 << (column % 64));
    }

    /// Moves the reduced form of the entries into the lists.
    fn reduce(&mut self, columns: &mut Vec<u32>, values: &mut Vec<u64>) {
        while let Some(c) = self.front.pop() {
            let entry = std::mem::take(&mut self.entries[c as usize]);
            let entry = self.field.reduce(entry);
            if entry == 0 {
                continue;
            }
            let Some(rule) = self.rules.get(self.lookup[c as usize] as usize) else {
                columns.push(c);
                values.push(entry);
                continue;
            };
            for &(word, bits) in &rule.support {
                self.front.insert(word, bits);
            }
            for (&j, &value) in rule.columns.iter().zip(&rule.values) {
                let slot = &mut self.entries[j as usize];
                *slot = self.field.accumulate(*slot, entry, value);
            }
        }
    }

    /// Adds a row and returns its pivot, or `None` if it depends on earlier
    /// rows.
    pub(super) fn insert(&mut self, row: impl Iterator<Item = (u32, u64)>) -> Option<u32> {
        for (column, value) in row {
            self.add(column, value);
        }
        let (mut columns, mut values) = (Vec::new(), Vec::new());
        self.reduce(&mut columns, &mut values);
        let &pivot = columns.first()?;
        let factor = self.field.negate(self.field.invert(values[0]));
        columns.remove(0);
        values.remove(0);
        for value in &mut values {
            *value = self.field.mul(*value, factor);
        }
        self.define(pivot, columns, values);
        Some(pivot)
    }

    /// Adds a rule for a column that has none, by descending column.
    pub(super) fn define(&mut self, column: u32, columns: Vec<u32>, values: Vec<u64>) {
        self.lookup[column as usize] = self.rules.len() as u32;
        self.rules.push(Rule::new(column, columns, values));
    }

    /// Rewrites the rules from an index on in columns without a rule.
    pub(super) fn substitute(&mut self, start: usize) {
        let mut order: Vec<usize> = (start..self.rules.len()).collect();
        order.sort_unstable_by_key(|&i| self.rules[i].column);
        for i in order {
            let mut rule = std::mem::take(&mut self.rules[i]);
            if rule
                .columns
                .iter()
                .any(|&c| self.lookup[c as usize] != NONE)
            {
                for (&column, &value) in rule.columns.iter().zip(&rule.values) {
                    self.add(column, value);
                }
                let (mut columns, mut values) = (rule.columns, rule.values);
                columns.clear();
                values.clear();
                self.reduce(&mut columns, &mut values);
                rule = Rule::new(rule.column, columns, values);
            }
            self.rules[i] = rule;
        }
    }
}

/// A set of columns that is emptied from the top.
///
/// Only columns below the last one removed may be inserted.
struct Front {
    // Bit `c % 64` of word `c / 64`, and the same again for nonzero words.
    words: Vec<u64>,
    summary: Vec<u64>,
    // No summary word at or beyond this index is in use.
    top: usize,
}

impl Front {
    fn new(columns: usize) -> Self {
        Self {
            words: vec![0; columns.div_ceil(64)],
            summary: vec![0; columns.div_ceil(64 * 64)],
            top: 0,
        }
    }

    /// Inserts the columns `64 * word + i` for the bits `i`.
    #[inline]
    fn insert(&mut self, word: u32, bits: u64) {
        let word = word as usize;
        let old = self.words[word];
        self.words[word] = old | bits;
        if old == 0 {
            self.summary[word / 64] |= 1 << (word % 64);
            self.top = self.top.max(word / 64 + 1);
        }
    }

    fn pop(&mut self) -> Option<u32> {
        while self.top != 0 {
            let summary = &mut self.summary[self.top - 1];
            if *summary == 0 {
                self.top -= 1;
                continue;
            }
            let index = 63 - summary.leading_zeros() as usize;
            let word = 64 * (self.top - 1) + index;
            let bits = &mut self.words[word];
            let bit = 63 - bits.leading_zeros();
            *bits ^= 1 << bit;
            if *bits == 0 {
                *summary ^= 1 << index;
            }
            return Some(64 * word as u32 + bit);
        }
        None
    }
}
