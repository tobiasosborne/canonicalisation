//! Factor kinds shared by all networks of a catalogue.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::slots::SlotGroup;
use crate::network::Exchange;
use crate::network::open::OpenKind;

/// A factor kind with its slot group.
#[derive(Debug)]
pub(super) struct Kind {
    pub declaration: OpenKind,
    pub slots: SlotGroup,
}

impl Kind {
    pub fn new(declaration: &OpenKind) -> Self {
        Self {
            slots: SlotGroup::new(declaration.slots.len(), &declaration.slot_generators),
            declaration: declaration.clone(),
        }
    }

    /// Whether an exchange of two occurrences is odd.
    pub fn is_odd(&self) -> bool {
        self.declaration.exchange == Exchange::Exchangeable { negative: true }
    }

    pub fn is_distinct(&self) -> bool {
        self.declaration.exchange == Exchange::Distinct
    }
}

/// A growing list of kinds. Two kinds are the same if their declarations are.
#[derive(Debug, Default)]
pub(super) struct Kinds {
    list: Vec<Arc<Kind>>,
    by_name: BTreeMap<String, Vec<u32>>,
    /// Position of each kind in the order by name. Kinds with one name are
    /// ordered by first use and never occur in the same network.
    ranks: Vec<u32>,
}

impl Kinds {
    pub fn list(&self) -> &[Arc<Kind>] {
        &self.list
    }

    pub fn rank(&self, kind: u32) -> u32 {
        self.ranks[kind as usize]
    }

    /// Returns the number of a kind, adding it if it is new.
    pub fn intern(&mut self, kind: &Arc<Kind>) -> u32 {
        let name = &kind.declaration.name;
        for &known in self.by_name.get(name).into_iter().flatten() {
            if self.list[known as usize].declaration == kind.declaration {
                return known;
            }
        }
        let number = u32::try_from(self.list.len()).expect("there are fewer than 2^32 kinds");
        self.list.push(Arc::clone(kind));
        self.by_name.entry(name.clone()).or_default().push(number);
        self.ranks.resize(self.list.len(), 0);
        for (rank, &kind) in self.by_name.values().flatten().enumerate() {
            self.ranks[kind as usize] = rank as u32;
        }
        number
    }
}
