//! Compile a matching of factor ports to an exact signed word action.
//!
//! Every port is used once, by either an unordered internal wire or a fixed
//! external label. The caller specifies the permitted slot and factor moves
//! and their signs. In particular, the frontend treats slot numbers as local
//! to a factor and leaves physical compatibility and sign conventions to the
//! caller.

pub mod boundary;
pub mod components;
pub mod glue;
mod moves;
pub mod open;

pub use moves::{Move, Shape};

use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use std::fmt;

use crate::{
    Canonicalisation, CanonicalisationError, Generator, PermutationDomain, canonicalise,
    validate_permutation,
};

/// A slot of an input factor instance. Both indices are zero-based.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Port {
    pub factor: usize,
    pub slot: usize,
}

impl Port {
    pub const fn new(factor: usize, slot: usize) -> Self {
        Self { factor, slot }
    }
}

impl fmt::Display for Port {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "factor {} slot {}", self.factor, self.slot)
    }
}

/// One unordered internal wire or one attachment to a fixed external label.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Wire {
    /// Two distinct ports, possibly on the same factor.
    Internal(Port, Port),
    /// `label` is an index in `0..external_count` supplied to [`Network::new`].
    External { port: Port, label: usize },
}

/// A signed local slot generator. `pushforward[s]` is the destination of `s`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SlotGenerator {
    pub pushforward: Vec<usize>,
    pub negative: bool,
}

/// The exchange rule for copies of a single factor kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Exchange {
    /// Each occurrence has its own identity within the kind.
    Distinct,
    /// Adjacent occurrences can be exchanged, with the supplied sign for each
    /// transposition. Use `negative: true` for exchanges of odd copies.
    Exchangeable { negative: bool },
}

/// The arity, local signed slot generators, and exchange rule of one kind.
///
/// Names uniquely identify kinds. Exchanges act within a single named kind.
/// An empty generator list fixes every slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FactorKind {
    pub name: String,
    pub arity: usize,
    pub slot_generators: Vec<SlotGenerator>,
    pub exchange: Exchange,
}

/// Invalid kind, slot, or wiring data.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NetworkError {
    DuplicateKind {
        name: String,
    },
    UnknownKind {
        factor: usize,
        name: String,
    },
    InvalidSlotGenerator {
        kind: String,
        source: CanonicalisationError,
    },
    LabelCountOverflow,
    InvalidPort {
        port: Port,
    },
    SelfWire {
        port: Port,
    },
    ReusedPort {
        port: Port,
    },
    ExternalLabelOutOfBounds {
        label: usize,
        external_count: usize,
    },
    ReusedExternalLabel {
        label: usize,
    },
    MissingExternalLabel {
        label: usize,
    },
    MissingPort {
        port: Port,
    },
}

impl fmt::Display for NetworkError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateKind { name } => write!(f, "duplicate factor kind {name:?}"),
            Self::UnknownKind { factor, name } => {
                write!(f, "factor {factor} refers to unknown kind {name:?}")
            }
            Self::InvalidSlotGenerator { kind, source } => {
                write!(f, "invalid slot pushforward for kind {kind:?}: {source}")
            }
            Self::LabelCountOverflow => f.write_str("port and external label count exceeds usize"),
            Self::InvalidPort { port } => write!(f, "invalid port at {port}"),
            Self::SelfWire { port } => write!(f, "wire joins {port} to itself"),
            Self::ReusedPort { port } => write!(f, "port at {port} is wired more than once"),
            Self::ExternalLabelOutOfBounds {
                label,
                external_count,
            } => write!(f, "external label {label} is outside 0..{external_count}"),
            Self::ReusedExternalLabel { label } => {
                write!(f, "external label {label} is attached more than once")
            }
            Self::MissingExternalLabel { label } => write!(f, "external label {label} is missing"),
            Self::MissingPort { port } => write!(f, "missing wire at {port}"),
        }
    }
}

impl std::error::Error for NetworkError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::InvalidSlotGenerator { source, .. } => Some(source),
            _ => None,
        }
    }
}

/// A validated port matching over a declared list of factor kinds.
///
/// Compiled ports are ordered by kind name (Rust string order), occurrence
/// within the kind (input order), and slot. The ordering is a numbering
/// convention and carries no sign. To compare canonical words, use the same
/// kind declarations, factor multiplicities (including nullary factors),
/// within-kind identities for distinct factors, and external label meanings.
#[derive(Clone, Debug)]
pub struct Network {
    layout: Layout,
    word: Vec<usize>,
    label_count: usize,
}

/// The word and action understood by the signed word solver.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledNetwork {
    /// At each port, its mate's port index or a fixed external label.
    pub word: Vec<usize>,
    /// The number of ports plus the number of external labels.
    pub label_count: usize,
    /// Local moves, followed by exchanges of adjacent factors of each kind.
    pub generators: Vec<Generator>,
}

impl CompiledNetwork {
    /// Canonicalises the matching and returns its sign, transport paths, and
    /// orbit discovery edges. Witnesses index [`Self::generators`].
    ///
    /// # Errors
    /// Returns the solver's validation or signed-state budget error.
    pub fn canonicalise(
        &self,
        state_budget: usize,
    ) -> Result<Canonicalisation, CanonicalisationError> {
        canonicalise(&self.word, self.label_count, &self.generators, state_budget)
    }
}

impl Network {
    /// Builds a network. `factor_kinds[i]` names the kind of input factor `i`.
    /// Every declared external label and every port must occur exactly once
    /// in `wires`. Loops use two distinct ports on a factor, and parallel wires
    /// use distinct ports at each end.
    ///
    /// # Errors
    /// Rejects duplicate or unknown kinds, invalid slot permutations or port
    /// indices, self-wires, incomplete or conflicting attachments, and an
    /// overflowing label count.
    pub fn new(
        kinds: Vec<FactorKind>,
        factor_kinds: &[&str],
        external_count: usize,
        wires: &[Wire],
    ) -> Result<Self, NetworkError> {
        let layout = Layout::new(kinds, factor_kinds)?;
        let label_count = layout
            .port_count
            .checked_add(external_count)
            .ok_or(NetworkError::LabelCountOverflow)?;
        let mut mates = BTreeMap::new();
        let mut externals = BTreeSet::new();

        let mut attach = |port: Port, index: usize, label: usize| match mates.entry(index) {
            Entry::Vacant(entry) => {
                entry.insert(label);
                Ok(())
            }
            Entry::Occupied(_) => Err(NetworkError::ReusedPort { port }),
        };

        for &wire in wires {
            match wire {
                Wire::Internal(left, right) => {
                    let a = layout.checked_port(left)?;
                    let b = layout.checked_port(right)?;
                    if a == b {
                        return Err(NetworkError::SelfWire { port: left });
                    }
                    attach(left, a, b)?;
                    attach(right, b, a)?;
                }
                Wire::External { port, label } => {
                    let index = layout.checked_port(port)?;
                    if label >= external_count {
                        return Err(NetworkError::ExternalLabelOutOfBounds {
                            label,
                            external_count,
                        });
                    }
                    if !externals.insert(label) {
                        return Err(NetworkError::ReusedExternalLabel { label });
                    }
                    attach(port, index, layout.port_count + label)?;
                }
            }
        }
        if externals.len() != external_count {
            return Err(NetworkError::MissingExternalLabel {
                label: first_missing(externals.iter().copied()),
            });
        }
        if mates.len() != layout.port_count {
            let missing = first_missing(mates.keys().copied());
            let port = layout.port_at(missing).expect("missing index is a port");
            return Err(NetworkError::MissingPort { port });
        }

        Ok(Self {
            layout,
            word: mates.into_values().collect(),
            label_count,
        })
    }

    /// Maps an input port to its index in the compiled word.
    pub fn port_index(&self, port: Port) -> Option<usize> {
        self.layout.checked_port(port).ok()
    }

    /// Maps a compiled port index back to the corresponding input factor slot.
    pub fn port_at(&self, index: usize) -> Option<Port> {
        self.layout.port_at(index)
    }

    /// Compiles just the declared generators. For a port pushforward `g`,
    /// positions are `g` inverted and labels are `g` extended by the identity
    /// on the external labels. Each sign bit is copied unchanged.
    pub fn compile(&self) -> CompiledNetwork {
        let n = self.word.len();
        let mut generators = Vec::new();

        for factor in &self.layout.factors {
            for slot_generator in &self.layout.kinds[factor.kind].slot_generators {
                let mut pushforward: Vec<_> = (0..n).collect();
                for (slot, &image) in slot_generator.pushforward.iter().enumerate() {
                    pushforward[factor.start + slot] = factor.start + image;
                }
                generators.push(compile_move(
                    pushforward,
                    self.label_count,
                    slot_generator.negative,
                ));
            }
        }

        for pair in self.layout.factors.windows(2) {
            let left = &pair[0];
            let right = &pair[1];
            if left.kind != right.kind {
                continue;
            }
            let kind = &self.layout.kinds[left.kind];
            if let Exchange::Exchangeable { negative } = kind.exchange {
                let mut pushforward: Vec<_> = (0..n).collect();
                for slot in 0..kind.arity {
                    pushforward.swap(left.start + slot, right.start + slot);
                }
                generators.push(compile_move(pushforward, self.label_count, negative));
            }
        }

        CompiledNetwork {
            word: self.word.clone(),
            label_count: self.label_count,
            generators,
        }
    }
}

#[derive(Clone, Debug)]
struct Layout {
    kinds: Vec<FactorKind>,
    factors: Vec<FactorInstance>,
    by_input: Vec<usize>,
    port_count: usize,
}

#[derive(Clone, Debug)]
struct FactorInstance {
    input: usize,
    kind: usize,
    start: usize,
}

impl Layout {
    fn new(mut kinds: Vec<FactorKind>, factor_kinds: &[&str]) -> Result<Self, NetworkError> {
        kinds.sort_unstable_by(|a, b| a.name.cmp(&b.name));
        for pair in kinds.windows(2) {
            if pair[0].name == pair[1].name {
                return Err(NetworkError::DuplicateKind {
                    name: pair[0].name.clone(),
                });
            }
        }
        for kind in &kinds {
            for (index, generator) in kind.slot_generators.iter().enumerate() {
                validate_permutation(
                    &generator.pushforward,
                    kind.arity,
                    index,
                    PermutationDomain::Positions,
                )
                .map_err(|source| NetworkError::InvalidSlotGenerator {
                    kind: kind.name.clone(),
                    source,
                })?;
            }
        }

        let mut factors = Vec::with_capacity(factor_kinds.len());
        for (input, &name) in factor_kinds.iter().enumerate() {
            let kind = kinds
                .binary_search_by(|kind| kind.name.as_str().cmp(name))
                .map_err(|_| NetworkError::UnknownKind {
                    factor: input,
                    name: name.to_owned(),
                })?;
            factors.push(FactorInstance {
                input,
                kind,
                start: 0,
            });
        }
        factors.sort_unstable_by_key(|factor| (factor.kind, factor.input));

        let mut port_count = 0usize;
        let mut by_input = vec![0; factors.len()];
        for (index, factor) in factors.iter_mut().enumerate() {
            by_input[factor.input] = index;
            factor.start = port_count;
            port_count = port_count
                .checked_add(kinds[factor.kind].arity)
                .ok_or(NetworkError::LabelCountOverflow)?;
        }
        Ok(Self {
            kinds,
            factors,
            by_input,
            port_count,
        })
    }

    fn checked_port(&self, port: Port) -> Result<usize, NetworkError> {
        let &index = self
            .by_input
            .get(port.factor)
            .ok_or(NetworkError::InvalidPort { port })?;
        let factor = &self.factors[index];
        if port.slot >= self.kinds[factor.kind].arity {
            return Err(NetworkError::InvalidPort { port });
        }
        Ok(factor.start + port.slot)
    }

    fn port_at(&self, index: usize) -> Option<Port> {
        if index >= self.port_count {
            return None;
        }
        // Every nullary factor with this start comes before the next nonempty
        // factor. The last start at or before a valid index owns that index.
        let end = self.factors.partition_point(|factor| factor.start <= index);
        let factor = &self.factors[end - 1];
        Some(Port::new(factor.input, index - factor.start))
    }
}

fn first_missing(indices: impl ExactSizeIterator<Item = usize>) -> usize {
    let len = indices.len();
    indices
        .enumerate()
        .find_map(|(expected, index)| (expected != index).then_some(expected))
        .unwrap_or(len)
}

fn compile_move(mut pushforward: Vec<usize>, label_count: usize, negative: bool) -> Generator {
    let port_count = pushforward.len();
    let mut positions = vec![0; port_count];
    for (source, &target) in pushforward.iter().enumerate() {
        positions[target] = source;
    }
    pushforward.extend(port_count..label_count);
    Generator {
        negative,
        positions,
        labels: pushforward,
    }
}

#[cfg(test)]
mod tests;
