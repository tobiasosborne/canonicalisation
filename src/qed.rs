//! Connected diagrams in one-species spinor QED with fixed external labels.
//!
//! Each vertex has one entering and one leaving fermion port, and a photon
//! port. Permute vertices freely, preserving all three roles. External legs
//! are pinned individually. A directed loop is never explicitly reversed.
//!
//! [`Process::visit`] streams one representative per orbit, with the
//! exchange sign and the denominator of its symmetry factor. [`Process::census`]
//! sums the same stream by topology without expanding external permutations
//! or individual photon insertions. [`canonicalise`] works on arbitrary vertex
//! labellings. Its representative can differ from the construction order.
//!
//! ```
//! use canonicalisation::qed::{Filter, Process};
//! let scattering = Process::new(1, 2, 4);
//! let rows = scattering.census(Filter::ONE_PI)?;
//! assert_eq!(rows.total().to_string(), "10584");
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

mod census;
pub mod chords;
mod generate;
mod graph;
mod labels;
mod network;

pub use census::{Census, Multiplicity, Sector};
pub use graph::*;
pub use network::to_network;

use std::fmt;
use std::ops::ControlFlow;

/// A connected amplitude, excluding free propagators and the empty graph.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Process {
    /// Number of labelled sources and also of labelled sinks of fermion flow.
    pub pairs: usize,
    /// Number of individually labelled external photons.
    pub photons: usize,
    /// First Betti number of the internal multigraph, counting both species.
    pub loops: usize,
}

/// Which directed fermion cycles to retain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Cycles {
    /// Retain all cycles, including one-vertex tadpoles.
    #[default]
    All,
    /// Furry cut. Require every closed fermion cycle to have even length.
    Even,
    /// Quenched sector. No closed fermion cycle.
    None,
}

/// Selection on connected diagrams. The default keeps all of them.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Filter {
    /// Require connectivity after deleting any one internal edge.
    pub one_pi: bool,
    /// The closed-loop rule, applied after external photon insertions.
    pub cycles: Cycles,
}

impl Filter {
    /// No cuts beyond connectivity.
    pub const ALL: Self = Self {
        one_pi: false,
        cycles: Cycles::All,
    };
    /// No internal bridge of either species. No Furry cut.
    pub const ONE_PI: Self = Self {
        one_pi: true,
        ..Self::ALL
    };
    /// Drop odd closed cycles. Retain one-particle-reducible diagrams.
    pub const FURRY: Self = Self {
        cycles: Cycles::Even,
        ..Self::ALL
    };
}

/// One complete diagram. Clone the graph to retain it past the callback.
#[derive(Clone, Copy, Debug)]
pub struct Diagram<'a> {
    /// Vertices in construction order. External names have their final values.
    pub graph: &'a Graph,
    /// Final lengths of oriented closed fermion cycles in discovery order.
    pub cycles: &'a [usize],
    /// No internal bridge, including fermionic propagators.
    pub one_pi: bool,
    /// Relative sign: parity of the source-to-sink permutation plus one per
    /// closed fermion cycle. External wavefunction phases are excluded.
    pub negative: bool,
    /// Denominator of the unsigned factor 1/|Aut|. One with nonempty boundary.
    pub order: usize,
}

/// The requested index space cannot be represented by this machine.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SizeError;

impl fmt::Display for SizeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("QED diagram dimensions exceed the addressable index space")
    }
}

impl std::error::Error for SizeError {}

impl Process {
    /// Specify the numbers of fermion pairs, external photons and loops.
    pub const fn new(pairs: usize, photons: usize, loops: usize) -> Self {
        Self {
            pairs,
            photons,
            loops,
        }
    }

    /// Stream every selected diagram, in deterministic order and bounded
    /// working space independent of the number already emitted.
    ///
    /// # Errors
    /// Returns [`SizeError`] for unrepresentable dimensions.
    pub fn visit(self, filter: Filter, mut emit: impl FnMut(Diagram<'_>)) -> Result<(), SizeError> {
        let _: ControlFlow<()> = self.try_visit(filter, |d| {
            emit(d);
            ControlFlow::Continue(())
        })?;
        Ok(())
    }

    /// As [`Self::visit`], but a break immediately returns the callback's
    /// value. Only `Continue(())` certifies that iteration finished.
    ///
    /// # Errors
    /// Returns [`SizeError`] for unrepresentable dimensions.
    pub fn try_visit<B>(
        self,
        filter: Filter,
        mut emit: impl FnMut(Diagram<'_>) -> ControlFlow<B>,
    ) -> Result<ControlFlow<B>, SizeError> {
        let Some(size) = self.size(filter)? else {
            return Ok(ControlFlow::Continue(()));
        };
        let mut labels = labels::Expansion::new(self, size);
        Ok(generate::cores(self, filter, size, |core| {
            labels.visit(core, filter, &mut emit)
        }))
    }

    // Keep photon 0 as the root of a pure-photon graph. A fermionic tree
    // with one pair has no internal photons, so also start it at one vertex.
    fn size(self, filter: Filter) -> Result<Option<Size>, SizeError> {
        if self.pairs == 0 && (self.loops == 0 || filter.cycles == Cycles::None) {
            return Ok(None);
        }
        let internal = self.pairs.checked_add(self.loops).ok_or(SizeError)? - 1;
        let n = internal
            .checked_mul(2)
            .and_then(|k| k.checked_add(self.photons))
            .ok_or(SizeError)?;
        if n == 0 || (self.pairs == 0 && filter.cycles == Cycles::Even && n % 2 != 0) {
            return Ok(None);
        }
        if n > isize::MAX as usize / generate::FRAME_SIZE {
            return Err(SizeError);
        }
        let pinned = usize::from(self.photons != 0 && (self.pairs == 0 || internal == 0));
        Ok(Some(Size {
            n,
            core: internal * 2 + pinned,
            pinned,
        }))
    }
}

#[derive(Clone, Copy)]
struct Size {
    n: usize,
    core: usize,
    pinned: usize,
}
