//! A second route to the four groups of a gluing, via coloured incidence.
//! Graph nodes begin with all vertices, followed by flags in caller order.

use super::{Gluing, Piece};
use crate::sparse::{Flag, Graph};

fn graph(mates: impl Iterator<Item = Option<usize>>, left: usize, pin: bool) -> Graph {
    let mut leg = 0;
    let flags: Vec<_> = mates
        .enumerate()
        .map(|(i, mate)| Flag {
            owner: i / 4,
            colour: if pin && mate.is_none() {
                leg += 1;
                leg
            } else {
                0
            },
            mate,
        })
        .collect();
    let vertices: Vec<_> = (0..flags.len() / 4)
        .map(|v| usize::from(v >= left))
        .collect();
    Graph::from_flags(&vertices, 2, &flags).expect("validated quartic matching")
}

impl Gluing {
    /// Encode the matching with both sides of the cut distinguished.
    /// Its automorphisms give the marked group on the input.
    pub fn marked_graph(&self) -> Graph {
        graph(
            self.mates().iter().copied().map(Some),
            self.left().mates().len() / 4,
            false,
        )
    }

    /// Encode the matching after forgetting the cut. Vertices have
    /// colour 0 and flags have colour 2, as on the marked left side.
    pub fn unmarked_graph(&self) -> Graph {
        graph(
            self.mates().iter().copied().map(Some),
            self.mates().len() / 4,
            false,
        )
    }
}

impl Piece {
    /// The incidence graph of the piece, permitting the free legs to move.
    pub fn graph(&self) -> Graph {
        graph(self.mates().iter().copied(), self.mates().len() / 4, false)
    }

    /// Pin free leg `k` by colour `3 + k`, using its rank in [`Piece::legs`].
    /// The graph remembers leg numbers through changes of slot coordinates.
    /// Its automorphisms form precisely the pointwise boundary kernel.
    pub fn pinned_graph(&self) -> Graph {
        graph(self.mates().iter().copied(), self.mates().len() / 4, true)
    }
}
