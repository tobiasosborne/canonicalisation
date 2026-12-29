//! A simple graph for diagrams with distinguishable edge ends.

use super::Graph;
use std::fmt;

/// One slot of a vertex in a [flag graph](Graph::from_flags).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Flag {
    /// Zero-based index of the vertex that owns the slot.
    pub owner: usize,
    /// Named slot colour, independent of the vertex colours.
    pub colour: usize,
    /// Index into the flag slice. A free slot has no mate.
    pub mate: Option<usize>,
}

/// Invalid incidence data for [`Graph::from_flags`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FlagError {
    /// Vertex colour outside the declared palette.
    VertexColour(usize),
    /// This flag's colour plus the palette size exceeds `usize`.
    FlagColour(usize),
    /// This flag belongs to a missing vertex.
    Owner(usize),
    /// This flag has a missing, self or nonreciprocal mate.
    Mate(usize),
}

impl fmt::Display for FlagError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::VertexColour(i) => write!(out, "vertex {i} has a colour outside the palette"),
            Self::FlagColour(i) => write!(out, "colour overflow at flag {i}"),
            Self::Owner(i) => write!(out, "invalid owner at flag {i}"),
            Self::Mate(i) => write!(out, "invalid mate at flag {i}"),
        }
    }
}

impl std::error::Error for FlagError {}

impl Graph {
    /// Encode a diagram with free slots, loops and parallel edges as a simple graph.
    ///
    /// The first `n = vertices.len()` nodes are vertices, with named colours in
    /// `0..palette_size`. Node `n + i` is flag `i` and has colour
    /// `palette_size + flags[i].colour`. Use the same palette size when
    /// comparing diagrams. Every flag is adjacent to its owner and, when
    /// paired, to its mate. Assign different colours to pin distinct free legs.
    ///
    /// Every colour-preserving isomorphism maps vertices to vertices and
    /// flags to flags, preserving ownership and all pairs. Conversely every
    /// such pair of bijections lifts uniquely to a graph isomorphism.
    /// Slot permutations preserving the incidence data and colours are free.
    ///
    /// ```
    /// use canonicalisation::sparse::{Flag, Graph};
    ///
    /// // Four parallel edges. A permutation of the edges acts at both ends.
    /// let flags: Vec<_> = (0..8).map(|i| Flag {
    ///     owner: i / 4, colour: 0, mate: Some(i ^ 4),
    /// }).collect();
    /// let marked = Graph::from_flags(&[0, 1], 2, &flags)?;
    /// let full = Graph::from_flags(&[0, 0], 2, &flags)?;
    /// assert_eq!(marked.canonicalise().order.to_string(), "24");
    /// assert_eq!(full.canonicalise().order.to_string(), "48");
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    ///
    /// # Errors
    ///
    /// Rejects invalid colours, unknown owners and inconsistent pairs.
    pub fn from_flags(
        vertices: &[usize],
        palette_size: usize,
        flags: &[Flag],
    ) -> Result<Self, FlagError> {
        if let Some(i) = vertices.iter().position(|&c| c >= palette_size) {
            return Err(FlagError::VertexColour(i));
        }
        let n = vertices.len();
        let mut colours = Vec::with_capacity(n + flags.len());
        colours.extend_from_slice(vertices);
        let mut adj = Vec::with_capacity(n + flags.len());
        adj.resize_with(n, Vec::new);
        for (i, flag) in flags.iter().enumerate() {
            if flag.owner >= n {
                return Err(FlagError::Owner(i));
            }
            colours.push(
                palette_size
                    .checked_add(flag.colour)
                    .ok_or(FlagError::FlagColour(i))?,
            );
            // Owners receive flags in order. Each flag's owner precedes
            // every possible mate. Both kinds of row are already sorted.
            adj[flag.owner].push(n + i);
            adj.push(match flag.mate {
                None => vec![flag.owner],
                Some(j) if i != j && flags.get(j).is_some_and(|other| other.mate == Some(i)) => {
                    vec![flag.owner, n + j]
                }
                Some(_) => return Err(FlagError::Mate(i)),
            });
        }
        Ok(Self { colours, adj })
    }
}
