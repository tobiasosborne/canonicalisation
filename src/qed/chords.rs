//! Direct generation of a single oriented electron circle with named photons.
//!
//! Photon zero fixes the start. Follow the arrows, choose positions for the
//! other labels and match the remaining tips. No other fermion cycles are
//! constructed. Both orientations are retained whenever they are distinct.
//!
//! ```
//! use canonicalisation::qed::chords::{Circles, Skeleton, skeleton};
//!
//! let sector = Circles::new(4, 2)?; // Four named photons and two chords.
//! let mut crossed = 0;
//! sector.visit(|g| {
//!     if skeleton(g).unwrap() == Some(Skeleton::Alternating) {
//!         crossed += 1;
//!     }
//! });
//! assert_eq!(crossed, 210);
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

use super::{Graph, GraphError, SizeError};
use std::fmt;
use std::ops::ControlFlow;

/// One oriented circle with a nonempty, individually named photon boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Circles {
    photons: usize,
    vertices: usize,
}

/// Why the requested family cannot be generated with a named root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CircleError {
    /// Vacuum diagrams require a rotation quotient.
    NoPhoton,
    /// The graph or traversal stack would exceed the addressable index space.
    Size,
}

impl fmt::Display for CircleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoPhoton => f.write_str("a rooted circle requires at least one external photon"),
            Self::Size => SizeError.fmt(f),
        }
    }
}

impl std::error::Error for CircleError {}

impl Circles {
    /// Specify the total number of named photons and the number of internal
    /// photon chords. The loop rank is one plus the number of chords.
    ///
    /// # Errors
    /// Rejects a missing photon zero and unrepresentable dimensions.
    pub fn new(photons: usize, chords: usize) -> Result<Self, CircleError> {
        if photons == 0 {
            return Err(CircleError::NoPhoton);
        }
        let vertices = chords
            .checked_mul(2)
            .and_then(|n| n.checked_add(photons))
            .filter(|&n| n <= isize::MAX as usize / size_of::<(usize, usize)>())
            .ok_or(CircleError::Size)?;
        Ok(Self { photons, vertices })
    }

    /// Check the submitted tables in their original numbering, including the
    /// caller's dimensions, photon zero and every successive arrow.
    pub fn accepts(self, g: &Graph) -> bool {
        let n = self.vertices;
        g.vertices() == n
            && g.incoming.is_empty()
            && g.next.iter().copied().eq((1..n).chain([0]))
            && g.photon.first() == Some(&n)
            && g.photon.iter().filter(|&&m| m >= n).count() == self.photons
            && g.check().is_ok()
    }

    /// Visit one canonical graph per class. This includes odd circles.
    pub fn visit(self, mut emit: impl FnMut(&Graph)) {
        let _: ControlFlow<()> = self.try_visit(|graph| {
            emit(graph);
            ControlFlow::Continue(())
        });
    }

    /// As [`Self::visit`], stopping immediately if the visitor breaks.
    /// The graph, ordered free positions and undo stack take linear space.
    pub fn try_visit<B>(self, mut emit: impl FnMut(&Graph) -> ControlFlow<B>) -> ControlFlow<B> {
        let n = self.vertices;
        let mut graph = Graph {
            incoming: Vec::new(),
            next: (1..n).chain([0]).collect(),
            photon: vec![0; n],
        };
        graph.photon[0] = n;
        let mut free: Vec<_> = (1..n).collect();
        let mut stack = Vec::with_capacity(n - 1);
        let mut choice = 0;
        loop {
            while !free.is_empty() {
                // Undo the Lean insertions from the outside in. Assign the
                // highest remaining name first. With no names left, the last
                // free vertex must be paired with one of its predecessors.
                let target = if stack.len() < self.photons - 1 {
                    n + self.photons - 1 - stack.len()
                } else {
                    free.pop().unwrap()
                };
                let v = free.remove(choice);
                graph.photon[v] = target;
                if target < n {
                    graph.photon[target] = v;
                }
                stack.push((choice, v));
                choice = 0;
            }
            emit(&graph)?;

            // Restore the exact free list at each parent. Only the positions
            // before a removed chord tip are choices for its partner.
            loop {
                let Some((index, v)) = stack.pop() else {
                    return ControlFlow::Continue(());
                };
                free.insert(index, v);
                let more = index + 1 < free.len();
                let target = graph.photon[v];
                if target < n {
                    free.push(target);
                }
                if more {
                    choice = index + 1;
                    break;
                }
            }
        }
    }
}

/// How two chords meet the circle after all external contacts are erased.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Skeleton {
    /// The endpoints alternate in arrow order (`abab`).
    Alternating,
    /// Each pair is cyclically adjacent (`aabb` or `abba`).
    Adjacent,
}

/// Read a two-chord skeleton in any numbering. Returns `None` for a valid
/// graph outside the named, single-circle, two-chord sector.
///
/// # Errors
/// Returns [`GraphError`] if the table is malformed or disconnected.
pub fn skeleton(graph: &Graph) -> Result<Option<Skeleton>, GraphError> {
    graph.check()?;
    let n = graph.vertices();
    if !graph.incoming.is_empty() || n <= 4 {
        return Ok(None);
    }
    let mut tips = [0; 4];
    let mut count = 0;
    let mut v = 0;
    for step in 0..n {
        if step != 0 && v == 0 {
            return Ok(None); // A second cycle remains.
        }
        if graph.photon[v] < n {
            if count == tips.len() {
                return Ok(None);
            }
            tips[count] = v;
            count += 1;
        }
        v = graph.next[v];
    }
    Ok((count == 4).then(|| {
        if graph.photon[tips[0]] == tips[2] {
            Skeleton::Alternating
        } else {
            Skeleton::Adjacent
        }
    }))
}
