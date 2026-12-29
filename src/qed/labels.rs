//! Expand a rooted core by permuting the unpinned labels and subdividing
//! fermion gaps in increasing photon label order. Erasure in reverse order
//! is deterministic, even for consecutive insertions into the same gap.

use super::{Cycles, Diagram, Filter, Process, Size, generate::Core};
use std::ops::ControlFlow;

pub(super) struct Expansion {
    size: Size,
    sinks: Vec<usize>,
    gap: Vec<usize>,
}

impl Expansion {
    pub fn new(process: Process, size: Size) -> Self {
        Self {
            size,
            sinks: (size.n..size.n + process.pairs).collect(),
            gap: vec![0; size.n - size.core],
        }
    }

    pub fn visit<B>(
        &mut self,
        mut core: Core<'_>,
        filter: Filter,
        emit: &mut impl FnMut(Diagram<'_>) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        let root = usize::from(!core.ends.is_empty());
        let mut source_sign = core.cycles.len() % 2 != 0;
        loop {
            let mut negative = source_sign;
            loop {
                for (&v, &target) in core.ends.iter().zip(&self.sinks) {
                    core.graph.next[v] = target;
                }
                self.insertions(&mut core, filter, negative, emit)?;
                if !advance(&mut self.sinks, &mut negative) {
                    break;
                }
            }
            if !advance(&mut core.graph.incoming[root..], &mut source_sign) {
                break;
            }
        }
        // Prefix backtracking in the core search assumes identity sink order.
        for (&v, &target) in core.ends.iter().zip(&self.sinks) {
            core.graph.next[v] = target;
        }
        ControlFlow::Continue(())
    }

    fn insertions<B>(
        &mut self,
        core: &mut Core<'_>,
        filter: Filter,
        negative: bool,
        emit: &mut impl FnMut(Diagram<'_>) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        let n = self.size.n;
        let f = core.ends.len();
        let mut depth = 0;
        let mut tips = 0;
        let mut odd = core.cycles.iter().filter(|&&k| k % 2 != 0).count();
        let g = &mut core.graph;
        loop {
            let v = self.size.core + depth;
            if v == n {
                emit(Diagram {
                    graph: g,
                    cycles: core.cycles,
                    one_pi: core.one_pi && tips == 0,
                    negative,
                    order: core.order,
                })?;
            } else if self.gap[depth] < f + v {
                // A gap is named by its source: an external incoming port or
                // the outgoing fermion port of an already existing vertex.
                let i = self.gap[depth];
                self.gap[depth] += 1;
                let (port, strand) = if i < f {
                    (&mut g.incoming[i], None)
                } else {
                    (&mut g.next[i - f], core.strand[i - f])
                };
                let tip = i < f || *port >= n;
                if tip && filter.one_pi {
                    continue;
                }
                let mut after = odd;
                if let Some(c) = strand {
                    if core.cycles[c] % 2 == 0 {
                        after += 1;
                    } else {
                        after -= 1;
                    }
                }
                if filter.cycles == Cycles::Even && after > n - v - 1 {
                    continue;
                }
                let target = std::mem::replace(port, v);
                g.next[v] = target;
                g.photon[v] = n + self.size.pinned + depth;
                core.strand[v] = strand;
                if let Some(c) = strand {
                    core.cycles[c] += 1;
                }
                odd = after;
                tips += usize::from(tip);
                depth += 1;
                continue;
            } else {
                self.gap[depth] = 0;
            }

            if depth == 0 {
                return ControlFlow::Continue(());
            }
            depth -= 1;
            let v = v - 1;
            let i = self.gap[depth] - 1;
            let target = g.next[v];
            if i < f {
                g.incoming[i] = target;
            } else {
                g.next[i - f] = target;
            }
            tips -= usize::from(i < f || target >= n);
            if let Some(c) = core.strand[v] {
                core.cycles[c] -= 1;
                if core.cycles[c] % 2 == 0 {
                    odd -= 1;
                } else {
                    odd += 1;
                }
            }
        }
    }
}

// Lexicographic successor. One exchange and a reversal change the parity
// by 1 + floor(suffix_length/2). Restore increasing order on exhaustion.
fn advance(values: &mut [usize], negative: &mut bool) -> bool {
    let Some(i) = values.windows(2).rposition(|w| w[0] < w[1]) else {
        values.reverse();
        return false;
    };
    let j = values.iter().rposition(|&x| x > values[i]).unwrap();
    values.swap(i, j);
    let tail = &mut values[i + 1..];
    tail.reverse();
    *negative ^= (tail.len() / 2) % 2 == 0;
    true
}
