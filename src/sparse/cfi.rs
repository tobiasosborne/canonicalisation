//! Compression of cubic Cai–Fürer–Immerman graphs.
//!
//! The four branch vertices of a subdivided tetrahedron have equal colour.
//! Each opposite pair of subdivision vertices also has equal colour. The
//! colours of different pairs, even in the same gate, need not agree.

mod gates;
mod gauge;

use super::{Graph, Labelling, ir};
use gates::Gates;
use gauge::Forest;

/// The vertices of the quotient are gates. For a multigraph, or if a
/// gate distinguishes its ports by colour, keep port vertices as well.
/// This preserves the action on parallel links and on the ends of loops.
struct Base {
    labelling: Labelling,
    expanded: bool,
}

impl Base {
    fn label(gates: &Gates, graph: &Graph) -> Option<Self> {
        let n = gates.len();
        let colours = |i: usize| graph.colours[gates.vertex[i]];
        let mut keys = Vec::new();
        let mut simple = true;
        for g in 0..n {
            let a = 10 * g;
            if (1..4).any(|i| colours(a + i) != colours(a)) {
                return None;
            }
            let mut neighbours = [0; 3];
            for i in 0..3 {
                let b = a + 4 + 2 * i;
                if colours(b) != colours(b + 1) {
                    return None;
                }
                let other = gates.mate[3 * g + i] / 3;
                simple &=
                    colours(a + 4) == colours(b) && other != g && !neighbours[..i].contains(&other);
                neighbours[i] = other;
            }
            keys.push((false, colours(a), colours(a + 4)));
        }
        let mut edges = Vec::new();
        if simple {
            for (p, &q) in gates.mate.iter().enumerate() {
                if p < q {
                    edges.push((p / 3, q / 3));
                }
            }
        } else {
            for (p, &q) in gates.mate.iter().enumerate() {
                keys[p / 3].2 = 0;
                keys.push((true, colours(10 * (p / 3) + 4 + 2 * (p % 3)), 0));
                edges.push((p / 3, n + p));
                if p < q {
                    edges.push((n + p, n + q));
                }
            }
        }
        let mut alphabet = keys.clone();
        alphabet.sort_unstable();
        alphabet.dedup();
        let colours = keys
            .iter()
            .map(|k| alphabet.binary_search(k).unwrap())
            .collect();
        let quotient = Graph::new(colours, &edges).ok()?;
        Some(Self {
            labelling: ir::solve(&quotient),
            expanded: !simple,
        })
    }

    fn ports(&self, gates: &Gates, image: &[usize], canonical: bool) -> Vec<usize> {
        let n = gates.len();
        let mut ports = vec![0; 3 * n];
        for g in 0..n {
            let mut row = [3 * g, 3 * g + 1, 3 * g + 2];
            if canonical {
                row.sort_unstable_by_key(|&p| {
                    if self.expanded {
                        image[n + p]
                    } else {
                        image[gates.mate[p] / 3]
                    }
                });
                for (i, p) in row.into_iter().enumerate() {
                    ports[p] = 3 * image[g] + i;
                }
            } else {
                for p in row {
                    ports[p] = if self.expanded {
                        image[n + p] - n
                    } else {
                        (3 * image[g]..3 * image[g] + 3)
                            .find(|&q| gates.mate[q] / 3 == image[gates.mate[p] / 3])
                            .unwrap()
                    };
                }
            }
        }
        ports
    }
}

pub(super) fn solve(graph: &Graph) -> Option<Labelling> {
    let gates = Gates::find(graph)?;
    let base = Base::label(&gates, graph)?;
    let forest = Forest::new(&gates);
    let ports = base.ports(&gates, &base.labelling.image, true);
    // Concentrate the invariant total twist on the first link.
    let turns = forest.solve(&gates, |p| {
        forest.odd && (ports[p] == 0 || ports[gates.mate[p]] == 0)
    });
    let slots = gates::transport(&ports, &turns);
    let mut order: Vec<_> = (0..slots.len()).collect();
    order.sort_unstable_by_key(|&slot| (graph.colours[gates.vertex[slot]], slots[slot]));
    let mut image = vec![0; graph.len()];
    for (label, slot) in order.into_iter().enumerate() {
        image[gates.vertex[slot]] = label;
    }

    let mut generators = Vec::new();
    for p in &base.labelling.generators {
        let ports = base.ports(&gates, p, false);
        let turns = forest.solve(&gates, |k| gates.crossed[ports[k]]);
        generators.push(gates.on_vertices(&gates::transport(&ports, &turns)));
    }
    forest.cycles(&gates, &mut generators);
    let mut order = base.labelling.order;
    for _ in &forest.chords {
        order *= 2;
    }
    Some(Labelling {
        image,
        generators,
        order,
    })
}
