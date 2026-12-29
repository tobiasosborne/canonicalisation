use super::{Graph, GraphError};
use crate::network::{Exchange, FactorKind, Network, Port, Wire};

/// Translate a connected graph to the general port action. Slots 0, 1, 2
/// are incoming fermion, outgoing fermion, photon. External labels are
/// consecutive blocks in that order. Vertex swaps are even, irrespective
/// of the physical sign of this particular contraction.
///
/// # Errors
/// Returns the same validation errors as [`Graph::check`].
pub fn to_network(graph: &Graph) -> Result<Network, GraphError> {
    graph.check()?;
    let n = graph.vertices();
    let f = graph.incoming.len();
    let mut wires = Vec::new();
    let mut external = 2 * f;
    for (label, &v) in graph.incoming.iter().enumerate() {
        wires.push(Wire::External {
            port: Port::new(v, 0),
            label,
        });
    }
    for (v, &target) in graph.next.iter().enumerate() {
        let port = Port::new(v, 1);
        wires.push(if target < n {
            Wire::Internal(port, Port::new(target, 0))
        } else {
            Wire::External {
                port,
                label: f + (target - n),
            }
        });
        let port = Port::new(v, 2);
        let target = graph.photon[v];
        if target >= n {
            external += 1;
            wires.push(Wire::External {
                port,
                label: 2 * f + (target - n),
            });
        } else if v < target {
            wires.push(Wire::Internal(port, Port::new(target, 2)));
        }
    }
    let kind = FactorKind {
        name: "QED".into(),
        arity: 3,
        slot_generators: Vec::new(),
        exchange: Exchange::Exchangeable { negative: false },
    };
    Ok(Network::new(vec![kind], &vec!["QED"; n], external, &wires)
        .expect("validated QED incidences give one wire per port and label"))
}
