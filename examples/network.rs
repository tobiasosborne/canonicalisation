use std::error::Error;
use std::io;

use canonicalisation::analysis::analyse;
use canonicalisation::network::{Exchange, FactorKind, Network, Port, SlotGenerator, Wire};
use canonicalisation::protocol::write_action;

fn main() -> Result<(), Box<dyn Error>> {
    let vertex = FactorKind {
        name: "phi4".into(),
        arity: 4,
        slot_generators: [[1, 0, 2, 3], [0, 2, 1, 3], [0, 1, 3, 2]]
            .into_iter()
            .map(|pushforward| SlotGenerator {
                pushforward: pushforward.to_vec(),
                negative: false,
            })
            .collect(),
        exchange: Exchange::Exchangeable { negative: false },
    };

    let network = Network::new(
        vec![vertex],
        &["phi4", "phi4"],
        2,
        &[
            Wire::External {
                port: Port::new(0, 0),
                label: 1,
            },
            Wire::External {
                port: Port::new(1, 2),
                label: 0,
            },
            Wire::Internal(Port::new(0, 1), Port::new(1, 3)),
            Wire::Internal(Port::new(0, 2), Port::new(1, 0)),
            Wire::Internal(Port::new(0, 3), Port::new(1, 1)),
        ],
    )?;

    let action = network.compile();
    if std::env::args_os().nth(1).as_deref() == Some("--action".as_ref()) {
        write_action(
            &mut io::stdout().lock(),
            &action.word,
            action.label_count,
            &action.generators,
        )?;
        return Ok(());
    }
    let analysis = analyse(&action.word, action.label_count, &action.generators, 192)?;
    let result = analysis.canonicalisation();
    println!("Scalar sunset");
    println!("  mate word       {:?}", result.word());
    println!("  sign            {:?}", result.sign());
    println!("  signed states   {}", result.signed_orbit_len());
    println!(
        "  automorphisms   {} / {} = {}",
        analysis.group_order_decimal(),
        analysis.unsigned_orbit_len(),
        analysis.stabiliser_order_decimal(),
    );
    println!("  transport       {:?}", result.transporter());
    Ok(())
}
