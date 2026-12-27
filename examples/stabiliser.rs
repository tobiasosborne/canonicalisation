//! Run with `cargo run --example stabiliser`.

use canonicalisation::Generator;
use canonicalisation::analysis::{AnalysisError, analyse};

fn main() -> Result<(), AnalysisError> {
    let wiring = [0, 1, 2];
    let swaps = [[1, 0, 2], [0, 2, 1]];
    for (name, left_negative) in [("Scalar sunset", false), ("Antisymmetric left end", true)] {
        let generators: Vec<_> = swaps
            .iter()
            .map(|swap| Generator {
                negative: left_negative,
                positions: swap.to_vec(),
                labels: wiring.to_vec(),
            })
            .chain(swaps.iter().map(|swap| Generator {
                negative: false,
                positions: wiring.to_vec(),
                labels: swap.to_vec(),
            }))
            .collect();
        let result = analyse(&wiring, wiring.len(), &generators, 12)?;
        println!("{name}");
        println!("  Group order {}", result.group_order_decimal());
        println!("  Stabiliser order {}", result.stabiliser_order_decimal());
        println!("  Unsigned orbit size {}", result.unsigned_orbit_len());
        println!("  Canonical sign {:?}", result.canonicalisation().sign());
        if let Some(odd) = result.odd_stabiliser() {
            let image: Vec<_> = odd
                .positions
                .iter()
                .map(|&position| odd.labels[wiring[position]])
                .collect();
            assert_eq!(image, wiring);
            println!("  Odd fixer {odd:?}");
        }
    }
    Ok(())
}
