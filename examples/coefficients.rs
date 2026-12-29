//! Three calculations, one certificate format. Pass an output directory to
//! save every equation list and forest for replay with canon-lines-check.

use canonicalisation::lines::{Phase, System};
use canonicalisation::pointed::Group;
use canonicalisation::{Generator, coset, quartic};
use std::error::Error;
use std::path::Path;

fn exhibit(name: &str, sys: &System, dir: Option<&Path>) -> Result<(), Box<dyn Error>> {
    let result = sys.solve()?;
    println!(
        "{name:<18} {:>3} variables  {:>3} equations  dimension {}",
        sys.variables(),
        sys.relations().len(),
        result.dimension()
    );
    if let Some(dir) = dir {
        std::fs::write(dir.join(format!("{name}.lines")), sys.encode())?;
        std::fs::write(
            dir.join(format!("{name}.forest")),
            result.certificate().encode(),
        )?;
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let dir = match args.as_slice() {
        [] => None,
        [dir] => Some(Path::new(dir)),
        _ => return Err("usage: coefficients [OUTPUT_DIRECTORY]".into()),
    };
    if let Some(dir) = dir {
        std::fs::create_dir_all(dir)?;
    }

    // An alternating pair. Swapping the two distinct labels gives a
    // negative sign. Swapping identical labels fixes the input and kills it.
    let swap = Generator {
        positions: vec![1, 0],
        labels: vec![0, 1],
        negative: true,
    };
    for (name, word) in [("alternating", [1, 0]), ("repeated", [0, 0])] {
        let c = coset::canonicalise(&word, 2, std::slice::from_ref(&swap), 100)?;
        exhibit(name, &c.coefficient_system(), dir)?;
    }

    // Two curvature tensors joined along all four slots.
    let (graph, _) = quartic::canonicalise(&[4, 5, 6, 7, 0, 1, 2, 3])?;
    exhibit("curvature", &graph.curvature_system(), dir)?;

    // The Klein four group, with and without the multiplier
    // α((a,b),(c,d)) = (-1)^(ad).
    let group = Group::new((0..4).map(|g| (0..4).map(|h| g ^ h).collect()).collect())?;
    for (name, twist) in [("untwisted", Phase::ZERO), ("projective", Phase::HALF)] {
        let phases = (0..16)
            .map(|i| {
                let (g, h) = (i / 4, i % 4);
                if g & 1 != 0 && h & 2 != 0 {
                    twist
                } else {
                    Phase::ZERO
                }
            })
            .collect();
        let algebra = group.projective(phases)?;
        let inertia = algebra.inertia()?;
        exhibit(name, inertia.system(), dir)?;
        for w in inertia.centre()?.obstructions() {
            println!(
                "  loop {} fails to commute with {} by {:?} turn",
                w.loop_arrow.degree, w.degree, w.phase
            );
        }
    }
    Ok(())
}
