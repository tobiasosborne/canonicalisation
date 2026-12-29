//! One gluing, three readings. Run with no arguments, or export any
//! small closed quartic word and its ordered cut for independent replay.

use canonicalisation::glued::Gluing;
use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let [command, input, proof, cut, word @ ..] = &args[..] {
        if command == "export" {
            let mates = word
                .iter()
                .map(|s| s.parse())
                .collect::<Result<Vec<_>, _>>()?;
            let gluing = Gluing::cut(&mates, cut.parse()?)?;
            let mut problem = Vec::new();
            gluing.write(&mut problem)?;
            let mut claim = Vec::new();
            gluing.analyse()?.write_certificate(&mut claim)?;
            std::fs::write(input, problem)?;
            std::fs::write(proof, claim)?;
            return Ok(());
        }
    }
    if !args.is_empty() {
        return Err("usage: glued [export INPUT CLAIM LEFT_VERTICES MATE ...]".into());
    }
    let g = Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 3])?;
    let a = g.analyse()?;
    println!(
        "{} boundary matchings, {} placements of the cut",
        a.matchings(),
        a.placements()
    );
    println!(
        "scalar symmetry factor 1/{} marked, 1/{} unmarked",
        a.marked_order(),
        a.topology().flag_order()
    );
    println!(
        "alternating slots {:+}, alternating left alone {}",
        a.alternating(),
        a.marked_mixed()
    );
    println!(
        "alternating vertex exchange {:+} marked, {} unmarked",
        a.marked_exchange(),
        a.exchange()
    );
    for (&mask, c) in a.masks().iter().zip(a.coordinates()) {
        println!(
            "curvature {}/{} times {:?}",
            c.numerator,
            c.denominator,
            a.topology().monomial(mask).unwrap()
        );
    }
    Ok(())
}
