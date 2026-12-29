//! Two symmetric or alternating matrices, then a quartic product.
//! Run with `cargo run --locked --example wick`.

use canonicalisation::network::{
    Exchange, SlotGenerator,
    open::{OpenError, OpenKind, PortType},
};
use canonicalisation::wick::assemble;

fn kind(n: usize, negative: bool) -> OpenKind {
    OpenKind {
        name: "A".into(),
        slots: vec![PortType::self_dual("V"); n],
        slot_generators: (1..n)
            .map(|j| {
                let mut pushforward: Vec<_> = (0..n).collect();
                pushforward.swap(j - 1, j);
                SlotGenerator {
                    pushforward,
                    negative,
                }
            })
            .collect(),
        exchange: Exchange::Exchangeable { negative: false },
    }
}

fn matrices(negative: bool) -> Result<(), OpenError> {
    let product = assemble(&[kind(2, negative)], &["A", "A"], 0, 100_000)?;
    let root = product.root();
    println!(
        "{} matrices, {} pairings, {} classes",
        if negative { "Alternating" } else { "Symmetric" },
        root.labelled(),
        root.classes().len()
    );
    for diagram in root.classes() {
        let cut = &diagram.cuts()[0];
        let pattern = if cut.pairs.is_empty() {
            "two traces"
        } else {
            "two cross-wires"
        };
        println!(
            "  {pattern}, labelled {}, marked group {}, full group {}, vanishes {}",
            diagram.labelled(),
            cut.stabiliser,
            diagram.piece().symmetry().order(),
            diagram.vanishes()
        );
    }
    Ok(())
}

fn main() -> Result<(), OpenError> {
    matrices(false)?;
    matrices(true)?;
    let product = assemble(&[kind(4, false)], &["A"; 4], 0, 100_000)?;
    let root = product.root();
    println!(
        "Four quartic vertices, {} pairings, {} classes in {} shared stages",
        root.labelled(),
        root.classes().len(),
        product.stages().len()
    );
    let cuts: usize = root.classes().iter().map(|d| d.cuts().len()).sum();
    println!(
        "  {cuts} marked classes, {} placements per unmarked diagram",
        root.placements()
    );
    Ok(())
}
