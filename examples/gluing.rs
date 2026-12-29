//! Classifies the gluings of two open tensor pieces.
//!
//! With a directory argument, writes the word action of every piece and class
//! as `<directory>/<name>.action`, for checking by a coset solver. The action of
//! a piece permutes its legs. `<name>-pinned.action` keeps them fixed.
//! Each `<case>.glue` and `<case>.classes` pair replays with canon-gluing-check.

use std::error::Error;
use std::fs::File;
use std::io::{self, BufWriter, Write};
use std::path::{Path, PathBuf};

use canonicalisation::network::boundary::{BoundaryGroup, BoundarySign};
use canonicalisation::network::glue::{Legs, compile_gluing, replay};
use canonicalisation::network::open::{Boundary, OpenError, OpenKind, OpenNetwork, PortType};
use canonicalisation::network::{CompiledNetwork, Exchange, Port, SlotGenerator, Wire};
use canonicalisation::order::Order;
use canonicalisation::protocol::write_action;

const BUDGET: usize = 100_000;

/// Prints one row for a piece or a class.
fn row(name: &str, group: &BoundaryGroup, gluings: Option<&Order>) {
    let sign = match group.sign() {
        BoundarySign::Trivial => "trivial",
        BoundarySign::Alternating(_) => "alternating",
        BoundarySign::Vanishing(_) => "vanishing",
    };
    println!(
        "{name:<13} {:>7} {:>7} {:>7}  {sign:<11} {:>8}",
        group.order().to_string(),
        group.kernel_order().to_string(),
        group.image_order().to_string(),
        gluings.map_or("-".into(), Order::to_string),
    );
}

/// Writes an action if there is a directory.
fn export(directory: Option<&Path>, name: &str, action: &CompiledNetwork) -> io::Result<()> {
    let Some(directory) = directory else {
        return Ok(());
    };
    let file = File::create(directory.join(format!("{name}.action")))?;
    write_action(
        &mut BufWriter::new(file),
        &action.word,
        action.label_count,
        &action.generators,
    )
}

/// A tensor with interchangeable slots. The sign belongs to each slot swap.
fn tensor(name: &str, slots: usize, negative: bool) -> OpenKind {
    let swap = |slot| {
        let mut pushforward: Vec<_> = (0..slots).collect();
        pushforward.swap(slot, slot + 1);
        SlotGenerator {
            pushforward,
            negative,
        }
    };
    OpenKind {
        name: name.into(),
        slots: vec![PortType::self_dual("index"); slots],
        slot_generators: (1..slots).map(|slot| swap(slot - 1)).collect(),
        exchange: Exchange::Exchangeable { negative: false },
    }
}

/// A product of tensors with every slot on the boundary.
fn product(kinds: &[OpenKind], factors: &[&str]) -> Result<OpenNetwork, OpenError> {
    let mut wires = Vec::new();
    for (factor, name) in factors.iter().enumerate() {
        let kind = kinds.iter().find(|kind| kind.name == *name);
        for slot in 0..kind.map_or(0, |kind| kind.slots.len()) {
            wires.push(Wire::External {
                port: Port::new(factor, slot),
                label: wires.len(),
            });
        }
    }
    OpenNetwork::new(kinds.to_vec(), factors, wires.len(), &wires)
}

fn main() -> Result<(), Box<dyn Error>> {
    let directory = std::env::args_os().nth(1).map(PathBuf::from);
    let directory = directory.as_deref();
    println!(
        "{:<13} {:>7} {:>7} {:>7}  {:<11} {:>8}",
        "", "order", "kernel", "image", "sign", "gluings"
    );

    let kinds = [
        tensor("c", 0, false),
        tensor("F", 2, true),
        tensor("S", 2, false),
        tensor("e", 3, true),
        OpenKind {
            slot_generators: vec![SlotGenerator {
                pushforward: vec![0],
                negative: true,
            }],
            ..tensor("z", 1, false)
        },
        OpenKind {
            slots: vec![PortType::upper("vector")],
            exchange: Exchange::Exchangeable { negative: true },
            ..tensor("u", 1, false)
        },
        OpenKind {
            slots: vec![PortType::lower("vector")],
            ..tensor("d", 1, false)
        },
    ];
    let cases = [
        (
            "mixed",
            &["u", "u", "d"][..],
            &["d", "d", "u"][..],
            Legs::Exactly(2),
        ),
        ("nullary", &["c", "c", "c"], &["c", "c"], Legs::All),
        ("shared", &["z"], &["z"], Legs::All),
        ("forms", ["F"; 4].as_slice(), ["S"; 4].as_slice(), Legs::All),
        (
            "scalars",
            &["c", "c", "c", "e"],
            &["F", "S"],
            Legs::Exactly(2),
        ),
    ];
    for (case, left, right, legs) in cases {
        let mut pieces = Vec::new();
        for (side, factors) in [("left", left), ("right", right)] {
            let name = format!("{case}-{side}");
            let network = product(&kinds, factors)?;
            let analysis = network.analyse(Boundary::Free, BUDGET)?;
            row(&name, analysis.symmetry(), None);
            export(directory, &name, &network.compile(Boundary::Free))?;
            let pinned = network.compile(Boundary::Pinned);
            export(directory, &format!("{name}-pinned"), &pinned)?;
            pieces.push(analysis.piece());
        }
        let certificate = replay::certify(&pieces[0], &pieces[1], legs, BUDGET)?;
        if let Some(dir) = directory {
            let pairs = match legs {
                Legs::All => pieces[0].network().shape().legs,
                Legs::Exactly(n) => n,
            };
            let mut input = BufWriter::new(File::create(dir.join(format!("{case}.glue")))?);
            replay::write_interface(&mut input, &pieces[0], &pieces[1], pairs)?;
            input.flush()?;
            let mut proof = BufWriter::new(File::create(dir.join(format!("{case}.classes")))?);
            certificate.write(&mut proof)?;
            proof.flush()?;
        }
        let classes = certificate.classes();
        for (index, class) in classes.classes().iter().enumerate() {
            let name = format!("{case}-{index}");
            row(&name, class.piece().symmetry(), Some(class.orbit_len()));
            let action = compile_gluing(&pieces[0], &pieces[1], class.pairs())?;
            export(directory, &name, &action)?;
        }
        println!("{case:<50} {:>8}", classes.total().to_string());
    }
    Ok(())
}
