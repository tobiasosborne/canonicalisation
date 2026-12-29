//! Generate one base certificate and display the compressed result.

use canonicalisation::coset;
use canonicalisation::power::Power;
use canonicalisation::protocol::parse_action;
use std::error::Error;
use std::fs;
use std::io::{self, Write};

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [path, count, exchange] = args.as_slice() else {
        return Err("usage: power <base.action> <copies> <+|->".into());
    };
    let n: usize = count.parse()?;
    let negative = match exchange.as_str() {
        "+" => false,
        "-" => true,
        _ => return Err("expected + or -".into()),
    };
    let action = parse_action(&fs::read_to_string(path)?)?;
    let proof = coset::certify(
        &action.word,
        action.label_count,
        &action.generators,
        100_000,
    )?;
    let power = Power::new(&proof, n, negative);
    let mut output = io::BufWriter::new(io::stdout().lock());
    coset::write_certificate(&mut output, &proof)?;
    output.flush()?;
    eprintln!(
        "{:?} {} copies of {:?} (group {}, stabiliser {})",
        power.sign(),
        n,
        power.representative().1,
        power.group_order(),
        power.stabiliser_order()
    );
    Ok(())
}
