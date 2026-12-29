//! Stream topology certificates or construct all rational basis elements.
use canonicalisation::quartic::{reduce, visit};
use std::io::{BufWriter, Write, stdout};

const USAGE: &str = "expected atlas|character|export|basis|monomials|ordinary-basis|scalar N \
    or ordinary|ordinary-reduce|reduce FLAGS...";

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let command = args.next().ok_or(USAGE)?;
    if matches!(command.as_str(), "reduce" | "ordinary" | "ordinary-reduce") {
        let input = args.map(|arg| arg.parse()).collect::<Result<Vec<_>, _>>()?;
        let r = reduce(&input)?;
        let ordinary = match command.as_str() {
            "ordinary" => {
                let (basis, coords) = r.monomials()?;
                Some((basis.masks().to_vec(), coords))
            }
            "ordinary-reduce" if r.coordinates.iter().any(|&v| v != 0) => Some(r.ordinary()?),
            _ => None,
        };
        println!(
            "mates {:?}\ntransport {:?}",
            r.topology.mates(),
            r.transport
        );
        if r.coordinates.iter().all(|&x| x == 0) {
            println!("zero");
            return Ok(());
        }
        if let Some((masks, coords)) = ordinary {
            for (mask, c) in masks.into_iter().zip(coords) {
                if c.numerator != 0 {
                    println!(
                        "{}/{} * {:?}",
                        c.numerator,
                        c.denominator,
                        r.topology.monomial(mask).unwrap()
                    );
                }
            }
            return Ok(());
        }
        for (element, value) in r.basis.elements().iter().zip(r.coordinates) {
            if value != 0 {
                println!(
                    "{value} * {:?} = {value} * {:?}",
                    element.descriptor(),
                    element.expand()
                );
            }
        }
        return Ok(());
    }
    let n: usize = args.next().ok_or("expected degree")?.parse()?;
    if args.next().is_some()
        || !matches!(
            command.as_str(),
            "atlas" | "export" | "basis" | "scalar" | "monomials" | "ordinary-basis" | "character"
        )
    {
        return Err(USAGE.into());
    }
    if command == "monomials" && n > canonicalisation::quartic::MAX_MONOMIAL_DEGREE {
        return Err(canonicalisation::quartic::MonomialError::Degree(n).into());
    }
    let mut output = BufWriter::new(stdout().lock());
    let mut result = Ok(());
    let mut count = 0usize;
    let mut connected = 0usize;
    let mut labelled = 0;
    let mut dimension = 0usize;
    let mut connected_dimension = 0usize;
    visit(n, |g| {
        if result.is_err() {
            return;
        }
        count += 1;
        connected += usize::from(g.components() == 1);
        labelled += g.orbit_size();
        if command == "scalar" {
            return;
        }
        let basis = matches!(
            command.as_str(),
            "atlas" | "basis" | "monomials" | "ordinary-basis"
        )
        .then(|| g.curvature_basis());
        let d = basis
            .as_ref()
            .map_or_else(|| g.curvature_dimension(), |b| b.dimension());
        dimension += d;
        if g.components() == 1 {
            connected_dimension += d;
        }
        if matches!(
            command.as_str(),
            "export" | "basis" | "monomials" | "ordinary-basis"
        ) {
            result = (|| -> std::io::Result<()> {
                write!(output, "{n}")?;
                for m in g.triangle() {
                    write!(output, " {m}")?;
                }
                write!(output, " {} {d}", g.flag_order())?;
                if command == "basis" {
                    for element in basis.as_ref().expect("explicit mode").elements() {
                        let (x, a, b, half) = element.descriptor();
                        write!(output, " {x} {a} {b} {}", u8::from(half))?;
                    }
                } else if command == "ordinary-basis" {
                    for mask in basis.as_ref().expect("explicit mode").ordinary_masks() {
                        write!(output, " {mask}")?;
                    }
                } else if command == "monomials" {
                    let ordinary = basis
                        .as_ref()
                        .expect("explicit mode")
                        .monomial_basis()
                        .map_err(std::io::Error::other)?;
                    for mask in ordinary.masks() {
                        write!(output, " {mask}")?;
                    }
                }
                writeln!(output)
            })();
        }
    })?;
    result?;
    assert_eq!(labelled, (1..4 * n as u128).step_by(2).product());
    if matches!(command.as_str(), "scalar" | "character" | "atlas") {
        writeln!(
            output,
            "degree {n}  scalar {count}  connected {connected}  labelled {labelled}"
        )?;
        if command != "scalar" {
            writeln!(
                output,
                "curvature {dimension}  connected {connected_dimension}"
            )?;
        }
    }
    output.flush()?;
    Ok(())
}
