//! Stream topology certificates or construct all rational basis elements.
use canonicalisation::quartic::{reduce, visit};
use std::io::{BufWriter, Write, stdout};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let command = args
        .next()
        .ok_or("expected atlas N, export N, basis N or reduce FLAGS...")?;
    if command == "reduce" {
        let input = args.map(|arg| arg.parse()).collect::<Result<Vec<_>, _>>()?;
        let r = reduce(&input)?;
        println!(
            "mates {:?}\ntransport {:?}",
            r.topology.mates(),
            r.transport
        );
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
    if args.next().is_some() || !matches!(command.as_str(), "atlas" | "export" | "basis" | "scalar")
    {
        return Err("expected atlas N, export N, basis N, scalar N or reduce FLAGS...".into());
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
        let basis = g.curvature_basis();
        dimension += basis.dimension();
        if g.components() == 1 {
            connected_dimension += basis.dimension();
        }
        if command == "export" || command == "basis" {
            result = (|| -> std::io::Result<()> {
                write!(output, "{n}")?;
                for m in g.triangle() {
                    write!(output, " {m}")?;
                }
                write!(output, " {} {}", g.flag_order(), basis.dimension())?;
                if command == "basis" {
                    for element in basis.elements() {
                        let (x, a, b, half) = element.descriptor();
                        write!(output, " {x} {a} {b} {}", u8::from(half))?;
                    }
                }
                writeln!(output)
            })();
        }
    })?;
    result?;
    assert_eq!(labelled, (1..4 * n as u128).step_by(2).product());
    if command == "scalar" || command == "atlas" {
        writeln!(
            output,
            "degree {n}  scalar {count}  connected {connected}  labelled {labelled}"
        )?;
        if command == "atlas" {
            writeln!(
                output,
                "curvature {dimension}  connected {connected_dimension}"
            )?;
        }
    }
    output.flush()?;
    Ok(())
}
