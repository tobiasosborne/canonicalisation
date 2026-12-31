//! Emit rooted tables and their optional two-chord bit for independent replay.
use canonicalisation::qed::chords::{Circles, Skeleton, skeleton};
use std::io::{self, Write};
use std::ops::ControlFlow;

const USAGE: &str = "usage: qed_chords PHOTONS CHORDS";

fn table(out: &mut impl Write, values: &[usize]) -> io::Result<()> {
    write!(out, "|")?;
    for (i, value) in values.iter().enumerate() {
        if i != 0 {
            write!(out, " ")?;
        }
        write!(out, "{value}")?;
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let photons = args.next().ok_or(USAGE)?.parse()?;
    let chords = args.next().ok_or(USAGE)?.parse()?;
    if args.next().is_some() {
        return Err(USAGE.into());
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    let status = Circles::new(photons, chords)?.try_visit(|g| {
        let bit = match skeleton(g).expect("invalid generated graph") {
            Some(Skeleton::Alternating) => "1",
            Some(Skeleton::Adjacent) => "0",
            None => "",
        };
        match table(&mut out, &g.next)
            .and_then(|()| table(&mut out, &g.photon))
            .and_then(|()| writeln!(out, "|{bit}"))
        {
            Ok(()) => ControlFlow::Continue(()),
            Err(error) => ControlFlow::Break(error),
        }
    });
    if let ControlFlow::Break(error) = status {
        return Err(error.into());
    }
    out.flush()?;
    Ok(())
}
