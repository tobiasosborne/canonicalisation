//! Solve a scalar phase system and print its replayable certificate.

use canonicalisation::lines::System;
use std::error::Error;

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (path, limit) = match args.as_slice() {
        [path] => (path, 1_000_000),
        [path, limit] => (path, limit.parse()?),
        _ => return Err("usage: canon-lines SYSTEM [MAX_VARIABLES]".into()),
    };
    let system = System::parse(&std::fs::read_to_string(path)?, limit)?;
    let result = system.solve()?;
    print!("{}", result.certificate().encode());
    Ok(())
}
