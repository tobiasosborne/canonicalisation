//! Emit an exact paired-wiring certificate for replay by `canon-check`.

use canonicalisation::paired::canonicalise;
use canonicalisation::protocol::{parse_wiring, write_paired_proof};
use std::io::{self, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::{env, fs};

fn run() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let (Some(input), None) = (args.next(), args.next()) else {
        return Err("usage: canon-paired <input.wiring>".into());
    };
    let path = PathBuf::from(input);
    let source = fs::read_to_string(&path)
        .map_err(|error| format!("cannot read {}: {error}", path.display()))?;
    let result = canonicalise(&parse_wiring(&source)?).map_err(|error| error.to_string())?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    write_paired_proof(&mut out, &result)
        .and_then(|()| out.flush())
        .map_err(|error| format!("cannot write certificate: {error}"))
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("canon-paired: {error}");
            ExitCode::FAILURE
        }
    }
}
