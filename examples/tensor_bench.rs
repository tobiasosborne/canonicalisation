//! Time canonical forms and certificates for tensor-v1 files, as CSV.
//!
//! `cargo run --release --example tensor_bench -- FILES`. The files come from
//! `benches/tensor_sympy.py write`. Reading and `Space::new` are not timed.

use canonicalisation::tensor::{Method, Space, TensorError, parse_document};
use std::error::Error;
use std::hint::black_box;
use std::path::Path;
use std::time::{Duration, Instant};

const SAMPLES: usize = 5;
const BATCH: Duration = Duration::from_millis(2);
const NODES: usize = 200_000;

/// Print the mean time of a few batches, or the time of one failed call. The
/// first call sets the number of calls so that a batch takes about `BATCH`. It
/// can be the slowest one, and then the batches are shorter.
fn measure<T>(
    label: &str,
    mut call: impl FnMut() -> Result<T, TensorError>,
    nodes: impl Fn(&T) -> String,
) {
    let start = Instant::now();
    let first = call();
    let once = start.elapsed().max(Duration::from_nanos(1));
    let outcome = match first {
        Ok(result) => nodes(&result),
        Err(error) => {
            println!("{label},0,1,{},{error}", once.as_nanos());
            return;
        }
    };
    let calls = (BATCH.as_nanos() / once.as_nanos() + 1).min(1 << 16);
    for sample in 0..SAMPLES {
        let start = Instant::now();
        for _ in 0..calls {
            let _ = black_box(call());
        }
        let mean = start.elapsed().as_nanos() / calls;
        println!("{label},{sample},{calls},{mean},{outcome}");
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    println!("case,input,call,sample,calls,mean_ns,outcome");
    for path in std::env::args().skip(1) {
        let document = parse_document(&std::fs::read_to_string(&path)?)?;
        let space = Space::new(document.declarations)?;
        let monomial = document.monomial;
        let stem = Path::new(&path)
            .file_stem()
            .ok_or("a file name is missing")?;
        let name = stem.to_string_lossy().replacen('.', ",", 1);
        measure(
            &format!("{name},canonicalise"),
            || space.canonicalise(black_box(&monomial), NODES),
            |result| {
                let method = match result.method() {
                    Method::Slots => "slots",
                    Method::Blocks => "blocks",
                    Method::Cosets => "cosets",
                };
                format!("{method} {}", result.visited())
            },
        );
        measure(
            &format!("{name},certify"),
            || space.certify(black_box(&monomial), NODES),
            |_| "certificate".to_string(),
        );
    }
    Ok(())
}
