use std::error::Error;
use std::num::NonZeroUsize;
use std::time::Instant;

use canonicalisation::quartic_counts::{Vertex, counts_with_threads};

const USAGE: &str = "usage: cargo run --release --example quartic_counts -- \
[KIND MAX_DEGREE [THREADS]]
KIND is scalar, tadpole-free, riemann, weyl or five multiplicities such as
0,0,1,0,0 for the slot representations 4, 31, 22, 211, 1111. Append :loopless
to the multiplicities to forbid edges within a vertex.";

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [] => tour(),
        [kind, degree] => csv(kind, degree.parse()?, NonZeroUsize::MIN),
        [kind, degree, threads] => csv(kind, degree.parse()?, threads.parse()?),
        _ => Err(USAGE.into()),
    }
}

/// Prints one row for each number of vertices.
fn csv(kind: &str, max_degree: usize, threads: NonZeroUsize) -> Result<(), Box<dyn Error>> {
    let counts = counts_with_threads(&vertex(kind)?, max_degree, threads)?;
    println!("vertices,all,connected");
    for (n, (all, connected)) in counts.all().iter().zip(counts.connected()).enumerate() {
        println!("{n},{all},{connected}");
    }
    Ok(())
}

fn vertex(kind: &str) -> Result<Vertex, Box<dyn Error>> {
    Ok(match kind {
        "scalar" => Vertex::SCALAR,
        "tadpole-free" => Vertex::SCALAR.without_loops(),
        "riemann" => Vertex::RIEMANN,
        "weyl" => Vertex::WEYL,
        _ => {
            let (list, loops) = match kind.strip_suffix(":loopless") {
                Some(list) => (list, false),
                None => (kind, true),
            };
            let entries: Vec<u32> = list
                .split(',')
                .map(str::parse)
                .collect::<Result<_, _>>()
                .map_err(|_| USAGE)?;
            let vertex = Vertex::from_multiplicities(entries.try_into().map_err(|_| USAGE)?);
            if loops {
                vertex
            } else {
                vertex.without_loops()
            }
        }
    })
}

/// Shows the first few counts and those at degree one hundred.
fn tour() -> Result<(), Box<dyn Error>> {
    let threads = std::thread::available_parallelism()?.min(NonZeroUsize::new(3).expect("three"));
    for (title, vertex) in [
        ("Quartic vacuum diagrams", Vertex::SCALAR),
        (
            "Metric contractions of the curvature tensor",
            Vertex::RIEMANN,
        ),
    ] {
        let start = Instant::now();
        let counts = counts_with_threads(&vertex, 100, threads)?;
        let elapsed = start.elapsed();
        println!("{title}");
        println!("{:>8}  {:>15}  {:>15}", "vertices", "all", "connected");
        for n in 1..=12 {
            let (all, connected) = (&counts.all()[n], &counts.connected()[n]);
            println!("{n:>8}  {all:>15}  {connected:>15}");
        }
        println!("At 100 vertices, all:");
        println!("  {}", counts.all()[100]);
        println!("Connected:");
        println!("  {}", counts.connected()[100]);
        println!(
            "Degrees 0 to 100 took {elapsed:.2?} with {} primes on {threads} threads.\n",
            counts.prime_count()
        );
    }
    Ok(())
}
