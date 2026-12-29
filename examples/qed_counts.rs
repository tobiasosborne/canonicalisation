use std::error::Error;
use std::num::NonZeroUsize;
use std::time::Instant;

use canonicalisation::qed_counts::{
    Boundary, LoopRule, Parity, counts, counts_by_closed_loops_with_threads, counts_with_threads,
};

const USAGE: &str = "usage: cargo run --release --example qed_counts -- \
[parity|loops FERMION_LINES PHOTONS all|furry MAX_LOOPS [THREADS]]
`parity` separates even and odd numbers of closed fermion loops, `loops` gives
one row for each number of closed fermion loops.";

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let (&[mode, lines, photons, rule, max_loops], rest) = match args.split_first_chunk::<5>() {
        None if args.is_empty() => return tour(),
        None => return Err(USAGE.into()),
        Some(parts) => parts,
    };
    let boundary = Boundary {
        fermion_lines: lines.parse()?,
        photons: photons.parse()?,
    };
    let rule = match rule {
        "all" => LoopRule::All,
        "furry" => LoopRule::Furry,
        _ => return Err(USAGE.into()),
    };
    let max_loops = max_loops.parse()?;
    let threads = match rest {
        [] => NonZeroUsize::MIN,
        [threads] => threads.parse()?,
        _ => return Err(USAGE.into()),
    };
    match mode {
        "parity" => {
            let table = counts_with_threads(boundary, rule, max_loops, threads)?;
            println!("loops,vertices,connected_even,connected_odd,proper_even,proper_odd");
            for (loops, (connected, proper)) in
                table.connected().iter().zip(table.proper()).enumerate()
            {
                println!(
                    "{loops},{},{},{},{},{}",
                    vertices(boundary, loops),
                    connected.even,
                    connected.odd,
                    proper.even,
                    proper.odd
                );
            }
        }
        "loops" => {
            let table = counts_by_closed_loops_with_threads(boundary, rule, max_loops, threads)?;
            println!("loops,vertices,closed_loops,connected,proper");
            for (loops, (connected, proper)) in
                table.connected().iter().zip(table.proper()).enumerate()
            {
                for (closed, (connected, proper)) in connected.iter().zip(proper).enumerate() {
                    let vertices = vertices(boundary, loops);
                    println!("{loops},{vertices},{closed},{connected},{proper}");
                }
            }
        }
        _ => return Err(USAGE.into()),
    }
    Ok(())
}

/// The number of vertices, or nothing if there is no diagram of this order.
fn vertices(boundary: Boundary, loops: usize) -> String {
    boundary
        .vertices(loops)
        .map_or(String::new(), |n| n.to_string())
}

/// Shows common processes through eight loops and one long calculation.
fn tour() -> Result<(), Box<dyn Error>> {
    for (name, fermion_lines, photons) in [
        ("Electron self-energy", 1, 0),
        ("Vacuum polarisation", 0, 2),
        ("Vertex", 1, 1),
        ("Compton scattering", 1, 2),
        ("Two electrons", 2, 0),
    ] {
        let boundary = Boundary {
            fermion_lines,
            photons,
        };
        let all = counts(boundary, LoopRule::All, 8)?;
        let furry = counts(boundary, LoopRule::Furry, 8)?;
        println!("{name}");
        println!(
            "{:>5}  {:>14}  {:>14}  {:>14}  {:>14}",
            "loops", "connected", "proper", "with Furry", "proper"
        );
        for loops in 0..=8 {
            print!("{loops:>5}");
            for part in [
                all.connected(),
                all.proper(),
                furry.connected(),
                furry.proper(),
            ] {
                print!("  {:>14}", Parity::total(&part[loops]));
            }
            println!();
        }
    }

    let vertex = Boundary {
        fermion_lines: 1,
        photons: 1,
    };
    let start = Instant::now();
    let table = counts(vertex, LoopRule::Furry, 100)?;
    let elapsed = start.elapsed();
    println!("Proper vertex diagrams with 100 loops and Furry's theorem");
    println!("  {}", table.proper()[100].total());
    println!("{elapsed:.1?} for every order through 100");
    Ok(())
}
