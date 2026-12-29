//! Verifies the Fibonacci and Yang–Lee systems, their braidings and some knots.
//!
//! `--tables` prints machine-readable tables for `tests/fibonacci_oracle.py`.

use std::error::Error;
use std::sync::Arc;

use canonicalisation::fibonacci::field::{Extension, Quadratic};
use canonicalisation::fibonacci::links::jones;
use canonicalisation::fibonacci::metric::{Positivity, positivity};
use canonicalisation::fibonacci::{
    BraidWord, BraidedSystem, Golden, ModularData, ONE, Pentagonal, Species, TAU, braided,
    classify, galois_conjugate, system, tau_move, unitary,
};
use canonicalisation::fusion::ring::Move;
use canonicalisation::fusion::{FusionSystem, Gauge, Rational, Scalar};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

/// Name, strands and crossings. The crossing `-i` is the inverse of `i`.
const LINKS: [(&str, usize, &[i32]); 7] = [
    ("unknot", 1, &[]),
    ("Hopf link", 2, &[1, 1]),
    ("trefoil", 2, &[1, 1, 1]),
    ("figure eight", 3, &[1, -2, 1, -2]),
    ("cinquefoil", 2, &[1, 1, 1, 1, 1]),
    ("Borromean rings", 3, &[1, -2, 1, -2, 1, -2]),
    ("8_19", 3, &[1, 1, 1, 2, 1, 1, 1, 2]),
];

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [] => report(),
        ["--tables"] => tables(),
        _ => Err("usage: cargo run --example fibonacci -- [--tables]".into()),
    }
}

/// Reverses the lower right sign of `F^{τττ}_τ`.
fn corrupt(system: &FusionSystem<Golden>) -> Result<FusionSystem<Golden>> {
    let corner = tau_move(TAU, TAU);
    let value = system.symbol(corner).ok_or("missing symbol")?;
    Ok(system.with_symbol(corner, value.negated())?)
}

/// A fixed gauge change with a different factor on every vertex.
fn scramble(system: &FusionSystem<Golden>) -> Result<(FusionSystem<Golden>, Gauge<Golden>)> {
    let mut next = [(2, 0), (1, 1), (-3, 0), (0, 1), (2, -5)].into_iter();
    let gauge = Gauge::new(Arc::clone(system.ring()), |_| {
        let (c, d) = next.next().expect("five vertices");
        Golden::new(Rational::integer(c), Rational::integer(d))
    })?;
    Ok((system.transform(&gauge)?, gauge))
}

/// The powers of `σ₁σ₂⁻¹` on three strands.
fn twine(power: usize) -> Result<BraidWord> {
    Ok(BraidWord::new(3, [1, -2].repeat(power))?)
}

fn trace(matrix: &[Vec<Pentagonal>]) -> Result<Pentagonal> {
    let mut total = Pentagonal::zero();
    for (i, row) in matrix.iter().enumerate() {
        total = total.try_add(&row[i])?;
    }
    Ok(total)
}

fn report() -> Result<()> {
    println!("One particle with two fusion channels: τ² = 1 + τ");
    for species in Species::ALL {
        let system = system(species);
        let matrix = system.matrix([TAU; 4]).ok_or("missing matrix")?;
        let good = system.verify()?;
        println!(
            "  {species}: F^τττ_τ = [[{}, {}], [{}, {}]]",
            matrix[0][0], matrix[0][1], matrix[1][0], matrix[1][1]
        );
        println!(
            "    pentagons: {} of {} fail. After one wrong sign: {} fail",
            good.failures().len(),
            good.equations(),
            corrupt(&system)?.verify()?.failures().len()
        );
        println!("    quantum dimension {}", species.dimension());
        match positivity(&system)? {
            Positivity::Positive(metric) => println!(
                "    positive metric with length {} for τ × τ → 1",
                metric.length([TAU, TAU, ONE]).ok_or("missing vertex")?
            ),
            Positivity::Indefinite { entry, .. } => println!(
                "    no positive metric: the gauge-invariant entry {entry} has square above one"
            ),
        }
    }

    let [fibonacci, yang_lee] = Species::ALL.map(system);
    let (moved, _) = scramble(&fibonacci)?;
    let class = classify(&moved)?;
    println!("Gauge changes and field automorphisms");
    println!(
        "  a hidden copy is {} with a verified gauge: {}",
        class.species().ok_or("unknown class")?,
        class.verify(&moved)?
    );
    println!(
        "  √5 → -√5 turns Fibonacci into Yang–Lee: {}",
        galois_conjugate(&fibonacci)? == yang_lee
    );
    println!(
        "  a gauge change does not: {}",
        fibonacci.equivalence(&yang_lee)?
    );
    let report = unitary().verify()?;
    println!(
        "  with √(1/φ) adjoined, a consistent unitary Fibonacci table: {}",
        report.is_consistent() && report.is_unitary()
    );
    if let Some(obstruction) = fibonacci.fibre_obstruction()? {
        println!("  no fibre functor: {obstruction}");
    }

    println!("Four braidings, one for each primitive ζ^k with ζ = exp(2πi/5)");
    println!("  k  class      spin of τ  c mod 4  hexagons that fail  modular");
    for k in 1..5 {
        let system = braided(k).ok_or("five divides k")?;
        let hexagons = system.verify()?;
        let data = ModularData::fibonacci(&system)?;
        let golden = system.fusion().symbols().iter();
        let golden: Vec<Golden> = golden.map(|x| x.coordinates().0).collect();
        let species = Species::ALL.into_iter().find(|&s| {
            let table = canonicalisation::fibonacci::system(s);
            table.symbols() == golden
        });
        println!(
            "  {k}  {:<9}  {:<9}  {:<7}  {:>2} of {}            {}",
            species.ok_or("unknown class")?.to_string(),
            data.spin(TAU).ok_or("not a root of unity")?.to_string(),
            data.central_charge()?.ok_or("degenerate")?.to_string(),
            hexagons.failures().len(),
            hexagons.equations(),
            data.verify(&system)?.is_modular()
        );
    }

    println!("Jones polynomial of closed braids at t = ζ, exactly");
    for (name, strands, crossings) in LINKS {
        let word = BraidWord::new(strands, crossings.iter().copied())?;
        let value = jones(&word, 1, 1000)?.ok_or("five divides k")?;
        println!("  {name:<15}  {value}");
    }

    println!("The powers of σ₁σ₂⁻¹ on three particles of total charge τ");
    println!("  n  trace for Fibonacci  trace for Yang–Lee");
    let systems = [braided(1), braided(2)].map(|s| s.expect("five does not divide k"));
    for power in [1, 2, 3, 4, 5, 10, 20] {
        let word = twine(power)?;
        let [x, y] = [&systems[0], &systems[1]].map(|system| -> Result<Golden> {
            let matrix = system.braid_matrix(TAU, TAU, &word, 2)?;
            Ok(trace(&matrix)?.coordinates().0)
        });
        println!("  {power:<2} {:<20} {}", x?.to_string(), y?);
    }
    println!("  The Yang–Lee traces grow, so no power is the identity.");
    println!("  √5 → -√5 carries this to Fibonacci, where the traces stay below two.");
    Ok(())
}

/// Prints `c₀ + c₁φ + (d₀ + d₁φ)x` as four rationals.
fn scalar<M: Quadratic<Base = Golden>>(value: &Extension<M>) -> String {
    let (c, d) = value.coordinates();
    let [(c0, c1), (d0, d1)] = [c, d].map(|x| x.coordinates());
    format!("{c0} {c1} {d0} {d1}")
}

fn table<M: Quadratic<Base = Golden>>(name: &str, system: &FusionSystem<Extension<M>>) {
    println!("system {name}");
    for (m, value) in system.ring().moves().iter().zip(system.symbols()) {
        #[rustfmt::skip]
        let Move { a, b, c, d, e, f } = *m;
        println!("f {a} {b} {c} {d} {e} {f} {}", scalar(value));
    }
}

fn gauge_table(source: &str, target: &str, gauge: &Gauge<Golden>) {
    println!("gauge {source} {target}");
    for ([a, b, c], &value) in gauge.ring().vertices().iter().zip(gauge.factors()) {
        println!("g {a} {b} {c} {}", scalar(&Pentagonal::embed(value)));
    }
}

fn braiding(k: i64, system: &BraidedSystem<Pentagonal>) -> Result<()> {
    table(&format!("braided-{k}"), system.fusion());
    println!("braiding {k}");
    for ([a, b, c], value) in system
        .fusion()
        .ring()
        .vertices()
        .iter()
        .zip(system.symbols())
    {
        println!("r {a} {b} {c} {}", scalar(value));
    }
    let data = ModularData::fibonacci(system)?;
    for a in [ONE, TAU] {
        println!("dimension {k} {a} {}", scalar(&data.dimensions()[a]));
        println!("twist {k} {a} {}", scalar(&data.twists()[a]));
        for b in [ONE, TAU] {
            println!("link {k} {a} {b} {}", scalar(&data.links()[a][b]));
        }
    }
    println!("spin {k} {}", data.spin(TAU).ok_or("not a root of unity")?);
    let charge = data.central_charge()?.ok_or("degenerate")?;
    println!("charge {k} {charge}");
    Ok(())
}

fn tables() -> Result<()> {
    let embed = |system: &FusionSystem<Golden>| system.map_symbols(|&x| Pentagonal::embed(x));
    for (species, name) in Species::ALL.into_iter().zip(["fibonacci", "yang-lee"]) {
        let system = system(species);
        table(name, &embed(&system));
        table(&format!("{name}-corrupt"), &embed(&corrupt(&system)?));
        let (moved, forward) = scramble(&system)?;
        let hidden = format!("{name}-moved");
        table(&hidden, &embed(&moved));
        gauge_table(name, &hidden, &forward);
        gauge_table(&hidden, name, &classify(&moved)?.gauge);
    }
    table("unitary", &unitary());

    for k in 1..5 {
        let system = braided(k).ok_or("five divides k")?;
        braiding(k, &system)?;
        // Every generator on five strands, for both totals.
        for total in [ONE, TAU] {
            for i in 1..5 {
                let word = BraidWord::new(5, [i])?;
                let matrix = system.braid_matrix(TAU, total, &word, 100)?;
                println!("generator {k} {total} {i} {}", matrix.len());
                for row in matrix {
                    let row: Vec<String> = row.iter().map(scalar).collect();
                    println!("m {}", row.join(" "));
                }
            }
        }
    }

    // Named links, then words from a fixed linear congruence.
    let mut words: Vec<(usize, Vec<i32>)> = LINKS.map(|(_, n, w)| (n, w.to_vec())).into();
    let mut state = 1_i32;
    for length in 1..=12 {
        let strands = 2 + length % 4;
        let word = (0..length).map(|_| {
            state = state * 1103 % 65_537;
            (1 + state % (strands - 1)) * if state / 8 % 2 == 0 { 1 } else { -1 }
        });
        words.push((strands as usize, word.collect()));
    }
    for (strands, crossings) in words {
        let word = BraidWord::new(strands, crossings.iter().copied())?;
        let text: Vec<String> = crossings.iter().map(i32::to_string).collect();
        println!("closure {strands} {}", text.join(" "));
        for k in 1..5 {
            let value = jones(&word, k, 1000)?.ok_or("five divides k")?;
            println!("jones {k} {}", scalar(&value));
        }
    }
    println!("end");
    Ok(())
}
