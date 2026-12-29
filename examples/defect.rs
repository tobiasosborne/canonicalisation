//! Run with `cargo run --release --example defect`.
//!
//! Braids, twists and measures a million duality defects exactly.
//! `-- --trace N` writes a calculation with `N` defects for another checker.
//! `-- --trace N SEED` chooses another one. `SEED` modulo 16 selects the theory.
//! `-- --check` reads one from standard input and replays it.

use std::error::Error;
use std::io::{Read, Write};

use canonicalisation::crossed::models::{NAMES, Signs};
use canonicalisation::defect::{
    Braid, Channel, Crossing, DefectState, Dyadic, Exchange, Recorder, Species, Trace,
};

/// Deterministic outcomes and positions from splitmix64.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: usize) -> usize {
        ((self.next() >> 32) as usize) % bound
    }

    fn channel(&mut self) -> Channel {
        Channel::new(self.next() >> 63 == 1)
    }

    fn crossing(&mut self, count: usize) -> Crossing {
        Crossing {
            at: self.below(count - 1),
            inverse: self.next() >> 63 == 1,
        }
    }

    fn distinct(&mut self, count: usize) -> (usize, usize) {
        let i = self.below(count);
        (i, (i + 1 + self.below(count - 1)) % count)
    }
}

/// The seed of a trace unless another is given.
const SEED: u64 = 13;

fn main() -> Result<(), Box<dyn Error>> {
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    match arguments.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [] => demonstrate(1_000_000),
        ["--trace", count, ref seed @ ..] if seed.len() < 2 => {
            let seed = seed.first().map_or(Ok(SEED), |seed| seed.parse())?;
            let trace = record(count.parse()?, seed)?;
            let mut output = std::io::BufWriter::new(std::io::stdout().lock());
            write!(output, "{trace}")?;
            Ok(output.flush()?)
        }
        ["--check"] => {
            let mut text = String::new();
            std::io::stdin().read_to_string(&mut text)?;
            let trace: Trace = text.parse()?;
            let state = trace.verify()?;
            println!(
                "verified {} defects, {} operations, probability {}, total charge {}",
                state.count(),
                trace.operations().len(),
                trace.probability(),
                state.total()
            );
            Ok(())
        }
        _ => Err("use no argument, --trace N [SEED] or --check".into()),
    }
}

/// Mixes about `N / 2` exchanges with `N / 4` measurements at any distance.
///
/// Every fourth measurement is repeated, so its second outcome is certain.
fn record(count: usize, seed: u64) -> Result<Trace, Box<dyn Error>> {
    if count < 2 || count % 2 == 1 {
        return Err("the number of defects must be even and positive".into());
    }
    let mut random = Random(seed);
    let signs = Signs::all()[(seed / 2 % 8) as usize];
    let species = [Species::Plus, Species::Minus][(seed % 2) as usize];
    let channels = (0..count / 2).map(|_| random.channel()).collect();
    let mut run = Recorder::new(signs, species, channels)?;
    for round in 0..count / 4 + 4 {
        run.cross(random.crossing(count))?;
        run.cross(random.crossing(count))?;
        let (i, j) = random.distinct(count);
        run.measure(i, j, || random.channel())?;
        if round % 4 == 3 {
            run.measure(j, i, || unreachable!("the channel is known"))?;
        }
    }
    Ok(run.finish())
}

fn demonstrate(count: usize) -> Result<(), Box<dyn Error>> {
    println!("Exchange of two defects, read from the crossed F and R tables");
    println!("  defect  kappa  s_e  s_psi  R in channel 1, psi  chirality");
    let sign = |negative| if negative { '-' } else { '+' };
    for species in [Species::Plus, Species::Minus] {
        for signs in Signs::all() {
            let exchange = Exchange::new(signs, species);
            let [r0, r1] = exchange.phases().map(|r| r.to_string());
            println!(
                "  {:<8}{:<7}{:<5}{:<7}{r0:<7}{r1:<14}{:+}",
                NAMES[species.label()],
                sign(signs.schur),
                sign(signs.electric),
                sign(signs.fermion),
                exchange.chirality()
            );
        }
    }

    let mut random = Random(2026);
    let signs = Signs::all()[7];
    let exchange = Exchange::new(signs, Species::Minus);
    let channels: Vec<_> = (0..count / 2).map(|_| random.channel()).collect();
    let start = DefectState::basis(exchange, &channels)?;
    println!(
        "\n{count} defects have a fusion space of dimension 2^{}",
        count / 2 - 1
    );
    println!("One state is stored in {} bytes", 4 * count);

    let mut state = start.clone();
    let mut probability = Dyadic::ONE;
    for _ in 0..count {
        for _ in 0..4 {
            state.cross(random.crossing(count))?;
        }
        let (i, j) = random.distinct(count);
        let found = state.measure(i, j, || random.channel())?;
        probability = probability * found.probability;
    }
    assert_eq!(state.total(), start.total());
    println!("\nAfter {} exchanges and {count} measurements", 4 * count);
    println!("  these outcomes had probability {probability}");
    println!("  the total charge is still {}", state.total());

    // The product of many conditional probabilities equals one cycle count.
    let mut fused = state.clone();
    let mut sequential = Dyadic::ONE;
    for j in 0..count / 2 {
        let found = fused.measure(2 * j, 2 * j + 1, || random.channel())?;
        sequential = sequential * found.probability;
    }
    let overlap = state.overlap(&fused)?;
    assert_eq!(overlap.probability(), sequential);
    println!("Fuse neighbours 2j and 2j+1 in this state");
    println!("  one by one, the outcomes have probability {sequential}");
    println!(
        "  {} cycles of partners give {} at once",
        overlap.cycles(),
        overlap.probability()
    );

    // A wrong charge anywhere is found, with a short reason.
    let (i, j, channel) = fused.pairs().nth(count / 4).expect("there are many pairs");
    let pairs = fused.pairs().map(|(a, b, c)| {
        let flip = Channel::new(a == i);
        (a, b, c ^ flip)
    });
    let wrong = DefectState::from_pairs(exchange, count, pairs)?;
    let overlap = fused.overlap(&wrong)?;
    assert!(overlap.probability().is_zero());
    assert_eq!(overlap.conflict(), Some(&[i, j][..]));
    println!("Change the channel of defects {i} and {j} from {channel}");
    println!("  the states are orthogonal because of {:?}", [i, j]);

    // Moving the last defect past all others and repeating twists the line.
    let turn = (0..count - 1).rev().map(Crossing::positive);
    let turn = Braid::from_crossings(exchange, count, turn)?;
    let twist = turn.power(count as i128);
    let identity = Braid::identity(exchange, count)?;
    assert_eq!(twist.difference(&identity, state.total())?, None);
    let exchanges = count as u128 * (count as u128 - 1);
    println!("\nA full twist is {exchanges} exchanges");
    println!("  it multiplies every state of this charge by one phase");
    let power = 10_i128.pow(30);
    let mut many = turn.power(power * count as i128);
    many.append(Crossing::positive(1))?;
    let single = Braid::from_crossings(exchange, count, [Crossing::positive(1)])?;
    assert_eq!(many.difference(&single, state.total())?, None);
    assert_eq!(many.difference(&identity, state.total())?, Some(0));
    println!("  10^30 full twists and one exchange act as that exchange");

    // Exchange two distant defects without moving any.
    let (i, j) = (count / 8, count - count / 8);
    let pair = DefectState::vacuum(exchange, 1)?;
    let mut line = state.join(&pair)?;
    let ancilla = count;
    let first = line.measure(i, ancilla, || random.channel())?.channel;
    let second = line.measure(j, ancilla, || random.channel())?.channel;
    line.project(ancilla, ancilla + 1, Channel::Vacuum)?;
    let (line, returned) = line.separate(0..count)?;
    assert_eq!(returned, pair);
    let direction = if first == second { "-1" } else { "+1" };
    let rename = |a: usize| match a {
        _ if a == i => j,
        _ if a == j => i,
        _ => a,
    };
    assert!((0..count).all(|a| {
        let before = state.partner(a).expect("in range").0;
        let after = line.partner(rename(a)).expect("in range").0;
        after == rename(before)
    }));
    println!("\nThree measurements with an auxiliary pair exchange defects {i} and {j}");
    println!("  outcomes {first} and {second} give chirality {direction}");
    println!("  the auxiliary pair is free again");

    let trace = record(count, SEED)?;
    let text = trace.to_string();
    let replayed: Trace = text.parse()?;
    let result = replayed.verify()?;
    println!("\nA trace with {} operations", trace.operations().len());
    println!("  takes {} bytes", text.len());
    println!("  claims probability {}", trace.probability());
    println!(
        "  replay confirms it and all {} final pairs",
        result.count() / 2
    );
    Ok(())
}
