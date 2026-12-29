//! Canonicalises flat networks by components.
//!
//! ```sh
//! cargo run --example components                      # a short tour
//! cargo run --example components -- FILE MAX_NODES    # evidence for one network
//! cargo run --example components -- --cases FOLDER    # small seeded networks
//! ```
//!
//! The second form reads `network-v1`, writes `components-v1` to stdout and the
//! expected answer of a checker to stderr.

use std::error::Error;
use std::fs::{self, File};
use std::io::{self, BufWriter, Write};
use std::path::Path;

use canonicalisation::network::components::{
    Analysis, Assembly, Catalogue, ComponentSign, Cut, replay,
};
use canonicalisation::network::open::{Boundary, OpenKind, PortType};
use canonicalisation::network::{Exchange, Port, SlotGenerator};

const BUDGET: usize = 100_000;

type Swap<'a> = (&'a [usize], bool);

fn kind(name: &str, slots: &[PortType], moves: &[Swap], exchange: Exchange) -> OpenKind {
    let generator = |&(images, negative): &Swap| SlotGenerator {
        pushforward: images.to_vec(),
        negative,
    };
    OpenKind {
        name: name.into(),
        slots: slots.to_vec(),
        slot_generators: moves.iter().map(generator).collect(),
        exchange,
    }
}

fn kinds() -> Vec<OpenKind> {
    let x = PortType::self_dual("x");
    let (lower, upper) = (PortType::lower("s"), PortType::upper("s"));
    let even = Exchange::Exchangeable { negative: false };
    let odd = Exchange::Exchangeable { negative: true };
    let x = |count| vec![x.clone(); count];
    vec![
        kind("F", &x(2), &[(&[1, 0], true)], even),
        kind("bare", &x(1), &[(&[0], true)], even),
        kind("c", &[], &[], even),
        kind("cyclic", &x(3), &[(&[1, 2, 0], false)], even),
        kind("ghost", &[], &[], odd),
        kind("line", &[lower, upper], &[], odd),
        kind("named", &x(2), &[(&[1, 0], false)], Exchange::Distinct),
        kind(
            "riemann",
            &x(4),
            &[
                (&[1, 0, 2, 3], true),
                (&[0, 1, 3, 2], true),
                (&[2, 3, 0, 1], false),
            ],
            even,
        ),
        kind("twist", &x(4), &[(&[1, 2, 3, 0], true)], even),
        kind(
            "v",
            &x(3),
            &[(&[1, 0, 2], false), (&[0, 2, 1], false)],
            even,
        ),
        kind("vector", &x(1), &[], even),
    ]
}

/// Prints the answer in the form used by the checkers.
fn write_answer(output: &mut impl Write, analysis: &Analysis<'_>) -> io::Result<()> {
    let sign = match analysis.sign() {
        ComponentSign::Trivial => "trivial",
        ComponentSign::Alternating(_) => "alternating",
        ComponentSign::Vanishing(_) => "vanishing",
    };
    let classes = analysis.classes();
    let mut distinct: Vec<_> = classes.iter().map(|entry| entry.class()).collect();
    distinct.dedup();
    writeln!(
        output,
        "verified {sign} {} components in {} classes",
        analysis.component_count(),
        distinct.len()
    )?;
    let factor = 1 + usize::from(analysis.has_bare_sign());
    write!(output, "symmetries {factor}")?;
    for entry in &classes {
        let copies = entry.copies();
        write!(
            output,
            " * {}^{copies} * {copies}!",
            entry.class().order().expand()
        )?;
    }
    write!(output, "\nkernel {factor}")?;
    for entry in &classes {
        let copies = entry.copies();
        write!(
            output,
            " * {}^{copies}",
            entry.class().kernel_order().expand()
        )?;
        if !entry.class().is_open() {
            write!(output, " * {copies}!")?;
        }
    }
    writeln!(output)
}

/// A generator of reproducible networks.
struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) % bound as u64) as usize
    }
}

/// Adds random factors and joins random dual legs, some of them as marked cuts.
fn random_network(random: &mut Random, boundary: Boundary) -> Result<Assembly, Box<dyn Error>> {
    let mut variety = kinds();
    if random.below(4) != 0 {
        // Otherwise most networks vanish by a sign alone.
        variety.retain(|kind| kind.name != "bare" && kind.name != "ghost");
    }
    while variety.len() > 3 || (variety.len() > 1 && random.below(3) == 0) {
        variety.swap_remove(random.below(variety.len()));
    }
    let mut assembly = Assembly::new(variety.clone(), boundary)?;
    for _ in 0..1 + random.below(5) {
        assembly.add(&variety[random.below(variety.len())].name)?;
    }
    let marked = random.below(3) == 0;
    for _ in 0..random.below(8) {
        let legs: Vec<_> = assembly.legs().map(|(_, port)| port).collect();
        if legs.len() < 2 {
            break;
        }
        let (a, b) = (
            legs[random.below(legs.len())],
            legs[random.below(legs.len())],
        );
        // Pairs of equal ports or without dual types are left open.
        let _ = if marked && random.below(2) == 0 {
            assembly.join_marked(a, b, Cut(1))
        } else {
            assembly.join(a, b)
        };
    }
    if marked {
        let factor = random.below(assembly.factor_count());
        assembly.mark(factor, 1 + random.below(2) as u64)?;
    }
    Ok(assembly)
}

/// Joins two random networks with different kinds. The cut stays marked.
fn random_gluing(random: &mut Random, boundary: Boundary) -> Result<Assembly, Box<dyn Error>> {
    let left = random_network(random, boundary)?;
    let right = random_network(random, boundary)?;
    let mut pairs = Vec::new();
    let mut result = Assembly::glue(&left, &right, &pairs)?;
    for (a, _) in left.legs() {
        let free = |leg: &usize| pairs.iter().all(|pair: &(usize, usize)| pair.1 != *leg);
        let legs: Vec<_> = right.legs().map(|(leg, _)| leg).filter(free).collect();
        if legs.is_empty() || random.below(4) == 0 {
            continue;
        }
        // Pairs without dual types are left open.
        pairs.push((a, legs[random.below(legs.len())]));
        match Assembly::glue(&left, &right, &pairs) {
            Ok(glued) => result = glued,
            Err(_) => drop(pairs.pop()),
        }
    }
    Ok(result)
}

/// Writes the problem, the evidence and the expected answer of one network.
fn export(folder: &Path, name: &str, mut assembly: Assembly) -> Result<(), Box<dyn Error>> {
    let create = |suffix: &str| -> io::Result<_> {
        Ok(BufWriter::new(File::create(
            folder.join(format!("{name}.{suffix}")),
        )?))
    };
    let mut problem = create("network")?;
    replay::write_network(&mut problem, &assembly)?;
    problem.flush()?;
    let analysis = assembly.analyse(&mut Catalogue::new(), BUDGET)?;
    let mut evidence = create("components")?;
    replay::certify(&analysis, BUDGET)?.write(&mut evidence)?;
    evidence.flush()?;
    let mut answer = create("answer")?;
    write_answer(&mut answer, &analysis)?;
    Ok(answer.flush()?)
}

/// Copies of one contraction next to factors without slots.
fn tour() -> Result<(), Box<dyn Error>> {
    let mut catalogue = Catalogue::new();
    let mut assembly = Assembly::new(kinds(), Boundary::Free)?;
    for _ in 0..1000 {
        let [a, b] = [assembly.add("F")?, assembly.add("F")?];
        assembly.join(Port::new(a, 1), Port::new(b, 0))?;
    }
    for _ in 0..3 {
        assembly.add("c")?;
    }
    let analysis = assembly.analyse(&mut catalogue, BUDGET)?;
    println!("1000 chains of two antisymmetric tensors and 3 scalars");
    println!("  symmetries  {}", analysis.order());
    println!("  fixing legs {}", analysis.kernel_order());
    println!("  sign        {}", sign_name(&analysis));
    println!("  searches    {}", catalogue.stats().searched);

    // Closing one chain changes one component and leaves 999 alone.
    assembly.join(Port::new(0, 0), Port::new(1, 1))?;
    let analysis = assembly.analyse(&mut catalogue, BUDGET)?;
    println!("one chain closed to a trace");
    println!("  symmetries  {}", analysis.order());
    println!("  sign        {}", sign_name(&analysis));
    println!("  searches    {}", catalogue.stats().searched);

    // Two vertices joined by three lines. The cut tells them apart.
    let mut left = Assembly::new(kinds(), Boundary::Free)?;
    left.add("v")?;
    let right = left.clone();
    let mut glued = Assembly::glue(&left, &right, &[(0, 0), (1, 1), (2, 2)])?;
    println!("two vertices joined along a cut of three lines");
    let marked = glued.analyse(&mut catalogue, BUDGET)?.order();
    println!("  marked      {marked}");
    glued.forget_marks();
    let unmarked = glued.analyse(&mut catalogue, BUDGET)?.order();
    println!("  unmarked    {unmarked}");
    Ok(())
}

fn sign_name(analysis: &Analysis<'_>) -> &'static str {
    match analysis.sign() {
        ComponentSign::Trivial => "trivial",
        ComponentSign::Alternating(_) => "alternating, so the legs are antisymmetric",
        ComponentSign::Vanishing(_) => "vanishing, so the network is zero",
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match &args[..] {
        [] => tour(),
        [flag, folder] if flag == "--cases" => {
            let mut random = Random(0x5eed_0509);
            fs::create_dir_all(folder)?;
            for index in 0..120 {
                let boundary = [Boundary::Free, Boundary::Pinned][index % 2];
                let assembly = if index % 3 == 0 {
                    random_gluing(&mut random, boundary)?
                } else {
                    random_network(&mut random, boundary)?
                };
                export(Path::new(folder), &format!("case-{index:03}"), assembly)?;
            }
            Ok(())
        }
        [file, budget] => {
            let mut assembly = replay::parse_network(&fs::read_to_string(file)?)?;
            let budget = budget.parse()?;
            let analysis = assembly.analyse(&mut Catalogue::new(), budget)?;
            let certificate = replay::certify(&analysis, budget)?;
            let mut output = BufWriter::new(io::stdout().lock());
            certificate.write(&mut output)?;
            output.flush()?;
            Ok(write_answer(&mut io::stderr().lock(), &analysis)?)
        }
        _ => Err("usage: components [FILE MAX_NODES | --cases FOLDER]".into()),
    }
}
