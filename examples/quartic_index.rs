//! Build and check an index once, then query it by rank or raw mate words.
//! The query commands assume an unchanged file from build or verify.
use canonicalisation::quartic::{
    Atlas, AtlasReader, Fraction, Sparse, Topology, canonicalise, sample_rank,
};
use std::fs::File;
use std::io::{BufRead, BufReader, BufWriter, Write, stdin};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn diagram(g: &Topology) {
    println!("key {:02x?}", g.key().as_bytes());
    println!("mates {:?}", g.mates());
    println!("symmetry 1/{}", g.symmetry_factor().denominator);
}

fn weight(value: &str) -> Result<Fraction> {
    let (a, b) = value.split_once('/').unwrap_or((value, "1"));
    Ok(Fraction {
        numerator: a.parse()?,
        denominator: b.parse()?,
    })
}

fn expressions(reader: &mut AtlasReader<File>) -> Result<()> {
    let mut sides = [Sparse::default(), Sparse::default()];
    let mut side = 0;
    for line in stdin().lock().lines() {
        let line = line?;
        let mut fields = line.split_whitespace();
        let Some(a) = fields.next() else { continue };
        if a == "=" {
            if fields.next().is_some() || side != 0 {
                return Err("expected at most one '=' on a line by itself".into());
            }
            side = 1;
            continue;
        }
        let coefficient = weight(a)?;
        let words = fields.collect::<Vec<_>>();
        if let [rank] = words.as_slice() {
            if let Some(r) = rank.strip_prefix('@') {
                let p = reader
                    .position(r.parse()?)?
                    .ok_or("basis rank out of range")?;
                sides[side].add_basis(coefficient, p)?;
                continue;
            }
        }
        let mates = words
            .into_iter()
            .map(str::parse)
            .collect::<std::result::Result<Vec<usize>, _>>()?;
        if mates.len() != 4 * reader.degree() {
            return Err("mate word is not in this degree".into());
        }
        sides[side].add(coefficient, &mates)?;
    }
    let [mut left, right] = sides;
    if let Some(witness) = left.separate(&right) {
        let i = reader
            .basis_rank(witness.position)?
            .ok_or("position is missing")?;
        println!(
            "separating @{i}  {}/{} != {}/{}",
            witness.left.numerator,
            witness.left.denominator,
            witness.right.numerator,
            witness.right.denominator
        );
        left.add_scaled(weight("-1")?, &right)?;
        // Sorted keys keep each diagram contiguous. Seek once per block.
        let mut current = None;
        let mut block = 0..0;
        for (p, q) in left.terms() {
            if current != Some(p.key) {
                let row = reader.rank(p.key)?.ok_or("diagram is missing")?;
                block = reader.entry(row)?.ok_or("diagram is missing")?.1;
                current = Some(p.key);
            }
            let rank = block.clone().nth(p.local).ok_or("position is missing")?;
            println!("{}/{} @{rank}", q.numerator, q.denominator);
        }
    } else {
        println!("identity");
    }
    Ok(())
}

const USAGE: &str = "expected build DEGREE FILE, verify FILE, compare FILE, rank FILE FLAGS..., \
    diagram|basis|expand FILE RANK or sample|sample-diagram FILE WORD";

fn main() -> Result<()> {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [cmd, n, file] if cmd == "build" => {
            let atlas = Atlas::build(n.parse()?)?;
            let mut out = BufWriter::new(File::create_new(file)?);
            atlas.write(&mut out)?;
            out.flush()?;
            println!(
                "degree {}  diagrams {}  basis {}",
                atlas.degree(),
                atlas.len(),
                atlas.dimension()
            );
        }
        [cmd, file] if cmd == "verify" => {
            let atlas = Atlas::verify(BufReader::new(File::open(file)?))?;
            println!(
                "verified degree {}  diagrams {}  basis {}",
                atlas.degree(),
                atlas.len(),
                atlas.dimension()
            );
        }
        [cmd, file] if cmd == "compare" => {
            expressions(&mut AtlasReader::open_trusted(File::open(file)?)?)?
        }
        [cmd, file, flags @ ..] if cmd == "rank" => {
            let mut reader = AtlasReader::open_trusted(File::open(file)?)?;
            let mates = flags
                .iter()
                .map(|x| x.parse())
                .collect::<std::result::Result<Vec<usize>, _>>()?;
            let (g, transport) = canonicalise(&mates)?;
            let rank = reader
                .rank(g.key())?
                .ok_or("diagram is not in this degree")?;
            let (_, r) = reader.entry(rank)?.ok_or("diagram is missing")?;
            println!("diagram {rank}  basis {}..{}", r.start, r.end);
            diagram(&g);
            println!("transport {transport:?}");
        }
        [cmd, file, arg]
            if matches!(
                cmd.as_str(),
                "diagram" | "basis" | "expand" | "sample" | "sample-diagram"
            ) =>
        {
            let mut reader = AtlasReader::open_trusted(File::open(file)?)?;
            let scalar = matches!(cmd.as_str(), "diagram" | "sample-diagram");
            let rank = if cmd.starts_with("sample") {
                let size = if scalar {
                    reader.len()
                } else {
                    reader.dimension()
                };
                sample_rank(size, arg.parse()?)
                    .ok_or("rejected word, retry with a fresh independent u64")?
            } else {
                arg.parse()?
            };
            if scalar {
                let (g, r) = reader.entry(rank)?.ok_or("diagram rank out of range")?;
                println!("diagram {rank}  basis {}..{}", r.start, r.end);
                diagram(&g);
            } else {
                let (g, local, e) = reader.basis(rank)?.ok_or("basis rank out of range")?;
                let row = reader.rank(g.key())?.ok_or("diagram is missing")?;
                println!(
                    "basis @{rank}  diagram {row}  local {local}  descriptor {:?}",
                    e.descriptor()
                );
                diagram(&g);
                if cmd == "expand" {
                    let expansion = e.expand();
                    for (mask, num) in expansion.terms {
                        print!("{num}/{}", expansion.denominator);
                        for j in g.monomial(mask).unwrap() {
                            print!(" {j}");
                        }
                        println!();
                    }
                }
            }
        }
        _ => return Err(USAGE.into()),
    }
    Ok(())
}
