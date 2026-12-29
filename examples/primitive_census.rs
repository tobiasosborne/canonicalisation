//! Count, list and compare completed primitive quartic graphs.
//!
//! `count` can divide a long run into parts, append one line per part to a
//! log and resume from it. `check` reads graphs from elsewhere, one per line,
//! as `ORDER ORBITS PRODUCT u-v u-v ...`. A question mark stands for a value
//! that is not known.
use canonicalisation::primitive::census::{
    Part, Tally, decompletions, label, separating_triple, small_cut, visit,
};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::error::Error;
use std::fmt::Write as _;
use std::fs::{File, OpenOptions, read_to_string};
use std::io::{BufRead, BufWriter, Write, stdin, stdout};
use std::path::Path;
use std::time::Instant;

const USAGE: &str = "usage: primitive_census count N [--detail] [--parts K LOG] \
    | list N | label N u-v... | check N [--complete] < graphs";

type Edges = Vec<(usize, usize)>;

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let n = args.get(1).ok_or(USAGE)?.parse()?;
    match (args[0], &args[2..]) {
        ("count", []) => count(n, false, None),
        ("count", ["--detail"]) => count(n, true, None),
        ("count", ["--parts", k, log]) => count(n, false, Some((k.parse()?, log))),
        ("count", ["--detail", "--parts", k, log]) => count(n, true, Some((k.parse()?, log))),
        ("list", []) => list(n),
        ("label", words) => {
            let edges = parse(words.iter().copied())?;
            let (position, order) = label(n, &edges)?;
            let cut = small_cut(n, &edges)?;
            println!("position {position:?}");
            println!("canonical {}", render(&rename(&edges, &position)));
            println!("order {order}, orbits of {:?}", decompletions(n, &edges)?);
            match cut {
                Some(side) => println!("not primitive, a small cut isolates {side:?}"),
                None => match separating_triple(n, &edges)? {
                    Some(triple) => println!("primitive, a product at {triple:?}"),
                    None => println!("primitive and irreducible"),
                },
            }
            Ok(())
        }
        ("check", []) => check(n, false),
        ("check", ["--complete"]) => check(n, true),
        _ => Err(USAGE.into()),
    }
}

fn parse<'a>(words: impl Iterator<Item = &'a str>) -> Result<Edges, Box<dyn Error>> {
    words
        .map(|word| {
            let (a, b) = word.split_once('-').ok_or("expected edges u-v")?;
            Ok((a.parse()?, b.parse()?))
        })
        .collect()
}

fn render(edges: &[(usize, usize)]) -> String {
    let words: Vec<_> = edges.iter().map(|(a, b)| format!("{a}-{b}")).collect();
    words.join(" ")
}

fn rename(edges: &[(usize, usize)], position: &[usize]) -> Edges {
    let mut image: Edges = edges
        .iter()
        .map(|&(a, b)| (position[a].min(position[b]), position[a].max(position[b])))
        .collect();
    image.sort_unstable();
    image
}

/// One line with all fields of a tally.
fn line(t: &Tally, part: Part) -> String {
    let show = |field: Option<u64>| field.map_or("-".into(), |x| x.to_string());
    let orders: Vec<_> = t
        .primitive
        .iter()
        .map(|(k, c)| format!("{k}:{c}"))
        .collect();
    let mut text = format!("vertices={} part={}/{}", t.vertices, part.index, part.count);
    let _ = write!(
        text,
        " connected={} biconnected={} four_edge_connected={} irreducible={} decompletions={} orders={}",
        t.connected,
        t.biconnected,
        t.four_edge_connected,
        show(t.irreducible),
        show(t.decompletions),
        orders.join(",")
    );
    text
}

fn unline(text: &str) -> Result<(Tally, Part), Box<dyn Error>> {
    let fields: BTreeMap<_, _> = text.split(' ').filter_map(|w| w.split_once('=')).collect();
    let get = |name: &str| {
        fields
            .get(name)
            .copied()
            .ok_or("incomplete line in the log")
    };
    let (index, count) = get("part")?.split_once('/').ok_or("expected part I/K")?;
    let mut tally = Tally {
        vertices: get("vertices")?.parse()?,
        connected: get("connected")?.parse()?,
        biconnected: get("biconnected")?.parse()?,
        four_edge_connected: get("four_edge_connected")?.parse()?,
        irreducible: get("irreducible")?.parse().ok(),
        decompletions: get("decompletions")?.parse().ok(),
        ..Tally::default()
    };
    for pair in get("orders")?.split(',').filter(|p| !p.is_empty()) {
        let (order, graphs) = pair.split_once(':').ok_or("expected order:count")?;
        tally.primitive.insert(order.parse()?, graphs.parse()?);
    }
    let part = Part {
        index: index.parse()?,
        count: count.parse()?,
    };
    Ok((tally, part))
}

fn count(n: usize, detail: bool, log: Option<(u64, &str)>) -> Result<(), Box<dyn Error>> {
    let begin = Instant::now();
    let Some((parts, path)) = log else {
        let tally = Tally::new(n, Part::WHOLE, detail)?;
        return report(&tally, begin);
    };
    let mut total = Tally {
        vertices: n,
        irreducible: detail.then_some(0),
        decompletions: detail.then_some(0),
        ..Tally::default()
    };
    let mut done = BTreeSet::new();
    if Path::new(path).exists() {
        for text in read_to_string(path)?.lines() {
            let (tally, part) = unline(text)?;
            let complete = !detail || tally.irreducible.is_some();
            if tally.vertices != n || part.count != parts || !complete || !done.insert(part.index) {
                return Err("the log belongs to a different run".into());
            }
            total.merge(&tally);
        }
    }
    let mut file: File = OpenOptions::new().create(true).append(true).open(path)?;
    for index in 0..parts {
        if done.contains(&index) {
            continue;
        }
        let part = Part {
            index,
            count: parts,
        };
        let tally = Tally::new(n, part, detail)?;
        // Write whole lines only, so that a log can always be resumed.
        file.write_all((line(&tally, part) + "\n").as_bytes())?;
        file.sync_data()?;
        total.merge(&tally);
    }
    report(&total, begin)
}

fn report(t: &Tally, begin: Instant) -> Result<(), Box<dyn Error>> {
    println!("{}", line(t, Part::WHOLE));
    println!("loops {}", t.vertices - 2);
    println!("primitive {}", t.graphs());
    println!("labelled {}", t.labelled());
    // The number of graphs may be too large to sum the orders themselves.
    let symmetric: u64 = t.primitive.range(2..).map(|(_, c)| c).sum();
    println!("with nontrivial symmetry {symmetric}");
    eprintln!("{:.3} seconds", begin.elapsed().as_secs_f64());
    Ok(())
}

fn list(n: usize) -> Result<(), Box<dyn Error>> {
    let mut out = BufWriter::new(stdout().lock());
    let mut result = Ok(());
    visit(n, |edges, order| {
        if result.is_ok() {
            result = writeln!(out, "{order} {}", render(edges));
        }
    })?;
    result?;
    Ok(out.flush()?)
}

/// Verify every given graph and its data. If the list claims to be complete,
/// also compare it with an independent enumeration.
fn check(n: usize, complete: bool) -> Result<(), Box<dyn Error>> {
    let begin = Instant::now();
    let mut graphs = HashSet::new();
    let (mut orbits, mut products, mut labelled) = (0, 0u64, 0);
    let factorial: u128 = (2..=n as u128).product();
    for (i, text) in stdin().lock().lines().enumerate() {
        let text = text?;
        let fail = |what: &str| format!("graph {}: {what}: {text}", i + 1);
        let mut words = text.split(' ');
        let mut claim = || words.next().ok_or_else(|| fail("incomplete line"));
        let (order, removed, product) = (claim()?, claim()?, claim()?);
        let edges = parse(words)?;
        if let Some(side) = small_cut(n, &edges)? {
            return Err(fail(&format!("small cut at {side:?}")).into());
        }
        let (position, computed) = label(n, &edges)?;
        if order != "?" && order.parse() != Ok(computed) {
            return Err(fail(&format!("the group has order {computed}")).into());
        }
        let found = decompletions(n, &edges)?.len();
        if removed != "?" && removed.parse() != Ok(found) {
            return Err(fail(&format!("there are {found} orbits")).into());
        }
        let split = u8::from(separating_triple(n, &edges)?.is_some());
        if product != "?" && product.parse() != Ok(split) {
            return Err(fail("wrong product flag").into());
        }
        orbits += found;
        products += u64::from(split);
        labelled += factorial / computed;
        let key: Vec<u8> = rename(&edges, &position)
            .iter()
            .flat_map(|&(a, b)| [a as u8, b as u8])
            .collect();
        if !graphs.insert(key.into_boxed_slice()) {
            return Err(fail("isomorphic to an earlier graph").into());
        }
    }
    println!("vertices {n}, loops {}", n - 2);
    println!("distinct completed primitive graphs {}", graphs.len());
    println!("irreducible {}", graphs.len() as u64 - products);
    println!("decompletions {orbits}");
    println!("labelled {labelled}");
    if complete {
        let mut missing = 0u64;
        let mut key = Vec::new();
        visit(n, |edges, _| {
            key.clear();
            key.extend(edges.iter().flat_map(|&(a, b)| [a as u8, b as u8]));
            missing += u64::from(!graphs.remove(&key[..]));
        })?;
        if missing != 0 || !graphs.is_empty() {
            let extra = graphs.len();
            return Err(format!("{missing} graphs missing, {extra} not enumerated").into());
        }
        println!("equal to the enumerated set");
    }
    eprintln!("{:.3} seconds", begin.elapsed().as_secs_f64());
    Ok(())
}
