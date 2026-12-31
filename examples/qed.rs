//! Generate connected QED diagrams. See docs/qed.md for definitions and examples.
use canonicalisation::Sign;
use canonicalisation::answer::{QedAnswer, check_qed_mark};
use canonicalisation::qed::{Canonical, Cycles, Edge, Filter, Graph, Process, canonicalise};
use std::hint::black_box;
use std::io::{self, Write};
use std::ops::ControlFlow;
use std::time::Instant;

const USAGE: &str = "usage: qed PAIRS PHOTONS LOOPS [--proper] [[--furry] [--one-cycle]|--quenched] [--rows|--stream|--verify|--dump|--certify] [--repeat N]";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Census,
    Rows,
    Stream,
    Verify,
    Dump,
    Certify,
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1).peekable();
    if args.next_if(|a| a == "--mark").is_some() {
        let input = args.next().ok_or("expected incoming|next|photon|edges")?;
        if args.next().is_some() {
            return Err("expected one marked input".into());
        }
        return marked(&input);
    }
    let mut number = || {
        args.next()
            .ok_or(USAGE)?
            .parse::<usize>()
            .map_err(|_| USAGE)
    };
    let process = Process::new(number()?, number()?, number()?);
    let mut filter = Filter::ALL;
    let mut one_cycle = false;
    let mut repeat = 1;
    let mut mode = Mode::Census;
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--proper" => filter.one_pi = true,
            "--one-cycle" if !one_cycle => one_cycle = true,
            "--furry" if filter.cycles == Cycles::All => filter.cycles = Cycles::Even,
            "--quenched" if filter.cycles == Cycles::All => filter.cycles = Cycles::None,
            "--repeat" => repeat = args.next().ok_or(USAGE)?.parse::<usize>()?,
            "--rows" if mode == Mode::Census => mode = Mode::Rows,
            "--stream" if mode == Mode::Census => mode = Mode::Stream,
            "--verify" if mode == Mode::Census => mode = Mode::Verify,
            "--dump" if mode == Mode::Census => mode = Mode::Dump,
            "--certify" if mode == Mode::Census => mode = Mode::Certify,
            _ => return Err(USAGE.into()),
        }
    }
    if repeat == 0
        || (one_cycle && filter.cycles == Cycles::None)
        || (matches!(mode, Mode::Dump | Mode::Certify) && repeat != 1)
    {
        return Err(USAGE.into());
    }
    let mut out = io::BufWriter::new(io::stdout().lock());
    for sample in 0..repeat {
        let start = Instant::now();
        if matches!(mode, Mode::Census | Mode::Rows) {
            let mut census = process.census(filter)?;
            if one_cycle {
                census = census.with_closed_loops(1);
            }
            let total = census.total();
            let elapsed = start.elapsed();
            if mode == Mode::Rows && sample == 0 {
                for (key, row) in census.rows() {
                    writeln!(
                        out,
                        "proper={} order={} cycles={:?} positive={} negative={}",
                        key.one_pi, key.order, key.cycles, row.positive, row.negative
                    )?;
                }
                let mass = census.labelled();
                writeln!(
                    out,
                    "vertex-labelled positive={} negative={}",
                    mass.positive, mass.negative
                )?;
            }
            writeln!(out, "classes={total} ns={}", elapsed.as_nanos())?;
        } else {
            let mut positive = 0u128;
            let mut negative = 0u128;
            let status = process.try_visit(filter, |d| {
                if one_cycle && d.cycles.len() != 1 {
                    return ControlFlow::Continue(());
                }
                black_box(d);
                if d.negative {
                    negative += 1;
                } else {
                    positive += 1;
                }
                if matches!(mode, Mode::Verify | Mode::Certify) {
                    let answer = canonicalise(d.graph).expect("invalid generated graph");
                    answer.verify(d.graph).expect("bad certificate");
                    let mut lengths = d.cycles.to_vec();
                    lengths.sort_unstable();
                    assert_eq!(answer.class.cycles, lengths);
                    assert_eq!(answer.class.negative, d.negative);
                    assert_eq!(answer.class.one_pi, d.one_pi);
                    assert_eq!(answer.class.loops, process.loops);
                    assert_eq!(answer.order, d.order);
                    if mode == Mode::Certify {
                        if let Err(e) = certify(
                            &mut out,
                            &answer,
                            &[&d.graph.incoming, &d.graph.next, &d.graph.photon],
                            &[],
                        ) {
                            return ControlFlow::Break(e);
                        }
                    }
                }
                if mode == Mode::Dump {
                    let g = d.graph;
                    if let Err(e) = writeln!(
                        out,
                        "{}1/{} {:?} {:?} {:?}",
                        if d.negative { "-" } else { "+" },
                        d.order,
                        g.incoming,
                        g.next,
                        g.photon
                    ) {
                        return ControlFlow::Break(e);
                    }
                }
                ControlFlow::Continue(())
            })?;
            if let ControlFlow::Break(e) = status {
                return Err(e.into());
            }
            if !matches!(mode, Mode::Dump | Mode::Certify) {
                writeln!(
                    out,
                    "classes={} positive={positive} negative={negative} ns={}",
                    positive + negative,
                    start.elapsed().as_nanos()
                )?;
            }
        }
    }
    out.flush()?;
    Ok(())
}

// One record per line. Both modes use the same nine graph answer fields.
fn certify(
    out: &mut impl Write,
    c: &Canonical,
    prefix: &[&[usize]],
    suffix: &[&[usize]],
) -> io::Result<()> {
    let class = &c.class;
    let summary = [
        c.order,
        class.loops,
        usize::from(class.negative),
        usize::from(class.one_pi),
    ];
    let fields: &[&[usize]] = &[
        &c.graph.incoming,
        &c.graph.next,
        &c.graph.photon,
        &c.image,
        &c.orbit,
        &summary,
        &class.outgoing,
        &class.paths,
        &class.cycles,
    ];
    for (i, field) in prefix.iter().chain(fields).chain(suffix).enumerate() {
        if i != 0 {
            write!(out, "|")?;
        }
        for (j, value) in field.iter().enumerate() {
            if j != 0 {
                write!(out, " ")?;
            }
            write!(out, "{value}")?;
        }
    }
    writeln!(out)
}

// The checker takes this same *caller-supplied* input independently.
// Only the answer is written to stdout.
fn marked(input: &str) -> Result<(), Box<dyn std::error::Error>> {
    let mut fields = input.split('|');
    let mut field = || {
        let s = fields.next().ok_or("expected incoming|next|photon|edges")?;
        if s.is_empty() {
            return Ok(Vec::new());
        }
        s.split(' ')
            .map(|w| {
                if w.bytes().all(|b| b.is_ascii_digit()) {
                    w.parse::<usize>().map_err(|_| "invalid natural number")
                } else {
                    Err("invalid natural number")
                }
            })
            .collect::<Result<Vec<_>, _>>()
    };
    let g = Graph {
        incoming: field()?,
        next: field()?,
        photon: field()?,
    };
    let triples = field()?;
    if fields.next().is_some() || triples.len() % 3 != 0 {
        return Err("expected incoming|next|photon|edges with edge triples".into());
    }
    let mut edges = Vec::new();
    for triple in triples.chunks_exact(3) {
        edges.push(match *triple {
            [0, from, to] => Edge::Fermion { from, to },
            [1, left, right] => Edge::Photon { left, right },
            _ => return Err("unknown propagator type".into()),
        });
    }
    let claim = QedAnswer::solve(&g)?.canon().mark(&edges)?.claim();
    check_qed_mark(&g, &edges, &claim)?;
    let codes: Vec<_> = claim
        .edges
        .iter()
        .flat_map(|&e| match e {
            Edge::Fermion { from, to } => [0, from, to],
            Edge::Photon { left, right } => [1, left, right],
        })
        .collect();
    let summary = [
        claim.multiplicity,
        usize::from(claim.coefficient == Sign::Positive),
    ];
    certify(
        &mut io::stdout().lock(),
        &claim.canonical,
        &[],
        &[&codes, &claim.image, &claim.roots, &summary],
    )?;
    Ok(())
}
