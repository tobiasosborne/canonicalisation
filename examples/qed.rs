//! Generate connected QED diagrams. See docs/qed.md for definitions and examples.
use canonicalisation::qed::{Canonical, Cycles, Filter, Graph, Process, canonicalise};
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
    let mut args = std::env::args().skip(1);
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
                        if let Err(e) = certify(&mut out, d.graph, &answer) {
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

// One independent replay record per line. A field is a list of naturals,
// possibly empty. The caller supplies process, cuts and expected count.
fn certify(out: &mut impl Write, input: &Graph, c: &Canonical) -> io::Result<()> {
    let class = &c.class;
    let summary = [
        c.order,
        class.loops,
        usize::from(class.negative),
        usize::from(class.one_pi),
    ];
    let fields: &[&[usize]] = &[
        &input.incoming,
        &input.next,
        &input.photon,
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
    for (i, field) in fields.iter().enumerate() {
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
