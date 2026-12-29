//! Check raw graphs, replay period relations or report the class census.
use canonicalisation::primitive::{self, Completion, Edge, Move, Quotient};
use std::collections::BTreeSet;
use std::error::Error;
use std::io::{self, BufRead};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn parse(line: &str) -> Result<(usize, Vec<Edge>)> {
    let data: Vec<usize> = line
        .split_whitespace()
        .map(str::parse)
        .collect::<std::result::Result<_, _>>()?;
    let (&n, rest) = data.split_first().ok_or("missing order")?;
    if rest.len() % 2 != 0 {
        return Err("unpaired endpoint".into());
    }
    Ok((n, rest.chunks_exact(2).map(|p| (p[0], p[1])).collect()))
}

fn claim(n: usize, edges: &[Edge]) -> Result<()> {
    match primitive::obstruction(n, edges)? {
        None => print!("P {n}"),
        Some(c) => {
            assert!(c.verify(n, edges));
            print!("C {n} {} {}", c.side, c.width)
        }
    }
    for (u, v) in edges {
        print!(" {u} {v}")
    }
    println!();
    Ok(())
}

fn replay(graphs: &[Completion], extended: bool) -> Result<Quotient> {
    let q = if extended {
        Quotient::extended(graphs)?
    } else {
        Quotient::build(graphs)?
    };
    for link in q.links() {
        assert!(link.verify(graphs))
    }
    for p in q.products() {
        assert!(p.verify(graphs))
    }
    Ok(q)
}

fn report(graphs: &[Completion], cmd: &str) -> Result<()> {
    let details = cmd == "witnesses";
    let q = replay(graphs, cmd == "extended" || cmd == "forest")?;
    if cmd == "twists" {
        for link in q.links() {
            if let Move::Twist(t) = &link.operation {
                let g = &graphs[link.source];
                let h = &graphs[link.result.target];
                let [a, b, c, d] = t.cut;
                print!("T {} {a} {b} {c} {d} {}", g.order(), t.left);
                for v in &link.result.image {
                    print!(" {v}")
                }
                for &(u, v) in g.edges().iter().chain(h.edges()) {
                    print!(" {u} {v}")
                }
                println!();
            }
        }
        return Ok(());
    }
    if cmd == "forest" {
        print!(
            "R {} {} {}",
            graphs.len(),
            q.links().len(),
            q.products().len()
        );
        for r in q.forest(|_| true) {
            print!(
                " {} {} {}",
                r.representative,
                r.depth,
                r.link.map_or(0, |i| i + 1)
            );
        }
        for l in q.links() {
            print!(" {} {}", l.source, l.result.target)
        }
        let mut rule = vec![0; graphs.len()];
        for (i, p) in q.products().iter().enumerate() {
            print!(
                " {} {} {}",
                p.source, p.factors[0].target, p.factors[1].target
            );
            rule[p.source] = i + 1;
        }
        for (i, word) in q.words().iter().enumerate() {
            print!(" {} {} {}", graphs[i].order(), rule[i], word.len());
            for v in word {
                print!(" {v}")
            }
        }
        println!();
        return Ok(());
    }
    for (i, w) in q.words().iter().enumerate() {
        print!("W {i}");
        for v in w {
            print!(" {v}")
        }
        println!();
    }
    for link in q.links() {
        println!(
            "M {} {} {}",
            link.source,
            link.result.target,
            link.operation.kind()
        );
        if details {
            println!("{link:?}")
        }
    }
    if details {
        for p in q.products() {
            println!("{p:?}")
        }
    }
    Ok(())
}

fn summary(graphs: &[Completion], max: usize) -> Result<()> {
    let q = replay(graphs, true)?;
    let t = q.components(|m| matches!(m, Move::Twist(_)));
    let f = q.components(|m| matches!(m, Move::Fourier { .. } | Move::ExtendedFourier { .. }));
    let s = q.components(|m| matches!(m, Move::Split(_) | Move::ExtendedSplit(_)));
    let tf = q.components(|m| !matches!(m, Move::Split(_) | Move::ExtendedSplit(_)));
    println!("loops completions roots irreducible twist fourier split combined classes products");
    for l in 1..=max {
        let rows: Vec<_> = (0..graphs.len())
            .filter(|&i| graphs[i].loops() == l)
            .collect();
        let roots: usize = rows.iter().map(|&i| graphs[i].roots().len()).sum();
        let at = |i: &&usize| &q.words()[**i];
        let atoms = rows.iter().filter(|i| at(i).len() == 1).count();
        let classes = rows.iter().map(|&i| &q.words()[i]).collect::<BTreeSet<_>>();
        let count = classes.iter().filter(|w| w.len() == 1).count();
        let saved = |r: &[usize]| rows.iter().filter(|&&i| r[i] != i).count();
        println!(
            "{l} {} {roots} {atoms} {} {} {} {} {count} {}",
            rows.len(),
            saved(&t),
            saved(&f),
            saved(&s),
            saved(&tf),
            classes.len() - count
        );
    }
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let [cmd, value] = args.as_slice() {
        let max: usize = value.parse()?;
        if !matches!(cmd.as_str(), "list" | "census")
            || !(1..=primitive::MAX_VERTICES - 2).contains(&max)
        {
            return Err("expected list|census MAX_LOOPS".into());
        }
        let mut graphs = Vec::new();
        for n in 3..=max + 2 {
            primitive::census::visit(n, |edges, _| {
                let g = Completion::new(n, edges).expect("census emitted a failed cut");
                if cmd == "list" {
                    print!("{n}");
                    for (u, v) in edges {
                        print!(" {u} {v}")
                    }
                    println!();
                } else {
                    graphs.push(g)
                }
            })?;
        }
        if cmd == "census" {
            summary(&graphs, max)?
        }
        return Ok(());
    }
    let [cmd] = args.as_slice() else {
        return Err(
            "expected check|relations|witnesses|extended|forest|twists or list|census MAX_LOOPS"
                .into(),
        );
    };
    let mut graphs = Vec::new();
    let mut count = 0;
    for line in io::stdin().lock().lines() {
        let (n, edges) = parse(&line?)?;
        count += 1;
        match cmd.as_str() {
            "check" => claim(n, &edges)?,
            "relations" | "witnesses" | "extended" | "forest" | "twists" => {
                graphs.push(Completion::new(n, &edges)?)
            }
            _ => return Err("expected check|relations|witnesses|extended|forest|twists".into()),
        }
    }
    if count == 0 {
        return Err("expected at least one graph".into());
    }
    if cmd != "check" {
        report(&graphs, cmd)?
    }
    Ok(())
}
