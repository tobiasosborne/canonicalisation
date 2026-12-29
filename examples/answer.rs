//! Produce a compact claim for the independent Lean answer checker.
//!
//! With no arguments, show a lower bound that misses an odd symmetry.
//! With an action file and node limit, write just the untrusted claim on
//! stdout. Optionally require a Rust witness check or a bounded complete replay.

use canonicalisation::answer::{Check, OrderEvidence, Outcome, Request, Submission, Support, Word};
use canonicalisation::order::Order;
use canonicalisation::protocol::parse_action;
use canonicalisation::{Generator, Sign};
use std::error::Error;
use std::io::{self, Write};
use std::{env, fs};

fn walkthrough() -> Result<(), Box<dyn Error>> {
    let moves = [
        Generator {
            positions: vec![1, 0],
            labels: vec![0, 1],
            negative: true,
        },
        Generator {
            positions: vec![0, 1],
            labels: vec![0, 1],
            negative: true,
        },
    ];
    let problem = Word {
        input: &[1, 0],
        label_count: 2,
        generators: &moves,
    };
    let partial = Submission {
        representative: &[0, 1],
        transporter: &moves[0],
        generators: &[],
        order: Order::one(),
        sign: Sign::Negative,
    };
    let Outcome::Answer(witness) = problem.check(&partial, Check::Witnesses)? else {
        unreachable!("witness checks have no image budget");
    };
    assert_eq!(witness.evidence().order(), OrderEvidence::LowerBound);
    assert_eq!(witness.evidence().coefficient(), Support::Claimed);
    println!("One negative move reaches {:?}.", witness.representative());
    println!("This gives a lower bound of 1. The full sign is still unknown.");
    let request = Request {
        node_budget: 16,
        check: Some(Check::Complete { image_budget: 2 }),
    };
    match problem.solve(request)? {
        Outcome::Answer(answer) => {
            let view = answer.canon();
            println!(
                "Full replay found {} moves to {:?} with outcome {:?}.",
                view.stabiliser_order(),
                view.representative(),
                view.coefficient().scalar().unwrap()
            );
        }
        Outcome::Inconclusive(limit) => return Err(format!("inconclusive {limit:?}").into()),
    }
    Ok(())
}

fn run() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    if args.is_empty() {
        return walkthrough();
    }
    let [path, nodes, scope @ ..] = &args[..] else {
        return Err("usage: answer <action> <nodes> [witnesses | max-images]".into());
    };
    let check = match scope {
        [] => None,
        [mode] if mode == "witnesses" => Some(Check::Witnesses),
        [images] => Some(Check::Complete {
            image_budget: images.parse()?,
        }),
        _ => return Err("expected at most one replay request".into()),
    };
    let action = parse_action(&fs::read_to_string(path)?)?;
    let problem = Word {
        input: &action.word,
        label_count: action.label_count,
        generators: &action.generators,
    };
    let request = Request {
        node_budget: nodes.parse()?,
        check,
    };
    match problem.solve(request)? {
        Outcome::Answer(answer) => {
            let mut out = io::BufWriter::new(io::stdout().lock());
            answer.canon().write_submission(&mut out)?;
            out.flush()?;
        }
        Outcome::Inconclusive(limit) => return Err(format!("inconclusive {limit:?}").into()),
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    run()
}
