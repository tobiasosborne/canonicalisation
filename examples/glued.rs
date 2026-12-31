//! One gluing, three readings. `certify INPUT CLAIM` reads caller-owned slots.
//! `export INPUT CLAIM CUT MATE ...` starts with a closed quartic word.
//! The graph command emits the incidence graph in DIMACS format.

use canonicalisation::{Sign, glued::Gluing};
use std::error::Error;
use std::str::SplitAsciiWhitespace;

fn decimal(token: &str) -> Result<usize, Box<dyn Error>> {
    if token.is_empty() || !token.bytes().all(|b| b.is_ascii_digit()) {
        return Err("expected unsigned decimal integer".into());
    }
    Ok(token.parse()?)
}

fn number(tokens: &mut SplitAsciiWhitespace<'_>) -> Result<usize, Box<dyn Error>> {
    decimal(tokens.next().ok_or("missing integer")?)
}

fn expect(tokens: &mut SplitAsciiWhitespace<'_>, label: &str) -> Result<(), Box<dyn Error>> {
    if tokens.next() != Some(label) {
        return Err(format!("expected {label}").into());
    }
    Ok(())
}

fn from_slots(text: &str) -> Result<Gluing, Box<dyn Error>> {
    let mut tokens = text.split_ascii_whitespace();
    expect(&mut tokens, "quartic-gluing-v1")?;
    let l = number(&mut tokens)?;
    let r = number(&mut tokens)?;
    if l.saturating_add(r) > canonicalisation::quartic::MAX_DEGREE {
        return Err("too many vertices".into());
    }
    let mut piece = |label, width| -> Result<_, Box<dyn Error>> {
        expect(&mut tokens, label)?;
        (0..width)
            .map(|_| {
                let j = number(&mut tokens)?;
                Ok((j != width).then_some(j))
            })
            .collect::<Result<Vec<_>, _>>()
    };
    let left = piece("left", 4 * l)?;
    let right = piece("right", 4 * r)?;
    expect(&mut tokens, "joining")?;
    let k = number(&mut tokens)?;
    if k > 4 * l.min(r) {
        return Err("more legs than slots".into());
    }
    let joining = (0..k)
        .map(|_| number(&mut tokens))
        .collect::<Result<Vec<_>, _>>()?;
    if tokens.next().is_some() {
        return Err("unexpected trailing tokens".into());
    }
    Ok(Gluing::new(&left, &right, &joining)?)
}

fn from_word(cut: &str, word: &[String]) -> Result<Gluing, Box<dyn Error>> {
    let mates = word
        .iter()
        .map(|s| decimal(s))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Gluing::cut(&mates, decimal(cut)?)?)
}

fn signed(sign: Sign) -> &'static str {
    match sign {
        Sign::Positive => "+1",
        Sign::Negative => "-1",
        Sign::Zero => "0",
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let [command, input, proof] = &args[..] {
        if command == "certify" {
            let source = std::fs::canonicalize(input)?;
            if std::fs::canonicalize(proof).is_ok_and(|target| target == source) {
                return Err("the claim would overwrite the input".into());
            }
            let gluing = from_slots(&std::fs::read_to_string(input)?)?;
            let mut claim = Vec::new();
            gluing.analyse()?.write_certificate(&mut claim)?;
            std::fs::write(proof, claim)?;
            return Ok(());
        }
    }
    if let [command, input, proof, cut, word @ ..] = &args[..] {
        if command == "export" {
            let gluing = from_word(cut, word)?;
            let mut problem = Vec::new();
            gluing.write(&mut problem)?;
            let mut claim = Vec::new();
            gluing.analyse()?.write_certificate(&mut claim)?;
            std::fs::write(input, problem)?;
            std::fs::write(proof, claim)?;
            return Ok(());
        }
    }
    if let [command, kind, cut, word @ ..] = &args[..] {
        if command == "graph" {
            let gluing = from_word(cut, word)?;
            let graph = match kind.as_str() {
                "full" => gluing.unmarked_graph(),
                "cut" => gluing.marked_graph(),
                "left" => gluing.left().graph(),
                "left-pinned" => gluing.left().pinned_graph(),
                "right" => gluing.right().graph(),
                "right-pinned" => gluing.right().pinned_graph(),
                _ => {
                    return Err(
                        "expected full, cut, left, left-pinned, right or right-pinned".into(),
                    );
                }
            };
            graph.write_dimacs(&mut std::io::stdout().lock())?;
            return Ok(());
        }
    }
    if !args.is_empty() {
        return Err("usage: glued certify INPUT CLAIM | (export INPUT CLAIM | graph PART) LEFT_VERTICES MATE ...".into());
    }
    let g = Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 3])?;
    let a = g.analyse()?;
    let view = a.canon();
    let readings = view.coefficient();
    println!(
        "{} boundary matchings, {} placements of the cut",
        a.matchings(),
        a.placements()
    );
    println!(
        "scalar symmetry factor 1/{} marked, 1/{} unmarked",
        a.marked_order(),
        readings.scalar_weight.denominator
    );
    println!(
        "alternating slots {}, alternating left alone {}",
        signed(readings.alternating),
        signed(a.marked_mixed())
    );
    println!(
        "alternating vertex exchange {} marked, {} unmarked",
        signed(a.marked_exchange()),
        signed(readings.exchange)
    );
    for (&mask, c) in readings.masks.iter().zip(readings.coordinates) {
        println!(
            "curvature {}/{} times {:?}",
            c.numerator,
            c.denominator,
            a.topology().monomial(mask).unwrap()
        );
    }
    Ok(())
}
