//! Verifies the toric-code e–m twist defect and its gauge class exactly.
//!
//! `--tables` prints machine-readable tables for `tests/fusion_oracle.py`.

use std::error::Error;
use std::sync::Arc;

use canonicalisation::fusion::gauge::{GaugeLattice, RelabelledEquivalence};
use canonicalisation::fusion::models::{
    Indicator, ising, ising_label as i, tambara_yamagami, toric_label as t, toric_twist,
};
use canonicalisation::fusion::ring::Move;
use canonicalisation::fusion::{Complex, Equivalence, FusionSystem, Gauge, Rational, Scalar, Surd};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const SIGNS: [Indicator; 2] = [Indicator::Positive, Indicator::Negative];

#[rustfmt::skip]
const LOWER_RIGHT: Move = Move { a: 2, b: 2, c: 2, d: 2, e: 1, f: 1 };

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [] => report(),
        ["--tables"] => tables(),
        _ => Err("usage: cargo run --example fusion -- [--tables]".into()),
    }
}

/// Reverses the lower right sign of `F^{σσσ}_σ` for the first species.
fn corrupt(system: &FusionSystem<Surd>) -> Result<FusionSystem<Surd>> {
    let value = system.symbol(LOWER_RIGHT).ok_or("missing symbol")?;
    Ok(system.with_symbol(LOWER_RIGHT, value.negated())?)
}

/// A fixed gauge change that hides the printed table behind irrational factors.
fn scramble(system: &FusionSystem<Surd>) -> Result<(FusionSystem<Surd>, Gauge<Surd>)> {
    let factors = [
        Surd::integer(-1),
        Surd::SQRT_2,
        Surd::integer(3),
        Surd::new(Rational::ONE, Rational::ONE),
        Surd::new(Rational::new(1, 2)?, Rational::ZERO),
    ];
    let gauge = Gauge::new(Arc::clone(system.ring()), |[a, b, c]| {
        factors[(3 * a + 2 * b + c) % factors.len()]
    })?;
    Ok((system.transform(&gauge)?, gauge))
}

fn report() -> Result<()> {
    println!("One species of e-m twist defect: σ² = 1 + ψ");
    for sign in SIGNS {
        let system = ising(sign);
        let matrix = system.matrix([i::SIGMA; 4]).ok_or("missing matrix")?;
        let good = system.verify()?;
        let bad = corrupt(&system)?.verify()?;
        println!(
            "  κ = {sign}  F^σσσ_σ = [[{}, {}], [{}, {}]]",
            matrix[0][0], matrix[0][1], matrix[1][0], matrix[1][1]
        );
        println!(
            "    pentagons: {} of {} fail. After one wrong sign: {} fail",
            good.failures().len(),
            good.equations(),
            bad.failures().len()
        );
    }

    let [plus, minus] = SIGNS.map(ising);
    let (moved, _) = scramble(&plus)?;
    let lattice = GaugeLattice::new(&plus)?;
    let canonical = moved.canonicalise()?;
    println!("Gauge changes: one nonzero element of Q(√2) per vertex");
    println!(
        "  {} vertices act through {} independent factors",
        plus.ring().vertices().len(),
        lattice.rank()
    );
    println!(
        "  a hidden copy has {} symbols other than ±1, canonical form recovered: {}",
        moved
            .symbols()
            .iter()
            .filter(|x| !x.is_one() && !x.negated().is_one())
            .count(),
        canonical.system == plus
    );
    println!("  κ = +1 against κ = -1: {}", plus.equivalence(&minus)?);
    let odd = plus.ring().grading(&[false, false, true])?;
    println!(
        "  stacking the Z₂ SPT turns κ = +1 into κ = -1: {}",
        plus.stack_spt(&odd)? == minus
    );
    if let Some(obstruction) = plus.fibre_obstruction()? {
        println!("  no fibre functor: {obstruction}");
    }

    println!("Both species: 1, ψ, e, m, σ₊, σ₋");
    for sign in SIGNS {
        let system = toric_twist(sign);
        let good = system.verify()?;
        println!(
            "  κ = {sign}: {} of {} pentagons fail. After one wrong sign: {} fail",
            good.failures().len(),
            good.equations(),
            corrupt(&system)?.verify()?.failures().len()
        );
    }
    let system = toric_twist(Indicator::Positive);
    let swap = system.ring().relabelling(&[0, 1, 2, t::M, t::E, 5])?;
    let swapped = system.relabel(&swap)?;
    println!(
        "  exchanging e and m, over Q(√2): {}",
        system.equivalence(&swapped)?
    );
    let [left, right] = [&system, &swapped].map(|s| s.map_symbols(|&x| Complex::from(x)));
    match left.equivalence(&right)? {
        Equivalence::Equivalent(gauge) => println!(
            "  exchanging e and m, over Q(√2, i): equivalent by a gauge with {} imaginary factors",
            gauge.factors().iter().filter(|x| !x.im.is_zero()).count()
        ),
        distinct => println!("  exchanging e and m, over Q(√2, i): {distinct}"),
    }

    let electric = system
        .ring()
        .grading(&[false, false, false, true, true, true])?;
    let defect = system
        .ring()
        .grading(&[false, false, true, false, false, true])?;
    let mixed = system.twist_by_cup([&electric, &defect, &defect])?;
    let indicator = |label| -> Result<Indicator> {
        Ok(mixed.indicator(label)?.ok_or("defects are self-dual")?)
    };
    println!(
        "  a system with the same charges but κ₊ = {} and κ₋ = {}: {} of 2176 fail",
        indicator(t::SIGMA_PLUS)?,
        indicator(t::SIGMA_MINUS)?,
        mixed.verify()?.failures().len()
    );

    println!("Fusion spaces");
    for defects in [2, 4, 6, 1_000_000] {
        let counts = system.ring().count_copies(t::SIGMA_PLUS, defects)?;
        println!(
            "  {defects} copies of σ₊ with total 1: dimension {}",
            counts.get(t::ONE)?
        );
    }
    let mixed = (0..1_000_000).map(|n| {
        if n % 3 == 0 {
            t::SIGMA_MINUS
        } else {
            t::SIGMA_PLUS
        }
    });
    let counts = system.ring().count_channels(mixed)?;
    for total in [t::ONE, t::PSI, t::E, t::M] {
        println!(
            "  a million defects repeating σ₋σ₊σ₊, total {}: dimension {}",
            system.ring().name(total),
            counts.get(total)?
        );
    }

    println!("Two-bit self-dual systems up to relabelling and gauge");
    let mut classes: Vec<FusionSystem<Surd>> = Vec::new();
    let mut examined = 0;
    for sign in SIGNS {
        for form in [[1, 2], [3, 1], [2, 3], [2, 1]] {
            examined += 1;
            let system = tambara_yamagami(&form, sign)?;
            let relabellings = system.ring().automorphisms();
            let mut known = false;
            for class in &classes {
                let answer = class.equivalence_up_to(&system, &relabellings)?;
                known |= matches!(answer, RelabelledEquivalence::Equivalent { .. });
            }
            if !known {
                classes.push(system);
            }
        }
    }
    println!("  {examined} tables fall into {} classes", classes.len());
    Ok(())
}

/// Prints `p/q + (r/s)√2` as the four integers `p q r s`.
fn scalar(value: &Surd) -> String {
    let (a, b) = value.coordinates();
    let [a, b] = [a, b].map(|x| format!("{} {}", x.numerator(), x.denominator()));
    format!("{a} {b}")
}

fn table(name: &str, system: &FusionSystem<Surd>) {
    println!("system {name} {}", system.ring().rank());
    for (m, value) in system.ring().moves().iter().zip(system.symbols()) {
        #[rustfmt::skip]
        let Move { a, b, c, d, e, f } = *m;
        println!("f {a} {b} {c} {d} {e} {f} {}", scalar(value));
    }
}

fn gauge_table(source: &str, target: &str, gauge: &Gauge<Surd>) {
    println!("gauge {source} {target}");
    for ([a, b, c], value) in gauge.ring().vertices().iter().zip(gauge.factors()) {
        println!("g {a} {b} {c} {}", scalar(value));
    }
}

fn tables() -> Result<()> {
    for (family, build) in [
        ("ising", ising as fn(Indicator) -> FusionSystem<Surd>),
        ("toric", toric_twist),
    ] {
        for (sign, suffix) in SIGNS.into_iter().zip(["plus", "minus"]) {
            let system = build(sign);
            let name = format!("{family}-{suffix}");
            table(&name, &system);
            table(&format!("{name}-corrupt"), &corrupt(&system)?);

            let (moved, forward) = scramble(&system)?;
            let canonical = moved.canonicalise()?;
            table(&format!("{name}-moved"), &moved);
            table(&format!("{name}-canonical"), &canonical.system);
            gauge_table(&name, &format!("{name}-moved"), &forward);
            gauge_table(
                &format!("{name}-moved"),
                &format!("{name}-canonical"),
                &canonical.gauge,
            );
            let lattice = GaugeLattice::new(&system)?;
            print!("lattice {name} {}", lattice.rank());
            for degree in lattice.torsion() {
                print!(" {degree}");
            }
            println!();
        }
    }

    // A fixed linear congruence picks words over all six objects.
    let ring = Arc::clone(toric_twist(Indicator::Positive).ring());
    let mut state = 1_usize;
    for length in [0, 1, 2, 3, 5, 8, 13, 40, 200] {
        let word: Vec<usize> = (0..length)
            .map(|_| {
                state = state * 1103 % 65_537;
                state % ring.rank()
            })
            .collect();
        let counts = ring.count_channels(word.iter().copied())?;
        let text: Vec<String> = word.iter().map(usize::to_string).collect();
        println!("word {}", text.join(" "));
        for total in 0..ring.rank() {
            println!("count {total} {}", counts.get(total)?.to_order());
        }
    }
    println!("end");
    Ok(())
}
