//! Two kinds of SPT and an action-dependent obstruction.
use canonicalisation::pointed::{Basis, Certificate, Group, Phase};

fn emit(name: &str, cert: &Certificate) {
    print!("{name}");
    match cert {
        Certificate::Gauge(values) => {
            for p in values {
                let (n, d) = p.fraction();
                print!(" {n}/{d}");
            }
        }
        Certificate::Obstruction(values) => {
            for z in values {
                print!(" {z}");
            }
        }
    }
    println!();
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let replay = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => false,
        [arg] if arg == "--replay" => true,
        _ => return Err("usage: cargo run --example pointed -- [--replay]".into()),
    };
    let plus = Phase::ZERO;
    let minus = Phase::HALF;
    let v = Group::new((0..4).map(|a| (0..4).map(|b| a ^ b).collect()).collect())?;
    let commuting = v.projective(vec![plus; 16])?;
    // α(g,h) = (-1)^(g₀ h₁), the X and Z projective class.
    let anti = v.projective(
        (0..16)
            .map(|i| {
                if i / 4 % 2 == 1 && i % 4 >= 2 {
                    minus
                } else {
                    plus
                }
            })
            .collect(),
    )?;
    let proof = commuting.compare(&anti)?;
    assert!(matches!(proof, Certificate::Obstruction(_)) && commuting.verify(&anti, &proof)?);
    let g = |degree| Basis { source: 0, degree };
    assert_eq!(anti.compose(g(1), g(2))?, (g(3), minus));
    assert_eq!(anti.compose(g(2), g(1))?, (g(3), plus));
    assert_eq!(anti.stack(&anti)?, commuting);
    if replay {
        emit("klein", &proof);
    } else {
        println!(
            "Klein four [*,*] = {:?}, XY = -YX, square trivial",
            anti.action().internal_hom(0, 0)?
        );
        println!("H² separating cycle  {proof:?}");
    }

    let c = Group::new(vec![vec![0, 1], vec![1, 0]])?;
    let sign = c.projective(vec![plus, plus, plus, minus])?;
    let root = c.projective(vec![plus; 4])?.compare(&sign)?;
    if replay {
        emit("sign", &root)
    } else {
        println!("C₂ projective sign is removable (turns)  {root:?}");
    }
    let mut w = vec![plus; 8];
    w[7] = minus;
    let odd = c.associator(w)?;
    assert_eq!(odd.stack(&odd)?, c.untwisted()?);
    for (name, action) in [("point", c.point()), ("regular", c.regular())] {
        let cert = action.realise(&odd)?;
        assert!(action.verify_realisation(&odd, &cert)?);
        if replay {
            emit(name, &cert)
        } else {
            println!("C₂ odd associator on {name}  {cert:?}");
        }
    }
    Ok(())
}
