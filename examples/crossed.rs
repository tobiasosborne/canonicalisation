//! Run with `cargo run --example crossed`.
//!
//! Checks both theories of duality defects in the toric code, shows an
//! associator with no crossed braiding, and gauges the symmetry.

use canonicalisation::crossed::models::{
    E, M, NAMES, SIGMA_MINUS, SIGMA_PLUS, Signs, toric_duality, toric_duality_sectors,
};
use canonicalisation::crossed::{CrossedData, CrossedError, ModularData, Phase, gauge};

fn main() -> Result<(), CrossedError> {
    for schur in [false, true] {
        let signs = Signs {
            schur,
            ..Signs::default()
        };
        let sign = if schur { "-1" } else { "+1" };
        println!("Duality defects with Frobenius-Schur indicator {sign}");
        let report = toric_duality(signs).verify();
        println!("{report}");
        assert!(report.holds());

        let sectors = toric_duality_sectors(signs);
        let report = sectors.verify();
        println!("{report}");
        assert!(report.holds());
        for defect in [SIGMA_PLUS, SIGMA_MINUS] {
            let (name, twist) = (NAMES[defect], sectors.twist(defect).exponent());
            println!("Defect {name} has twist exp(2 pi i {twist}/16)");
        }

        let (charges, gauged) = gauge(&sectors)?;
        assert!(gauged.verify().holds());
        println!("Gauging gives {} anyons", gauged.rank());
        for (i, charge) in charges.iter().enumerate() {
            let orbit: Vec<_> = charge.orbit().iter().map(|&a| NAMES[a]).collect();
            let character = match charge.character() {
                Some(phase) if phase == Phase::ONE => "even",
                Some(_) => "odd",
                None => "",
            };
            println!(
                "  {:<5} {character:<5} twist {:>2}/16",
                orbit.join("+"),
                gauged.twist(i).exponent()
            );
        }

        // Pairs are numbered 3a + b with a and b in 1, sigma, psi.
        let ising = ModularData::ising(if schur { 3 } else { 1 }).expect("odd index");
        let pair = if schur {
            ising.conjugate().product(&ising)
        } else {
            ising.product(&ising.conjugate())
        };
        assert!(gauged.matches(&pair, &[0, 8, 4, 2, 6, 1, 7, 3, 5]));
        println!("These data equal those of an Ising theory and its mirror image\n");
    }

    let theory = toric_duality(Signs::default());
    let swap = |x: usize| theory.fusion().act(1, x);
    let swapped = CrossedData::new(
        theory.fusion().clone(),
        |labels| theory.f(labels.map(swap)),
        |a, b, c| theory.r(a, b, c),
        |k, a, b, c| theory.u(k, a, b, c),
        |x, g, h| theory.eta(x, g, h),
    )?;
    let (e, m) = (NAMES[E], NAMES[M]);
    println!("Exchange {e} and {m} in F alone");
    let report = swapped.verify();
    println!("{report}");
    assert!(!report.holds());
    Ok(())
}
