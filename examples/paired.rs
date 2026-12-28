use std::error::Error;

use canonicalisation::order::Order;
use canonicalisation::paired::signatures;

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args().skip(1);
    let pair_count = match args.next() {
        Some(value) => value.parse::<usize>()?,
        None => 10,
    };
    if args.next().is_some() {
        return Err("usage: cargo run --example paired -- [pairs-per-side]".into());
    }

    let classes = signatures(pair_count)?;
    let port_count = 2 * pair_count;
    let labelled_total: Order = (1..=port_count).product();

    let mut unsigned = 0;
    let mut surviving = 0;
    let mut connected = 0;
    let mut connected_surviving = 0;
    let mut orbit_total = Order::zero();
    for signature in classes {
        let survives = usize::from(signature.survives());
        unsigned += 1;
        surviving += survives;
        if signature.parts().len() == 1 {
            connected += 1;
            connected_surviving += survives;
        }
        orbit_total += &signature.exact_orbit_size();
    }
    if orbit_total != labelled_total {
        return Err(format!("orbit sum is {orbit_total}, expected {labelled_total}").into());
    }

    println!("{pair_count} pairs per side");
    println!("Unsigned classes: {unsigned}");
    println!("Surviving classes: {surviving}");
    println!("Connected classes: {connected} ({connected_surviving} surviving)");
    println!("Labelled orbit sizes sum to {port_count}! = {orbit_total}");
    Ok(())
}
