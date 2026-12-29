use canonicalisation::quartic::visit;
fn main() {
    let n: usize = std::env::args().nth(1).unwrap().parse().unwrap();
    let mut count = 0;
    let mut connected = 0;
    let mut mass = 0;
    visit(n, |g| {
        count += 1;
        connected += usize::from(g.components() == 1);
        mass += g.orbit_size();
    })
    .unwrap();
    println!("{n} {count} {connected} {mass}");
    assert_eq!(mass, (1..4 * n as u128).step_by(2).product());
}
