//! Times joins of analysed parts against analyses of the whole network.
//!
//! ```sh
//! cargo run --release --example components_parts_bench -- tree LEAVES VERTICES SAMPLES
//! cargo run --release --example components_parts_bench -- chain LEAVES 1 SAMPLES
//! cargo run --release --example components_parts_bench -- double LEVELS 1 SAMPLES
//! ```
//!
//! stdout is CSV with one row for each step. `tree` joins different random
//! cubic graphs with four open legs in a balanced tree. The step `change`
//! replaces one leaf. `whole` analyses the expanded network with its cuts and
//! must find the same order. `chain` adds one Riemann tensor at a time and
//! `double` joins a chain with itself.

use std::env;
use std::time::Instant;

use canonicalisation::network::components::{Assembly, Catalogue, Composer, Part};
use canonicalisation::network::open::{Boundary, OpenKind, PortType};
use canonicalisation::network::{Exchange, Port, SlotGenerator};

const BUDGET: usize = 10_000_000;

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % bound
    }
}

fn kind(name: &str, slots: usize, moves: &[(&[usize], bool)]) -> OpenKind {
    let generator = |&(images, negative): &(&[usize], bool)| SlotGenerator {
        pushforward: images.to_vec(),
        negative,
    };
    OpenKind {
        name: name.into(),
        slots: vec![PortType::self_dual("x"); slots],
        slot_generators: moves.iter().map(generator).collect(),
        exchange: Exchange::Exchangeable { negative: false },
    }
}

/// A random cubic graph in which four vertices keep an open leg.
fn cubic(vertices: usize, random: &mut Random) -> Assembly {
    let vertex = kind("v", 3, &[(&[1, 0, 2], false), (&[0, 2, 1], false)]);
    let mut network = Assembly::new(vec![vertex], Boundary::Free).unwrap();
    let mut order: Vec<_> = (0..vertices).collect();
    for last in (1..vertices).rev() {
        order.swap(last, random.below(last + 1));
    }
    for _ in 0..vertices {
        network.add("v").unwrap();
    }
    for index in 0..vertices {
        let next = Port::new((index + 1) % vertices, 1);
        network.join(Port::new(index, 0), next).unwrap();
    }
    for pair in order[4..].chunks_exact(2) {
        let ends = [pair[0], pair[1]].map(|vertex| Port::new(vertex, 2));
        network.join(ends[0], ends[1]).unwrap();
    }
    network
}

fn riemann() -> Assembly {
    let moves: [(&[usize], bool); 3] = [
        (&[1, 0, 2, 3], true),
        (&[0, 1, 3, 2], true),
        (&[2, 3, 0, 1], false),
    ];
    let mut network = Assembly::new(vec![kind("R", 4, &moves)], Boundary::Free).unwrap();
    network.add("R").unwrap();
    network
}

fn join_all(composer: &mut Composer, parts: &[Part]) -> Part {
    let mut level = parts.to_vec();
    while level.len() > 1 {
        level = level
            .chunks(2)
            .map(|pair| match pair {
                [a, b] => composer.join(a, b, &[(0, 1), (3, 2)], BUDGET).unwrap(),
                rest => rest[0].clone(),
            })
            .collect();
    }
    level.remove(0)
}

struct Report<'a> {
    case: [&'a str; 3],
    sample: usize,
}

impl Report<'_> {
    fn row(&self, part: &Part, step: &str, start: Instant, searches: usize) {
        let time = start.elapsed().as_micros();
        let [name, size, vertices] = self.case;
        let (ports, sample) = (part.size()[2], self.sample);
        println!("{name},{size},{vertices},{ports},{sample},{step},{time},{searches}");
    }
}

/// Analyses the expanded network and compares the order.
fn whole(report: &Report<'_>, composer: &Composer, part: &Part) {
    if part.size()[2] > 1 << 22 {
        return;
    }
    let start = Instant::now();
    let (mut network, _) = composer.expand(part, 1 << 22).unwrap();
    report.row(part, "expand", start, 0);
    let start = Instant::now();
    let mut catalogue = Catalogue::new();
    let order = network.analyse(&mut catalogue, BUDGET).unwrap().order();
    report.row(part, "whole", start, catalogue.stats().searched);
    assert_eq!(order, part.order(), "both ways find the same order");
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    let [name, size, vertices, samples] = &args[..] else {
        panic!("usage: components_parts_bench FAMILY SIZE VERTICES SAMPLES");
    };
    let case = [name.as_str(), size, vertices];
    let number = |text: &str| text.parse::<usize>().unwrap();
    let mut random = Random(0x5eed_0603);
    println!("family,size,vertices,ports,sample,step,us,searches");
    for sample in 0..number(samples) {
        let report = Report { case, sample };
        let mut composer = Composer::new();
        match case[0] {
            "tree" => {
                let mut leaves: Vec<_> = (0..number(size))
                    .map(|_| cubic(number(vertices), &mut random))
                    .collect();
                let changed = cubic(number(vertices), &mut random);
                let start = Instant::now();
                let mut parts: Vec<_> = leaves
                    .drain(..)
                    .map(|leaf| composer.leaf(leaf, BUDGET).unwrap())
                    .collect();
                let searches = composer.catalogue().stats().searched;
                report.row(&parts[0], "leaves", start, searches);
                let start = Instant::now();
                let part = join_all(&mut composer, &parts);
                let joins = composer.stats().searched;
                report.row(&part, "joins", start, joins);
                whole(&report, &composer, &part);

                let start = Instant::now();
                let place = parts.len() / 3;
                parts[place] = composer.leaf(changed, BUDGET).unwrap();
                let part = join_all(&mut composer, &parts);
                report.row(&part, "change", start, composer.stats().searched - joins);
                whole(&report, &composer, &part);
            }
            "chain" => {
                let start = Instant::now();
                let leaf = composer.leaf(riemann(), BUDGET).unwrap();
                let mut part = leaf.clone();
                for _ in 1..number(size) {
                    part = composer
                        .join(&part, &leaf, &[(2, 0), (3, 1)], BUDGET)
                        .unwrap();
                }
                report.row(&part, "joins", start, composer.stats().searched);
                whole(&report, &composer, &part);
            }
            "double" => {
                let start = Instant::now();
                let mut part = composer.leaf(riemann(), BUDGET).unwrap();
                for _ in 0..number(size) {
                    part = composer
                        .join(&part, &part, &[(2, 0), (3, 1)], BUDGET)
                        .unwrap();
                }
                report.row(&part, "joins", start, composer.stats().searched);
                whole(&report, &composer, &part);
            }
            _ => panic!("unknown family {name}"),
        }
    }
}
