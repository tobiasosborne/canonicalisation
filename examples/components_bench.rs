//! Times component analyses of generated networks.
//!
//! ```sh
//! cargo run --release --example components_bench -- FAMILY SIZE SAMPLES [dense]
//! ```
//!
//! stdout is CSV with one row for each sample. Every sample scrambles the
//! network by a random permitted move, so no numbering repeats by accident. The
//! rows state the symmetry order for comparison. With `dense` the same network
//! is also given to the coset search on all ports.

use std::env;
use std::time::Instant;

use canonicalisation::network::components::{Assembly, Catalogue};
use canonicalisation::network::open::{Boundary, OpenKind, OpenNetwork, PortType};
use canonicalisation::network::{Exchange, Port, SlotGenerator, Wire};

const BUDGET: usize = 10_000_000;

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % bound
    }

    fn shuffle<T>(&mut self, items: &mut [T]) {
        for last in (1..items.len()).rev() {
            items.swap(last, self.below(last + 1));
        }
    }
}

/// A vertex with interchangeable slots.
fn vertex(degree: usize) -> OpenKind {
    let swap = |slot: usize| {
        let mut pushforward: Vec<_> = (0..degree).collect();
        pushforward.swap(slot, slot + 1);
        SlotGenerator {
            pushforward,
            negative: false,
        }
    };
    OpenKind {
        name: format!("v{degree}"),
        slots: vec![PortType::self_dual("x"); degree],
        slot_generators: (1..degree).map(|slot| swap(slot - 1)).collect(),
        exchange: Exchange::Exchangeable { negative: false },
    }
}

/// A graph as a list of edges. Free slots are not used.
type Graph = (usize, Vec<(usize, usize)>);

/// Builds the network of a graph with its vertices and slots in random order.
fn scrambled((vertices, edges): &Graph, random: &mut Random) -> OpenNetwork {
    let mut names: Vec<_> = (0..*vertices).collect();
    random.shuffle(&mut names);
    let mut degrees = vec![0; *vertices];
    for &(a, b) in edges {
        degrees[names[a]] += 1;
        degrees[names[b]] += 1;
    }
    let mut slots: Vec<Vec<usize>> = degrees.iter().map(|&d| (0..d).collect()).collect();
    for list in &mut slots {
        random.shuffle(list);
    }
    let mut kinds: Vec<_> = degrees.clone();
    kinds.sort_unstable();
    kinds.dedup();
    let labels: Vec<_> = degrees.iter().map(|degree| format!("v{degree}")).collect();
    let factors: Vec<_> = labels.iter().map(String::as_str).collect();
    let mut port = |vertex: usize| {
        let vertex = names[vertex];
        Port::new(vertex, slots[vertex].pop().expect("degrees were counted"))
    };
    let wires: Vec<_> = edges
        .iter()
        .map(|&(a, b)| Wire::Internal(port(a), port(b)))
        .collect();
    OpenNetwork::new(kinds.into_iter().map(vertex).collect(), &factors, 0, &wires)
        .expect("the graph is valid")
}

fn random_regular(vertices: usize, degree: usize, random: &mut Random) -> Graph {
    // Joins a random Hamiltonian cycle with matchings, so it is connected.
    let mut order: Vec<_> = (0..vertices).collect();
    let mut edges = Vec::new();
    random.shuffle(&mut order);
    for index in 0..vertices {
        edges.push((order[index], order[(index + 1) % vertices]));
    }
    for _ in 2..degree {
        random.shuffle(&mut order);
        edges.extend(order.chunks_exact(2).map(|pair| (pair[0], pair[1])));
    }
    (vertices, edges)
}

fn union(parts: &[Graph]) -> Graph {
    let mut result = (0, Vec::new());
    for (vertices, edges) in parts {
        let from = result.0;
        result
            .1
            .extend(edges.iter().map(|(a, b)| (a + from, b + from)));
        result.0 += vertices;
    }
    result
}

/// The points of a grid with wrapped coordinates.
fn torus(sides: &[usize]) -> Graph {
    let count = sides.iter().product();
    let mut edges = Vec::new();
    for point in 0..count {
        let mut stride = 1;
        for &side in sides {
            let at = point / stride % side;
            edges.push((point, point - at * stride + (at + 1) % side * stride));
            stride *= side;
        }
    }
    (count, edges)
}

/// Vertices are points of a square of side `side`. Neighbours share a row, a
/// column or, for the Latin square of a cyclic group, a symbol.
fn latin(side: usize) -> Graph {
    let mut edges = Vec::new();
    for a in 0..side * side {
        for b in 0..a {
            let ((r, c), (s, d)) = ((a / side, a % side), (b / side, b % side));
            if r == s || c == d || (r + c) % side == (s + d) % side {
                edges.push((a, b));
            }
        }
    }
    (side * side, edges)
}

/// The Cai-Fürer-Immerman construction over a graph, twisted at one edge.
fn cfi((vertices, base): &Graph, twist: bool) -> Graph {
    let mut incident: Vec<Vec<usize>> = vec![Vec::new(); *vertices];
    for (edge, &(a, b)) in base.iter().enumerate() {
        incident[a].push(edge);
        incident[b].push(edge);
    }
    // Two outer vertices for each vertex and incident edge.
    let mut count = 0;
    let mut edges = Vec::new();
    let mut outer = vec![Vec::new(); base.len()];
    for list in &incident {
        let first = count;
        count += 2 * list.len();
        for (place, &edge) in list.iter().enumerate() {
            outer[edge].push(first + 2 * place);
        }
        for subset in 0..1usize << list.len() {
            if subset.count_ones() % 2 == 0 {
                for place in 0..list.len() {
                    edges.push((count, first + 2 * place + (subset >> place & 1)));
                }
                count += 1;
            }
        }
    }
    for (edge, ends) in outer.iter().enumerate() {
        let flip = usize::from(twist && edge == 0);
        for value in 0..2 {
            edges.push((ends[0] + value, ends[1] + (value ^ flip)));
        }
    }
    (count, edges)
}

fn family(name: &str, size: usize, random: &mut Random) -> Graph {
    match name {
        "ring" => torus(&[size]),
        "cubic" => random_regular(size, 3, random),
        "quartic" => random_regular(size, 4, random),
        "torus" => torus(&[size, size]),
        "cube" => torus(&vec![4; size]),
        "latin" => latin(size),
        "cfi" => cfi(&random_regular(size, 3, random), true),
        "star" => (size + 1, (1..=size).map(|leaf| (0, leaf)).collect()),
        "tree" => (
            size,
            (1..size).map(|child| ((child - 1) / 2, child)).collect(),
        ),
        // A ring in which every second line is double.
        "bubbles" => {
            let ring = torus(&[2 * size]).1;
            let double = (0..size).map(|i| (2 * i, 2 * i + 1));
            (2 * size, ring.into_iter().chain(double).collect())
        }
        // Copies of one random cubic graph with twenty vertices.
        "copies" => {
            let part = random_regular(20, 3, random);
            union(&vec![part; size])
        }
        // Copies of eight random cubic graphs with sixteen vertices.
        "mixture" => {
            let parts: Vec<_> = (0..8).map(|_| random_regular(16, 3, random)).collect();
            union(&(0..size).map(|i| parts[i % 8].clone()).collect::<Vec<_>>())
        }
        _ => panic!("unknown family {name}"),
    }
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    let [name, size, samples, rest @ ..] = &args[..] else {
        panic!("usage: components_bench FAMILY SIZE SAMPLES [dense]");
    };
    let (size, samples) = (size.parse().unwrap(), samples.parse::<usize>().unwrap());
    println!("family,size,ports,sample,engine,build_us,analyse_us,nodes,components,classes,order");
    let graph = family(name, size, &mut Random(0x5eed_0601));
    let mut random = Random(0x5eed_0602);
    let mut known = None;
    for sample in 0..samples {
        let network = scrambled(&graph, &mut random);
        let ports = network.shape().ports;
        let start = Instant::now();
        let mut assembly = Assembly::from_network(&network, Boundary::Free).unwrap();
        let build = start.elapsed().as_micros();
        let start = Instant::now();
        let mut catalogue = Catalogue::new();
        let analysis = assembly.analyse(&mut catalogue, BUDGET).unwrap();
        let time = start.elapsed().as_micros();
        let form = analysis.form();
        let order = analysis.order();
        println!(
            "{name},{size},{ports},{sample},components,{build},{time},{},{},{},{order}",
            catalogue.stats().nodes,
            analysis.component_count(),
            form.entries().len(),
        );
        if rest.iter().any(|arg| arg == "dense") {
            let start = Instant::now();
            let reference = network.analyse(Boundary::Free, BUDGET).unwrap();
            let time = start.elapsed().as_micros();
            assert_eq!(order.expand(), reference.symmetry().order());
            println!(
                "{name},{size},{ports},{sample},dense,0,{time},{},,,{order}",
                reference.stats().visited
            );
        }
        assert!(
            known.as_ref().is_none_or(|known| *known == form),
            "scrambling changed the form"
        );
        known = Some(form);
    }
}
