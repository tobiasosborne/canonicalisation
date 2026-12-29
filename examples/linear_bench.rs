//! Time quotients by sparse equations and write one CSV row per system.
//!
//! `cargo run --release --example linear_bench -- [family size]...`
//!
//! With `--write family size` it writes the equations instead, for use with
//! `canon-linear` and other programs.

use canonicalisation::linear::{System, Vector, verify, write_system};
use std::collections::BTreeMap;
use std::env;
use std::hint::black_box;
use std::io::{self, BufWriter, Write};
use std::time::{Duration, Instant};

/// Marsaglia's xorshift generator.
struct Noise(u64);

impl Noise {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((u128::from(self.0) * bound as u128) >> 64) as usize
    }

    fn coefficient(&mut self, size: usize) -> i64 {
        let value = 1 + self.below(size) as i64;
        if self.below(2) == 0 { value } else { -value }
    }
}

/// Partners of `2 * pairs` points on a line.
fn matchings(pairs: usize) -> Vec<Vec<usize>> {
    fn extend(partner: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        let free = partner.len();
        let Some(i) = partner.iter().position(|&p| p == free) else {
            out.push(partner.clone());
            return;
        };
        for j in i + 1..free {
            if partner[j] == free {
                (partner[i], partner[j]) = (j, i);
                extend(partner, out);
                (partner[i], partner[j]) = (free, free);
            }
        }
    }
    let mut out = Vec::new();
    extend(&mut vec![2 * pairs; 2 * pairs], &mut out);
    out
}

/// Pairs of chords `(a, c)` and `(b, d)` with `a < b < c < d`.
fn crossings(partner: &[usize]) -> Vec<[usize; 4]> {
    let mut out = Vec::new();
    for (a, &c) in partner.iter().enumerate() {
        for (b, &d) in partner.iter().enumerate().take(c).skip(a + 1) {
            if d > c {
                out.push([a, b, c, d]);
            }
        }
    }
    out
}

fn rejoin(partner: &[usize], pairs: [(usize, usize); 2]) -> Vec<usize> {
    let mut result = partner.to_vec();
    for (i, j) in pairs {
        (result[i], result[j]) = (j, i);
    }
    result
}

/// Products of `n` spinor brackets. Every crossing gives one Schouten
/// identity <ac><bd> = <ab><cd> + <ad><bc>. The products without crossings
/// form a basis, so the dimension is a Catalan number.
pub fn schouten(n: usize) -> System {
    let mut words = matchings(n);
    words.sort_by_cached_key(|word| crossings(word).len());
    let index: BTreeMap<_, _> = words.iter().cloned().zip(0..).collect();
    let mut system = System::new(words.len());
    for (i, word) in words.iter().enumerate() {
        for [a, b, c, d] in crossings(word) {
            let first = index[&rejoin(word, [(a, b), (c, d)])];
            let second = index[&rejoin(word, [(a, d), (b, c)])];
            let row = Vector::new([(i, 1), (first, -1), (second, -1)]);
            system.push(&row).expect("a valid column");
        }
    }
    system
}

/// Equations between nearby columns, as from local rewriting identities.
fn local(columns: usize) -> System {
    let mut noise = Noise(0x10ca1);
    let mut system = System::new(columns);
    for _ in 0..4 * columns {
        let base = noise.below(columns);
        let terms = 3 + noise.below(4);
        let row: Vec<_> = (0..terms)
            .map(|_| ((base + noise.below(12)) % columns, noise.coefficient(2)))
            .collect();
        system.push(&Vector::new(row)).expect("a valid column");
    }
    system
}

/// Half as many equations as columns, each with four terms anywhere.
fn scattered(columns: usize) -> System {
    let mut noise = Noise(0x5ca77e5ed);
    let mut system = System::new(columns);
    for _ in 0..columns / 2 {
        let row = [0; 4].map(|_| (noise.below(columns), noise.coefficient(2)));
        system.push(&Vector::new(row)).expect("a valid column");
    }
    system
}

/// A dense square system with one more column and single-digit entries.
fn dense(rows: usize) -> System {
    let mut noise = Noise(0xde45e);
    let mut system = System::new(rows + 1);
    for _ in 0..rows {
        let row = (0..=rows).map(|c| (c, noise.coefficient(9)));
        system.push(&row.collect()).expect("a valid column");
    }
    system
}

fn milliseconds(time: Duration) -> f64 {
    time.as_secs_f64() * 1e3
}

fn build(family: &str, size: &str) -> System {
    let size = size.parse().expect("a natural size");
    match family {
        "schouten" => schouten(size),
        "local" => local(size),
        "scattered" => scattered(size),
        "dense" => dense(size),
        _ => panic!("unknown family {family}"),
    }
}

fn measure(family: &str, size: &str) {
    let system = build(family, size);
    let start = Instant::now();
    let quotient = black_box(system.solve());
    let solved = start.elapsed();
    let start = Instant::now();
    let ranks = verify(&system, quotient.certificate()).expect("a valid certificate");
    let verified = start.elapsed();
    let terms = quotient
        .certificate()
        .stages
        .iter()
        .flatten()
        .flat_map(|rule| rule.value.terms());
    let (count, bits) = terms.fold((0, 0), |(count, bits), (_, value)| {
        let size = value.numerator().bits().max(value.denominator().bits());
        (count + 1, bits.max(size))
    });
    println!(
        "{family},{size},{},{},{},{},{},{count},{bits},{:.3},{:.3}",
        system.columns(),
        system.rows(),
        system.entries(),
        ranks.last().expect("a stage"),
        system.columns() - quotient.rank(),
        milliseconds(solved),
        milliseconds(verified),
    );
}

fn main() {
    let args: Vec<_> = env::args().skip(1).collect();
    let mut args: Vec<&str> = args.iter().map(String::as_str).collect();
    if let ["--write", family, size] = args[..] {
        let mut output = BufWriter::new(io::stdout().lock());
        let written = write_system(&mut output, &build(family, size));
        written.and_then(|()| output.flush()).expect("open output");
        return;
    }
    if args.is_empty() {
        args = "schouten 5 schouten 6 local 3000 local 30000 scattered 1000 dense 60"
            .split(' ')
            .collect();
    }
    println!(
        "family,size,columns,rows,entries,rank,dimension,rule_terms,coefficient_bits,solve_ms,verify_ms"
    );
    for pair in args.chunks(2) {
        let [family, size] = pair else {
            panic!("expected a size after {}", pair[0]);
        };
        measure(family, size);
    }
}
