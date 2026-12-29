//! Run with `cargo bench --locked --bench coset`. It times three calls on the
//! same action where they apply: `coset`, `certify` and `blocks`. The plain
//! orbit search `orbit` is included if the signed orbit is small.
//!
//! Every call includes validation and destruction of the result. Writing a
//! certificate, parsing and Lean replay are not included. Each fixture is
//! checked before timing, against sorting or a second scrambled input.
//!
//! With `-- --write <folder>` it writes the actions as `action-v1` files and
//! measures nothing. `canon-coset` and `canon-check` can then process them.
//!
//! stdout is CSV with one row per batch, holding its mean time per call. The
//! median and nearest-rank p95 are taken over the batches of a case.

use std::env;
use std::fs::File;
use std::hint::black_box;
use std::io::{self, BufWriter, Write};
use std::path::Path;
use std::time::{Duration, Instant};

use canonicalisation::blocks::{self, Shape};
use canonicalisation::protocol::write_action;
use canonicalisation::{Canonicalisation, CanonicalisationError, Generator, Sign};
use canonicalisation::{canonicalise, coset};

const SAMPLE_COUNT: usize = 21;
const TARGET_BATCH_TIME: Duration = Duration::from_millis(5);
const NODE_BUDGET: usize = 1_000_000;

struct Random(u64);

impl Random {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % bound
    }

    fn shuffled(&mut self, size: usize) -> Vec<usize> {
        let mut images: Vec<_> = (0..size).collect();
        for last in (1..size).rev() {
            images.swap(last, self.below(last + 1));
        }
        images
    }
}

struct Fixture {
    name: String,
    input: Vec<usize>,
    label_count: usize,
    generators: Vec<Generator>,
    /// The same symmetries as a block shape, if they act on positions only.
    shape: Option<Shape>,
    /// The largest signed orbit for which the plain search is timed.
    orbit_budget: usize,
}

/// One tensor per vertex, with its slots joined in pairs by a random matching.
/// Half-edges name both positions and labels, so moves act on both alike.
fn network(name: &str, vertex: &Shape, vertices: usize, orbit_budget: usize) -> Fixture {
    let shape = vertex.clone().copies(vertices, false);
    let ports = shape.width().unwrap();
    let mut random = Random(0x5eed_0401);
    let mut input = vec![0; ports];
    for ends in random.shuffled(ports).chunks(2) {
        input[ends[0]] = ends[1];
        input[ends[1]] = ends[0];
    }
    let mut generators = shape.generators(ports).unwrap();
    for generator in &mut generators {
        for (output, &source) in generator.positions.iter().enumerate() {
            generator.labels[source] = output;
        }
    }
    Fixture {
        name: format!("{name}_{vertices}"),
        input,
        label_count: ports,
        generators,
        shape: None,
        orbit_budget,
    }
}

/// Free slots at both ends of a wiring, with one end antisymmetric.
fn gluing(ports: usize) -> Fixture {
    let mut generators = Shape::slots(ports, true).generators(ports).unwrap();
    for swap in Shape::slots(ports, false).generators(ports).unwrap() {
        generators.push(Generator {
            negative: false,
            positions: swap.labels,
            labels: swap.positions,
        });
    }
    Fixture {
        name: format!("gluing_{ports}"),
        input: Random(0x5eed_0402).shuffled(ports),
        label_count: ports,
        generators,
        shape: None,
        orbit_budget: if ports <= 6 { 1_440 } else { 0 },
    }
}

/// Moves of positions only, with random labels.
fn product(name: &str, shape: Shape, label_count: usize, general: bool) -> Fixture {
    let mut random = Random(0x5eed_0403);
    let width = shape.width().unwrap();
    Fixture {
        name: name.into(),
        input: (0..width).map(|_| random.below(label_count)).collect(),
        label_count,
        generators: if general {
            shape.generators(label_count).unwrap()
        } else {
            Vec::new()
        },
        shape: Some(shape),
        orbit_budget: 0,
    }
}

impl Fixture {
    /// Applies random generators, returning the word and the sign.
    fn scramble(&self) -> (Vec<usize>, bool) {
        let mut random = Random(0x5eed_0404);
        let mut word = self.input.clone();
        let mut negative = false;
        for _ in 0..4 * self.generators.len() {
            let generator = &self.generators[random.below(self.generators.len())];
            word = generator
                .positions
                .iter()
                .map(|&source| generator.labels[word[source]])
                .collect();
            negative ^= generator.negative;
        }
        (word, negative)
    }

    fn verify(&self) {
        let name = &self.name;
        let blocks = self
            .shape
            .as_ref()
            .map(|shape| blocks::canonicalise(&self.input, shape, NODE_BUDGET).unwrap());
        if self.generators.is_empty() {
            return;
        }
        let run = |input: &[usize]| {
            coset::canonicalise(input, self.label_count, &self.generators, NODE_BUDGET).unwrap()
        };
        let result = run(&self.input);
        let (word, negative) = self.scramble();
        let other = run(&word);
        assert_eq!(result.word(), other.word(), "{name}");
        let expected = match (other.sign(), negative) {
            (Sign::Positive, true) => Sign::Negative,
            (Sign::Negative, true) => Sign::Positive,
            (sign, _) => sign,
        };
        assert_eq!(result.sign(), expected, "{name}");
        assert_eq!(result.stabiliser_order(), other.stabiliser_order());
        if let Some(blocks) = blocks {
            assert_eq!(blocks.word(), result.word(), "{name}");
            assert_eq!(blocks.sign(), result.sign(), "{name}");
            assert_eq!(blocks.group_order(), result.group_order(), "{name}");
            assert_eq!(blocks.stabiliser_order(), result.stabiliser_order());
        }
        if name.starts_with("gluing") {
            assert!(result.word().iter().copied().eq(0..self.input.len()));
            assert_eq!(result.sign(), Sign::Zero, "{name}");
        }
        if self.orbit_budget > 0 {
            let orbit = self.search_orbit().unwrap();
            assert_eq!(orbit.word(), result.word(), "{name}");
            assert_eq!(orbit.sign(), result.sign(), "{name}");
        }
    }

    fn search_orbit(&self) -> Result<Canonicalisation, CanonicalisationError> {
        canonicalise(
            black_box(&self.input),
            black_box(self.label_count),
            black_box(&self.generators),
            black_box(self.orbit_budget),
        )
    }
}

fn time(calls: usize, call: &dyn Fn()) -> Duration {
    let start = Instant::now();
    for _ in 0..calls {
        call();
    }
    start.elapsed()
}

fn measure(out: &mut impl Write, case: &str, method: &str, call: &dyn Fn()) -> io::Result<()> {
    let mut calls = 1;
    while calls < 1 << 16 && time(calls, call) < TARGET_BATCH_TIME {
        calls *= 2;
    }
    let samples: Vec<f64> = (0..SAMPLE_COUNT)
        .map(|_| time(calls, call).as_nanos() as f64 / calls as f64)
        .collect();
    let mut sorted = samples.clone();
    sorted.sort_by(f64::total_cmp);
    let median = sorted[SAMPLE_COUNT / 2];
    let p95 = sorted[(SAMPLE_COUNT * 95).div_ceil(100) - 1];
    for (index, sample) in samples.iter().enumerate() {
        writeln!(
            out,
            "{case},{method},{index},{calls},{sample:.0},{median:.0},{p95:.0}"
        )?;
    }
    out.flush()
}

fn main() -> io::Result<()> {
    let slots = Shape::slots(4, false);
    let riemann = Shape::slots(2, true).copies(2, false);
    let fixtures = [
        network("quartic", &slots, 2, 1_152),
        network("quartic", &slots, 4, 0),
        network("quartic", &slots, 8, 0),
        network("quartic", &slots, 12, 0),
        network("riemann", &riemann, 6, 0),
        network("riemann", &riemann, 12, 0),
        gluing(6),
        gluing(16),
        gluing(64),
        product("symmetric_64", Shape::slots(64, false), 64, true),
        product("antisymmetric_64", Shape::slots(64, true), 1_000, true),
        product(
            "riemann_product_12",
            riemann.clone().copies(12, false),
            24,
            true,
        ),
        product(
            "riemann_product_10000",
            riemann.copies(10_000, false),
            1_000,
            false,
        ),
    ];
    if let Some(folder) = env::args_os().skip_while(|arg| arg != "--write").nth(1) {
        for fixture in fixtures.iter().filter(|case| !case.generators.is_empty()) {
            let path = Path::new(&folder).join(format!("{}.action", fixture.name));
            write_action(
                &mut BufWriter::new(File::create(path)?),
                &fixture.input,
                fixture.label_count,
                &fixture.generators,
            )?;
        }
        return Ok(());
    }
    let mut out = io::stdout().lock();
    writeln!(out, "case,method,sample,calls,mean_ns,median_ns,p95_ns")?;
    for fixture in &fixtures {
        fixture.verify();
        let Fixture {
            name,
            input,
            label_count,
            generators,
            shape,
            orbit_budget,
        } = fixture;
        if !generators.is_empty() {
            measure(&mut out, name, "coset", &|| {
                let action = black_box((input, *label_count, generators));
                black_box(coset::canonicalise(
                    action.0,
                    action.1,
                    action.2,
                    NODE_BUDGET,
                ))
                .unwrap();
            })?;
            measure(&mut out, name, "certify", &|| {
                let action = black_box((input, *label_count, generators));
                black_box(coset::certify(action.0, action.1, action.2, NODE_BUDGET)).unwrap();
            })?;
        }
        if let Some(shape) = shape {
            measure(&mut out, name, "blocks", &|| {
                let action = black_box((input, shape));
                black_box(blocks::canonicalise(action.0, action.1, NODE_BUDGET)).unwrap();
            })?;
        }
        if *orbit_budget > 0 {
            measure(&mut out, name, "orbit", &|| {
                black_box(fixture.search_orbit()).unwrap();
            })?;
        }
    }
    Ok(())
}
