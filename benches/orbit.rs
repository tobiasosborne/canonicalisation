//! Run with `cargo bench --locked --bench orbit`. Each call includes action
//! validation, search, certificate construction and result destruction. The
//! benchmark builds and checks in-memory fixtures before timing. It does not
//! measure parsing or Lean verification.
//!
//! stdout is CSV with one row per measured batch. The median and nearest-rank p95
//! are per-case statistics over batch mean times, repeated on each row. Group
//! orders are exact expressions for the generated group of signed permutations
//! before acting on the input word.

use std::hint::black_box;
use std::io::{self, Write};
use std::time::{Duration, Instant};

use canonicalisation::{Generator, Sign, canonicalise};

const SAMPLE_COUNT: usize = 21;
const TARGET_BATCH_TIME: Duration = Duration::from_millis(5);
const MAX_BATCH_CALLS: usize = 1 << 16;

struct Fixture {
    name: &'static str,
    input: Vec<usize>,
    label_count: usize,
    generators: Vec<Generator>,
    signed_group_order: &'static str,
    expected_orbit_size: usize,
    expected_sign: Sign,
    expected_word: Vec<usize>,
}

impl Fixture {
    fn verify(&self) {
        let result = canonicalise(
            &self.input,
            self.label_count,
            &self.generators,
            self.expected_orbit_size,
        )
        .unwrap_or_else(|error| panic!("{}: {error}", self.name));
        assert_eq!(
            result.signed_orbit_len(),
            self.expected_orbit_size,
            "{}",
            self.name
        );
        assert_eq!(result.sign(), self.expected_sign, "{}", self.name);
        assert_eq!(
            result.word(),
            self.expected_word.as_slice(),
            "{}",
            self.name
        );
    }

    fn time_batch(&self, calls: usize) -> Duration {
        let start = Instant::now();
        for _ in 0..calls {
            let result = canonicalise(
                black_box(self.input.as_slice()),
                black_box(self.label_count),
                black_box(self.generators.as_slice()),
                black_box(self.expected_orbit_size),
            );
            drop(black_box(result));
        }
        start.elapsed()
    }
}

fn adjacent_swaps(size: usize) -> impl Iterator<Item = Vec<usize>> {
    (1..size).map(move |right| {
        let mut permutation: Vec<_> = (0..size).collect();
        permutation.swap(right - 1, right);
        permutation
    })
}

fn identical_slots(negative: bool) -> Fixture {
    const SLOTS: usize = 64;

    // The slot permutations generate S_64. With negative swaps, each permutation
    // has its parity sign. All permutations fix the word of identical labels.
    let (name, expected_orbit_size, expected_sign) = if negative {
        ("identical_slots_64_signed", 2, Sign::Zero)
    } else {
        ("identical_slots_64_unsigned", 1, Sign::Positive)
    };
    Fixture {
        name,
        input: vec![0; SLOTS],
        label_count: 1,
        generators: adjacent_swaps(SLOTS)
            .map(|positions| Generator {
                negative,
                positions,
                labels: vec![0],
            })
            .collect(),
        signed_group_order: "64!",
        expected_orbit_size,
        expected_sign,
        expected_word: vec![0; SLOTS],
    }
}

fn signed_cycle() -> Fixture {
    const SLOTS: usize = 32;

    let mut input = vec![0; SLOTS];
    input[0] = 1;
    let mut expected_word = vec![0; SLOTS];
    expected_word[SLOTS - 1] = 1;
    // One left rotation yields the minimum and flips its sign. A full cycle
    // takes 32 steps, returning the marker and sign to their original state.
    Fixture {
        name: "single_marker_cycle_32_signed",
        input,
        label_count: 2,
        generators: vec![Generator {
            negative: true,
            positions: (1..SLOTS).chain([0]).collect(),
            labels: vec![0, 1],
        }],
        signed_group_order: "32",
        expected_orbit_size: 32,
        expected_sign: Sign::Negative,
        expected_word,
    }
}

fn gluing(position_negative: bool) -> Fixture {
    const PORTS: usize = 5;

    // Independent position and label swaps generate S_5 × S_5. Together they
    // reach all 5! words. Swapping the same two ports on both sides fixes the
    // identity word and flips its sign in the one-sided antisymmetric case.
    let (name, expected_orbit_size, expected_sign) = if position_negative {
        ("gluing_5_position_antisymmetric", 240, Sign::Zero)
    } else {
        ("gluing_5_unsigned", 120, Sign::Positive)
    };
    let identity: Vec<_> = (0..PORTS).collect();
    let position_generators = adjacent_swaps(PORTS).map(|positions| Generator {
        negative: position_negative,
        positions,
        labels: identity.clone(),
    });
    let label_generators = adjacent_swaps(PORTS).map(|labels| Generator {
        negative: false,
        positions: identity.clone(),
        labels,
    });
    Fixture {
        name,
        input: (0..PORTS).rev().collect(),
        label_count: PORTS,
        generators: position_generators.chain(label_generators).collect(),
        signed_group_order: "5!^2",
        expected_orbit_size,
        expected_sign,
        expected_word: identity,
    }
}

fn measure(fixture: &Fixture, output: &mut impl Write) -> io::Result<()> {
    // Use the discarded calibration batches for warmup. Timing multiple calls
    // together amortises clock overhead and reduces the effect of clock granularity.
    let mut batch_calls = 16;
    while fixture.time_batch(batch_calls) < TARGET_BATCH_TIME && batch_calls < MAX_BATCH_CALLS {
        batch_calls *= 2;
    }

    let samples: [Duration; SAMPLE_COUNT] =
        std::array::from_fn(|_| fixture.time_batch(batch_calls));
    let mut ranked = samples;
    ranked.sort_unstable();
    let ns_per_call = |elapsed: Duration| elapsed.as_nanos() as f64 / batch_calls as f64;
    let median = ns_per_call(ranked[SAMPLE_COUNT / 2]);
    let p95 = ns_per_call(ranked[(SAMPLE_COUNT * 95).div_ceil(100) - 1]);

    for (index, elapsed) in samples.into_iter().enumerate() {
        writeln!(
            output,
            "{},{},{},{},{},{},{:?},{},{batch_calls},{},{:.3},{median:.3},{p95:.3}",
            fixture.name,
            fixture.input.len(),
            fixture.label_count,
            fixture.generators.len(),
            fixture.signed_group_order,
            fixture.expected_orbit_size,
            fixture.expected_sign,
            index + 1,
            elapsed.as_nanos(),
            ns_per_call(elapsed),
        )?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let fixtures = [
        identical_slots(false),
        identical_slots(true),
        signed_cycle(),
        gluing(false),
        gluing(true),
    ];
    for fixture in &fixtures {
        fixture.verify();
    }

    let mut output = io::stdout().lock();
    writeln!(
        output,
        "case,word_len,label_count,generators,signed_group_order,signed_orbit_size,canonical_sign,\
         sample,batch_calls,batch_elapsed_ns,batch_mean_ns_per_call,median_batch_mean_ns_per_call,\
         p95_batch_mean_ns_per_call"
    )?;
    for fixture in &fixtures {
        measure(fixture, &mut output)?;
    }
    Ok(())
}
