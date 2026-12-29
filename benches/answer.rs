//! Matched signed-word production and standalone replay. See answer.md.

use std::hint::black_box;
use std::io::{self, Write};
use std::time::{Duration, Instant};

use canonicalisation::answer::{
    Check, OrderEvidence, Outcome, Request, Strategy, Submission, Word, WordAnswer, WordCanon,
};
use canonicalisation::blocks::Shape;
use canonicalisation::{Generator, Sign, coset};

const NODE_BUDGET: usize = 1_000_000;
const COMPLETE_IMAGE_LIMIT: usize = 64;
const SAMPLE_COUNT: usize = 21;
const TARGET_BATCH_TIME: Duration = Duration::from_millis(5);
const MAX_BATCH_CALLS: usize = 1 << 16;

struct Fixture {
    name: &'static str,
    input: Vec<usize>,
    label_count: usize,
    generators: Vec<Generator>,
    strategy: Strategy,
    representative: Vec<usize>,
    sign: Sign,
    stabiliser_order: u128,
    images: usize,
}

fn generator(positions: &[usize], labels: &[usize], negative: bool) -> Generator {
    Generator {
        positions: positions.to_vec(),
        labels: labels.to_vec(),
        negative,
    }
}

fn fixtures() -> [Fixture; 5] {
    const BLOCKS: usize = 6;
    let shape = Shape::Row(vec![Shape::slots(4, true); BLOCKS]);
    let labels: Vec<_> = (0..24_000).collect();
    let mut swap: Vec<_> = (0..32).collect();
    swap.swap(0, 1);
    let cycle: Vec<_> = (1..32).chain([0]).collect();
    [
        Fixture {
            name: "fixed_with_kernel",
            input: vec![0, 0, 1, 1],
            label_count: 4,
            generators: vec![
                generator(&[1, 0, 2, 3], &[0, 1, 2, 3], true),
                generator(&[0, 1, 2, 3], &[0, 1, 3, 2], false),
            ],
            strategy: Strategy::Fixed,
            representative: vec![0, 0, 1, 1],
            sign: Sign::Zero,
            stabiliser_order: 4,
            images: 1,
        },
        Fixture {
            name: "signed_involution",
            input: vec![1, 0, 1, 0],
            label_count: 4,
            generators: vec![generator(&[1, 0, 2, 3], &[0, 1, 3, 2], true)],
            strategy: Strategy::Involution,
            representative: vec![0, 1, 1, 0],
            sign: Sign::Negative,
            stabiliser_order: 1,
            images: 2,
        },
        // The unused-label cycle makes the signed move have order six.
        Fixture {
            name: "coupled_cycle",
            input: vec![1, 0, 1, 0],
            label_count: 5,
            generators: vec![generator(&[1, 0, 2, 3], &[0, 1, 3, 4, 2], true)],
            strategy: Strategy::Cosets,
            representative: vec![0, 1, 1, 0],
            sign: Sign::Negative,
            stabiliser_order: 3,
            images: 2,
        },
        Fixture {
            name: "antisymmetric_blocks_6x4",
            input: [2, 1, 0, 1].repeat(BLOCKS),
            label_count: 5,
            generators: shape.generators(5).unwrap(),
            strategy: Strategy::Cosets,
            representative: [0, 1, 1, 2].repeat(BLOCKS),
            sign: Sign::Zero,
            stabiliser_order: 1 << BLOCKS,
            images: 12_usize.pow(BLOCKS as u32),
        },
        // A transposition and the long cycle generate S_32. Neither moves
        // a label, so no dense chain should depend on the alphabet size.
        Fixture {
            name: "fixed_wide_alphabet",
            input: vec![0; 32],
            label_count: labels.len(),
            generators: vec![
                generator(&swap, &labels, false),
                generator(&cycle, &labels, false),
            ],
            strategy: Strategy::Fixed,
            representative: vec![0; 32],
            sign: Sign::Positive,
            stabiliser_order: (1..=32).product(),
            images: 1,
        },
    ]
}

fn answered<T>(outcome: Outcome<T>) -> T {
    match outcome {
        Outcome::Answer(answer) => answer,
        Outcome::Inconclusive(limit) => panic!("unexpected exhaustion {limit:?}"),
    }
}

fn specialise(word: Word<'_>) -> coset::CosetCanonicalisation {
    coset::canonicalise(word.input, word.label_count, word.generators, NODE_BUDGET).unwrap()
}

fn solve(word: Word<'_>) -> WordAnswer<'_> {
    answered(
        word.solve(Request {
            node_budget: NODE_BUDGET,
            check: None,
        })
        .unwrap(),
    )
}

fn specialist_submission(result: &coset::CosetCanonicalisation) -> Submission<'_> {
    Submission {
        representative: result.word(),
        transporter: result.transporter(),
        generators: result.stabiliser_generators(),
        order: result.stabiliser_order(),
        sign: result.sign(),
    }
}

impl Fixture {
    fn word(&self) -> Word<'_> {
        Word {
            input: &self.input,
            label_count: self.label_count,
            generators: &self.generators,
        }
    }

    fn checks(&self) -> impl Iterator<Item = (&'static str, Check, OrderEvidence)> {
        let witnesses = (
            "check_witnesses",
            Check::Witnesses,
            OrderEvidence::LowerBound,
        );
        let complete = (
            "check_complete",
            Check::Complete {
                image_budget: self.images,
            },
            OrderEvidence::Exact,
        );
        std::iter::once(witnesses).chain((self.images <= COMPLETE_IMAGE_LIMIT).then_some(complete))
    }

    fn verify(&self) -> WordAnswer<'_> {
        let word = self.word();
        let specialist = specialise(word);
        let answer = solve(word);
        assert_eq!(answer.strategy(), self.strategy, "{}", self.name);
        assert_eq!(
            specialist.orbit_size().to_u128(),
            Some(self.images as u128),
            "{}",
            self.name
        );

        let common = answer.canon();
        let native = specialist.canon();
        for (view, other, submission) in [
            (&common, &native, common.submission()),
            (&native, &common, specialist_submission(&specialist)),
        ] {
            assert_eq!(
                submission.representative, self.representative,
                "{}",
                self.name
            );
            assert_eq!(submission.sign, self.sign, "{}", self.name);
            assert_eq!(
                submission.order.to_u128(),
                Some(self.stabiliser_order),
                "{}",
                self.name
            );
            // Replay verifies membership and order of each displayed subgroup.
            // The independently known order then identifies the full stabiliser.
            for (_, check, expected) in self.checks() {
                let checked = replay(word, &submission, check);
                assert_eq!(checked.evidence().order(), expected, "{}", self.name);
            }
            assert!(
                view.transports()
                    .unwrap()
                    .contains(other.transporter())
                    .unwrap(),
                "{}",
                self.name
            );
        }
        answer
    }
}

fn replay<'a>(word: Word<'a>, submission: &'a Submission<'a>, check: Check) -> WordCanon<'a> {
    answered(word.check(submission, check).unwrap())
}

fn measure(
    out: &mut impl Write,
    fixture: &Fixture,
    method: &str,
    call: impl Fn(),
) -> io::Result<()> {
    let time_batch = |calls| {
        let start = Instant::now();
        for _ in 0..calls {
            call();
        }
        start.elapsed()
    };
    let mut calls = 1;
    while time_batch(calls) < TARGET_BATCH_TIME && calls < MAX_BATCH_CALLS {
        calls *= 2;
    }
    let samples: [Duration; SAMPLE_COUNT] = std::array::from_fn(|_| time_batch(calls));
    let mut ranked = samples;
    ranked.sort_unstable();
    let mean_ns = |elapsed: Duration| elapsed.as_nanos() as f64 / calls as f64;
    let median = mean_ns(ranked[SAMPLE_COUNT / 2]);
    let p95 = mean_ns(ranked[(SAMPLE_COUNT * 95).div_ceil(100) - 1]);
    for (sample, elapsed) in samples.into_iter().enumerate() {
        writeln!(
            out,
            "{},{:?},{method},{},{calls},{},{:.3},{median:.3},{p95:.3}",
            fixture.name,
            fixture.strategy,
            sample + 1,
            elapsed.as_nanos(),
            mean_ns(elapsed)
        )?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let fixtures = fixtures();
    let answers = fixtures.each_ref().map(Fixture::verify);
    let mut out = io::stdout().lock();
    writeln!(
        out,
        "case,word_strategy,method,sample,batch_calls,batch_elapsed_ns,mean_ns,median_ns,p95_ns"
    )?;
    for (fixture, answer) in fixtures.iter().zip(&answers) {
        let word = fixture.word();
        measure(&mut out, fixture, "coset", || {
            let result = specialise(black_box(word));
            drop(black_box(specialist_submission(&result)));
        })?;
        measure(&mut out, fixture, "word", || {
            let result = solve(black_box(word));
            drop(black_box(result.canon().submission()));
        })?;
        let submission = answer.canon().submission();
        for (method, check, _) in fixture.checks() {
            measure(&mut out, fixture, method, || {
                let (word, submission, check) = black_box((word, &submission, check));
                let _ = black_box(replay(word, submission, check));
            })?;
        }
    }
    Ok(())
}
