# Signed-word benchmark

Choose a CPU from the process affinity list reported by `taskset -pc $$`.
For example, pin the run to CPU 2 if it is available. Compile first,
since the pin would also confine the compiler to one CPU.

```sh
CARGO_BUILD_JOBS=2 cargo +1.85.0 bench --locked --bench answer --no-run
taskset -c 2 cargo +1.85.0 bench --locked --bench answer > /tmp/answer.csv
```

`coset` uses the specialist accessors and `word` uses
`Word::solve` with `Request.check = None` and the borrowed answer view.
Both time validation, solving, access to the representative, signed
transporter, full input stabiliser generators and sign, materialisation
of the exact stabiliser order, and destruction of the submission and result.
Both use a one-million-node budget.

`check_witnesses` and `check_complete` time standalone `Word::check`
against a prebuilt submission from the common solver. They include action
validation and fresh chain construction. Complete replay also traverses
the unsigned orbit with a budget equal to its expected size. The three
small cases have one or two images. The 24-slot case has six independent
antisymmetric four-slot blocks with 12 images each. This exceeds the
benchmark's limit of 64 images, so it only runs the witness check. Each
repeated label in a block supplies an odd swap that fixes the word, giving
stabiliser order `2^6` and sign zero.

The wide-alphabet case fixes a constant 32-slot word over 24,000 labels.
A transposition and the long cycle generate all slot permutations, so
there is one image and the stabiliser order is `32!`. The label tables
still need validation. The common solver builds its stabiliser chain on
34 points, the 32 positions and two sign points. None of the 24,000
fixed labels needs a place in its transversals.

Fixture construction and cross-checks run before timing. Each method uses
discarded calibration batches followed by 21 recorded batches. Each CSV
row gives the raw elapsed nanoseconds and call count, the batch mean in
nanoseconds per call, and the per-method median and nearest-rank p95 of
those means.
