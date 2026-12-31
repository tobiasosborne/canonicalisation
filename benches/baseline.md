# Reproduce the stabilisation measurements

Run from the repository root on Linux with the installed Rust and Lean
toolchains, Python with SymPy, and GNU time. The driver uses the local
nauty installation under `target/frontier/reference/usr`, as prepared
for the [glued reference](glued_reference.md). Pass `--reference PREFIX`
to use a copy elsewhere. It records the binary and library digests and
sets the library search path for its subprocesses. Choose an allowed CPU
from `taskset -pc $$`.

```sh
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:$PATH"
export LEAN_NUM_THREADS=2 CARGO_BUILD_JOBS=2
python3 benches/baseline.py --out target/stabilisation-smoke --smoke --cpu 8
python3 benches/baseline.py --out target/stabilisation-full --cpu 8
```

Each output directory must be new. With `--cpu`, taskset pins all harness
processes and their children to the chosen CPU. With the option omitted,
processes inherit the caller's affinity. The builds use Cargo and Lake's
normal freshness checks with two build jobs and two Lean threads. A first
optimised Rust build can take several minutes. Once the binaries are warm,
allow about a minute for the smoke run and one to three minutes for the full run.
Use an otherwise quiet host for the release measurement.

The smoke run samples `parallel-four` and `loops-and-parallels` once per
quartic operation and uses a ten-second child limit and a ten-thousand-node
cover budget. The full run uses all six pinned quartic fixtures, both graph
colourings, all operations and five repetitions. Five repetitions expose
sample spread while keeping startup, independent validation and proof
replay affordable. The thirty-second child limit and hundred-thousand-node
cover budget leave room for the larger rings and disconnected loops. Both
runs keep all five word fixtures and their fixed twenty-one recorded
batches per method. Cargo builds the original benchmark in the optimised
profile and the driver runs the executable reported by Cargo.

The quartic harnesses first run without timers on the selected fixtures,
including Lean replay. The driver compares their orders and then collects
raw samples. The signed-word harness cross-checks all word fixtures inside
its executable before calibration. Validation failures report the step or
row. The degree-sixteen ring has expected `unsupported` glued export and
replay rows. The selected fixtures have no expected `validation-limit`
rows. If the subgroup cap is reached, the exact row needs an explicit
review before a run can be reported.

The drivers use fixed fixtures, ordering and options. The cached dreadnaut
uses a clock seed internally. Its generator lists and search-node counts
can vary, and the report gives their observed spread where applicable.

- `answer.csv`, `stability.csv` and `glued-traces.csv` are the original
  harness stdout. `answer/` preserves Cargo's benchmark executable record
  and the benchmark's stderr. `stability/` and `glued-traces/` have inputs,
  proofs, stdout and available RSS, stderr and diagnostic records by sample.
- `preflight/` preserves the untimed inputs, outputs and validation rows.
- `meta.txt` records the revision, tree status, toolchains, host, affinity,
  load averages, reference digests, environment and command lines. The
  completion flag is written after the instruments and comparisons pass.

Regenerate the checked-in page and its adjacent raw data from a completed
run. The report copies each CSV byte-for-byte and replaces the generated
blocks. In the published metadata it writes `$ROOT`, `$REFERENCE` and
`$HOME` for the directories of the measuring machine. The raw run keeps
the original paths. The smoke flag supplies the provisional
banner and a full run removes it.

```sh
python3 benches/baseline.py --report target/stabilisation-full \
  --csv-out docs/measurements --page docs/measurements/stabilisation.md
```

[Measurement page](../docs/measurements/stabilisation.md)

## Signed coverage sample

Signed tensor coverage is experimental and outside the driver above.
A [separate script](signed_cover.py) times the producer and the Lean
replay on one family: circular ladders of antisymmetric cubic factors.
Each process has a wall limit. The script writes one CSV row per
process, smallest size first, and ends the run at the first failure or
timeout.

```sh
cargo +1.85.0 build --locked --release --bin canon-sparse-cover
(cd lean && lake build canon-sparse-cover-check)
python3 benches/signed_cover.py target/release/canon-sparse-cover \
  lean/.lake/build/bin/canon-sparse-cover-check --rungs 3 5 7 9 --repeat 3 \
  --timeout 120 --cpu 8 --artifacts target/signed-cover > target/signed-cover.csv
python3 benches/signed_cover.py --report target/signed-cover.csv
```

[Signed coverage page](../docs/measurements/signed-coverage.md)
