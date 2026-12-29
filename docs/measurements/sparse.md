# Sparse graph labelling and signed tensor replay

All six [public inputs](../frontier.md) completed in both slot conventions
and both presentations. Each graph and tensor agreed with its relabelling
on the respective unsigned representative. Each graph order matched the
[external order](../data/frontier.csv). All six alternating products
survived and changed sign under the prescribed odd rewrite. Lean verified
each reported signed path and obtained the external vertex group order
as a lower bound from the supplied permutations.

## Process measurements

Medians of **three CPU times in milliseconds** per cell. See the
[216 individual samples](sparse.csv) for wall times, output sizes,
signs and separate peak RSS measurements. These are small samples from a
busy laptop with varying clock speeds. The CPU times of some repeated
operations differed by a factor of two. Use these numbers to locate
expensive cases and distinguish production from replay. Small differences
between columns or successive rows have little predictive value.

| Case | Input | Rust graph | Traces | Rust symmetric | Rust alternating | Lean symmetric | Lean alternating |
|---|---|---:|---:|---:|---:|---:|---:|
| cfi-194 | original | 19.6 | 39.4 | 10.7 | 12.0 | 520.7 | 496.5 |
| cfi-194 | moved | 21.1 | 46.0 | 12.4 | 14.4 | 566.6 | 560.1 |
| cfi-198 | original | 20.6 | 43.9 | 10.9 | 6.6 | 408.3 | 261.0 |
| cfi-198 | moved | 10.8 | 21.3 | 6.4 | 7.6 | 286.7 | 288.4 |
| cfi-200 | original | 10.7 | 20.2 | 6.5 | 7.5 | 291.9 | 290.8 |
| cfi-200 | moved | 12.2 | 26.6 | 6.9 | 8.1 | 330.6 | 330.4 |
| pp-16-3 | original | 34.5 | 100.1 | 35.2 | 36.4 | 226.4 | 195.5 |
| pp-16-3 | moved | 48.6 | 112.2 | 46.9 | 47.2 | 241.5 | 234.4 |
| pp-16-19 | original | 11.9 | 11803.2 | 21.9 | 22.7 | 318.5 | 311.8 |
| pp-16-19 | moved | 15.3 | 6428.2 | 14.7 | 15.4 | 230.9 | 210.3 |
| pp-16-20 | original | 843.4 | 1973.6 | 826.3 | 818.8 | 203.7 | 207.0 |
| pp-16-20 | moved | 404.2 | 3819.1 | 828.3 | 791.5 | 486.8 | 439.4 |

- **Rust graph** runs `canon-sparse --graph` on DIMACS. It prints a
  labelling, an exact decimal order and all vertex generators in dense
  notation. The largest output here was 907,264 bytes.
- **Traces** runs `dreadnaut` on its own syntax, with the same named
  colour cells and edges. The [reference commands](../../benches/frontier_reference.py)
  request canonical labelling (`At` and `c x`) and print generators in
  cycle notation and a group summary. They do not print the labelling.
  The timing harness compares its possibly rounded order with the
  corresponding rounding of the independent result. The exact generator
  check in the reference program is outside these timings.
- **Rust symmetric and alternating** each start from a written
  `tensor-v1` document. They run `--witness`, including validation,
  graph construction, labelling, sign computation and emission of
  the word, transporter and signed stabiliser generators. The witness
  uses moved-point lists for generators moving fewer than half the vertices. It ranged from 59,913 to 130,142
  bytes. This can make tensor production cheaper than printing a
  dense graph answer. The witness leaves out the move and stabiliser
  orders. [The replay test](../../tests/sparse_replay.py) checks both
  separately using `--answer`.
- **Lean symmetric and alternating** read that same input document and
  the corresponding completed witness. The [checker](../proofs/sparse-tensor.md)
  validates the term, reconstructs dummy substitutions and local pulls,
  checks signs and derives a lower bound on distinct generated maps.
  No external order enters this run. The harness compares its output
  with the order column afterwards. Fullness, canonical choice and
  nonvanishing require further arguments.

Each comparison includes process startup, parsing and output. In each
sample the [driver](../../benches/sparse.py) runs the six operations in
table order except that replay immediately follows its own producer.
All programs write to regular temporary files. File generation,
converting the inputs, copying the finished witness to disk and
comparing outputs are outside the timed processes. CPU is user plus
system time from Linux `wait4`. Wall time surrounds launch and wait.
There is no warmup. After each first sample the driver repeats that
operation once under GNU time, with captured output, solely to measure
the child high-water mark without inheriting the Python process peak.
Across these separate samples the largest RSS was 5,452 KiB for the
Rust graph command, 52,264 KiB for Traces, 6,020 KiB for signed Rust
production and 22,908 KiB for Lean. Each process has a 900 second limit.
No timeout occurred.

The two graph solvers receive the same moved graph, a random vertex
permutation and shuffled edge list. The tensor rewrite independently
renames pairs, shuffles like factors and acts on slots with odd total
parity forced in the alternating case. These are different perturbations. The graph and tensor
columns therefore need not visit the same search nodes on a moved row.
These timings cover two graph families with dedicated mathematical
reductions. They make no prediction for general individualisation and
refinement or for lexical tensor minimisation.

## Reproduction

The Rust and Lean binaries use revision
`74e5c934b3aaa2478f0eb62b5d5bf77898b96803`, the default release profile
with overflow checks, and default Lake compilation. Linux 7.0.0-44-generic,
x86_64, Intel Core i7-1365U, shared machine, process affinity to CPU 8.
Rust 1.99.1 (58cf8f9c3), Lean 4.37.1, Python 3.12.3, GNU time and Traces
from nauty 2.8.8. Use the driver in this tree, substituting the executable
path and an available CPU. If the archives are already cached, omit
the fetch. The driver validates the pinned archive and member digests.

```sh
export CARGO_BUILD_JOBS=1 LEAN_NUM_THREADS=1
cargo build --release --locked --bin canon-sparse
(cd lean && lake build canon-sparse-check)
python3 benches/frontier.py --fetch
taskset -c 8 python3 benches/sparse.py --dreadnaut /path/to/dreadnaut \
    --public --repeat 3 --seed 617 > target/sparse-samples.csv
python3 tests/sparse_replay.py target/release/canon-sparse \
    lean/.lake/build/bin/canon-sparse-check --public
```

Omit `--dreadnaut` and its argument to time only the local tools.
Omit `--public` to benchmark the six offline examples instead.
