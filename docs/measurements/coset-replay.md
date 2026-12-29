# Replay of a descending twenty-slot word

One [Linux process benchmark](../../benches/coset_replay.py) compares
two versions of the Lean checker on identical Rust certificate bytes.
[Raw samples](coset-replay-s20.csv) are in microseconds and KiB.

The word is $19,18,…,0$ with all 19 positive adjacent position swaps
and fixed labels. These generate all permutations, so the unique sorted
image is $0,1,…,19$ with positive sign, group order $20!$, trivial
stabiliser and $20!$ unsigned images. Each of the 21 production runs
emitted the same 1,560-byte proof with 20 explicit search nodes. Both
checkers validated the transporter, stabiliser generators, signed minimum
and group orders on each run.

| Process | Median wall ms | p95 wall ms | Median CPU ms | Peak RSS KiB |
|---|---:|---:|---:|---:|
| Rust production | 4.611 | 10.069 | 4.192 | 2,984 |
| Lean replay before | 6,496.260 | 13,271.545 | 6,423.234 | 11,924 |
| Lean replay after | 36.776 | 110.421 | 34.044 | 12,500 |

The ratio of median replay wall times is 176.6 on this fixture. It
measures the combined effect of [shared orbit colours and faster
sifting](../proofs/coset-replay.md). It says nothing about a speedup
for Rust, external solvers, different families or the project as a whole.
The laptop ran other builds and jobs concurrently, with no CPU pinning.
Times include process startup, file reads, parsing and output. Production
includes the certificate pass and writing to a pipe. Replay reads a
prewritten proof. CPU includes the GNU time wrapper. RSS is its reported
child peak. Individual runs are cold processes on warm files. There is one
warmup per binary, followed by 21 samples each, alternating checker order.
The p95 is the 20th ordered sample.

## Reproduction

The machine was an Intel Core i7-1365U (10 cores, 12 threads), Linux
7.0.0-44-generic x86_64. Tools were Rust 1.99.1 (58cf8f9c3), Lean
4.37.1, Python 3.12.3 and GNU time. The checked revisions are
`ef6c599319b64a93a3f8d245e98bdc63f3656c26` (before) and
`91c4ae9cbff883a372da7775f23485375b7d69c4` (after and producer).
These revisions have identical Rust sources. Use the repository's default
release profile (overflow checks enabled), default Lake settings and
no additional compiler flags.

Build a copy of the checker in each source tree with
`cd lean && LEAN_NUM_THREADS=3 lake build canon-check`.
From the after tree build the producer with
`CARGO_BUILD_JOBS=3 cargo build --locked --release --bin canon-coset`.
Run this script from the tree containing the harness, substituting
the three binary paths.

```sh
LEAN_NUM_THREADS=3 python3 benches/coset_replay.py \
    /path/to/canon-coset /before/lean/.lake/build/bin/canon-check \
    /after/lean/.lake/build/bin/canon-check > replay.csv
```
