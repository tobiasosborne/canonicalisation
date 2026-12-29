# Flat input with one million contracted vector slots

The [harness](../../benches/vector_replay.py) writes a full `tensor-v1`
file for each input size. A single cycle sends slot $i$ to $(i+1)\bmod N$.
All vectors are odd, the metric is antisymmetric and $N=2d$ is even.
Every placement step is needed at the first cursor of the cycle.
The input permutation is odd, and the two contributions from any
end flip cancel. Every process must return the negative canonical
range and the [proved orders](../proofs/vector.md) $N!2^d d!$ and $2^d d!$.

At one million slots the file has **8,888,967 bytes** and the claim
has **21 bytes**. Rust reads every factor, validates the permutation
and counts cycles. Lean reads the entire file independently, validates
the permutation by swaps and checks the result. The output encodes
the range, orders and transporter symbolically. The benchmark excludes
expansion of factorials and traversal of all stabiliser generators.

| Slots | Stage | Median wall ms | p95 wall ms | Median CPU ms | Peak RSS KiB |
|---:|---|---:|---:|---:|---:|
| 10,000 | Rust | 13.810 | 30.004 | 4.015 | 3,468 |
| 10,000 | Lean | 31.336 | 96.149 | 11.552 | 16,520 |
| 100,000 | Rust | 43.920 | 169.337 | 18.000 | 12,652 |
| 100,000 | Lean | 154.263 | 322.814 | 60.509 | 24,720 |
| 1,000,000 | Rust | 304.199 | 570.778 | 163.757 | 105,812 |
| 1,000,000 | Lean | 1,003.553 | 2,317.711 | 587.177 | 145,516 |

[Raw process samples](vector-replay.csv) are in microseconds and KiB.
One warm-up and 21 measured processes per stage and size, alternating
size order. The p95 is the 20th ordered sample. Both output streams
are checked. Wall and CPU include the GNU time wrapper. RSS is its
child peak. Input generation and writing the evidence to disk between
processes are excluded. The host ran concurrent builds and other work
without CPU pinning. This accounts for substantial timing variation.
These measurements concern the specified vector family only.

```sh
cargo +1.85.0 build --release --locked --bin canon-vector
(cd lean && lake build canon-vector-check)
python3 benches/vector_replay.py target/release/canon-vector lean/.lake/build/bin/canon-vector-check
```

Vector sources in `bdb053c9670e22215d5b04d595716e6d3ebd0e25`.
Linux 7.0.0-44-generic x86_64, Intel Core i7-1365U, Rust 1.85.0
(4d91de4e4), Lean 4.37.1 and Python 3.12.3. Release and Lake defaults.
