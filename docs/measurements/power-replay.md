# Replay of a repeated contraction

The [input](../../examples/contraction.action) consists of four slots,
two independently antisymmetric pairs and one relabelling of both
dummy indices. The caller declares a power with positive whole-copy
exchanges. [The proof](../proofs/power.md) gives the symbolically repeated
minimum and transporter, exact stabiliser generators and sign, and
orders $8^n n!$ and $2^n n!$. For every sample, the producer wrote
exactly the same **250 bytes**. At a million declared slots the two
median process times were 2.969 ms for production and 7.993 ms for
independent replay.

| Copies | Process | Median wall ms | p95 wall ms | Median CPU ms | Peak RSS KiB |
|---:|---|---:|---:|---:|---:|
| 1 | Rust | 3.101 | 3.653 | 2.837 | 2,784 |
| 1 | Lean | 7.855 | 8.951 | 7.740 | 12,480 |
| 250,000 | Rust | 2.969 | 3.698 | 2.712 | 2,780 |
| 250,000 | Lean | 7.993 | 9.184 | 7.883 | 12,488 |
| 1,000,000,000,000 | Rust | 3.075 | 3.437 | 2.794 | 2,800 |
| 1,000,000,000,000 | Lean | 7.804 | 8.992 | 7.628 | 12,484 |

The count is the only input that grows. The declaration guarantees
identical independent copies. These times include process startup,
reading a **single** base action and writing a symbolic result. There
is no flat input scan, component discovery or expansion of the decimal
orders. The count sweep tests that neither side silently expands the
power. Differences between rows this close provide no evidence of
a change in speed.

[Raw samples](power-replay.csv) give wall and CPU microseconds and
maximum resident set size in KiB. Run the
[harness](../../benches/power_replay.py) from the repository root.

```sh
cargo build --locked --release --example power
(cd lean && lake build canon-power-check)
python3 benches/power_replay.py target/release/examples/power lean/.lake/build/bin/canon-power-check
```

Measured binaries from `2f4e13b3bad48a2f10f366074483025d89b4c66f`.
Intel Core i7-1365U, Linux 7.0.0-44-generic x86_64, Rust 1.99.1
(58cf8f9c3), Lean 4.37.1, Python 3.12.3, GNU time. Default release
profile and Lake options, no extra compiler flags. One warm-up followed
by 21 separate processes for each entry, alternating count order. The
p95 is the 20th ordered sample. Every run checks both output streams.
Rust sends results and proof bytes to pipes. Lean reads the previously
written base proof. CPU includes the GNU time wrapper. RSS is its child
peak. Other work ran concurrently without CPU pinning.
