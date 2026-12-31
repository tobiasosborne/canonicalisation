# Signed coverage on circular ladders

**Experimental sample of one family.** It shows how the Lean replay of
[signed tensor coverage](../sparse-coverage.md#signed-tensor-coverage)
grows on one kind of input. It is not a baseline and predicts nothing
about other products.

Take $2n$ copies of a totally antisymmetric tensor with three slots.
Contract them along the prism graph, two $n$-cycles joined by $n$ rungs,
with a symmetric metric. The product has $6n$ slots. The
[script](../../benches/signed_cover.py) writes the `tensor-v1` file, runs
`canon-sparse-cover --tensor` and then `canon-sparse-cover-check --tensor`
on the proof, each as one process with a wall limit. Accepted replays
establish the sign and the order of the full signed stabiliser shown.

<!-- BEGIN sample -->

| Factors | Slots | Sign | Order | Proof bytes | Cover, median s | Replay, median s | Replay, max s | Samples |
|---:|---:|:---:|---:|---:|---:|---:|---:|---:|
| 6 | 18 | + | 12 | 1,988 | 0.002 | 0.035 | 0.036 | 3 |
| 10 | 30 | + | 20 | 3,277 | 0.002 | 0.263 | 0.264 | 3 |
| 14 | 42 | + | 28 | 4,569 | 0.003 | 1.161 | 1.212 | 3 |
| 18 | 54 | + | 36 | 6,040 | 0.003 | 3.647 | 3.653 | 3 |
| 24 | 72 | + | 48 | 8,238 | 0.004 | 13.931 | 13.972 | 3 |

Revision `a1fb47e`, three process samples per size, a wall limit of 120 s
per process and CPU 8, on the machine and toolchains of the
[stabilisation run](stabilisation.md). The one-minute load average was
1.1 before and 1.3 after. Every replay was accepted. Times are wall
seconds for one process, including start-up and reading the files.
[Raw samples](signed-coverage.csv)

From 6 to 24 factors the proof grows about fourfold and the producer
stays within a few milliseconds. The replay grows about four hundredfold,
from 0.04 s to 14 s. Larger members of the family were not sampled.

<!-- END sample -->

The producer time is the search and the writing of the proof. The replay
time is dominated by the stabiliser chain that Lean builds for the
declared group. Nothing bounds that step. The size guard limits table
entries only. See the [limits](../proofs/sparse-tensor.md#limits-of-signed-coverage).
The [baseline method page](../../benches/baseline.md) gives the commands.
