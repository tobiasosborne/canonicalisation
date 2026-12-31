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

No sample has been recorded yet.

<!-- END sample -->

The producer time is the search and the writing of the proof. The replay
time is dominated by the stabiliser chain that Lean builds for the
declared group. Nothing bounds that step. The size guard limits table
entries only. See the [limits](../proofs/sparse-tensor.md#limits-of-signed-coverage).
The [baseline method page](../../benches/baseline.md) gives the commands.
