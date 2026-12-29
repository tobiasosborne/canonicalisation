# Quartic producer and replay timings

Run from the repository root on Linux with Python 3.10+ and GNU time at
`/usr/bin/time`. Build the Rust producers and provide the two Lean executables.
The paths below are the defaults. Pass `--cover-checker` and `--glued-checker`
with explicit paths when using checker builds from other worktrees.

```sh
CARGO_BUILD_JOBS=2 cargo build --locked --release \
  --bin canon-sparse --bin canon-sparse-cover --example glued
python3 benches/stability.py --case parallel-four --case loops-and-parallels \
  --repeat 3 --timeout 10 --max-nodes 10000 \
  --artifacts target/stability > target/stability.csv
```

Omit `--case` to select all six Traces fixtures. Repeat `--operation` to
select from `graph`, `cover`, `cover-check`, `glued`, and `glued-check`. A replay
selection includes its producer. `--colouring full` or `--colouring cut`
limits the graph operations. Glued export covers both orders in one row.
The degree-16 ring is outside the glued scope. The larger cases can be slow
even within supported degrees. For a debug smoke run, omit `--release` from
the build and add `--rust-bin-dir target/debug --producer-only` to the harness.

For a matched external reference, add `--dreadnaut /path/to/dreadnaut`
using the [Traces setup](glued_reference.md). This adds a Traces run on
each graph with canonical labelling enabled. Its input is a dreadnaut
script on standard input. The harness verifies the returned permutation
against the printed adjacency rows and checks every generator. SymPy
computes the order on flags, which determine the vertex permutation.
The three graph algorithms can choose different
canonical representatives. Traces prints its representative, while
`canon-sparse --graph` gives the map needed to reconstruct it.

Input generation and validation run outside the timed processes. Both graph
producers use the same DIMACS file and must match the pinned fixture order.
The harness checks every generator and independently computes the order of
the generated subgroup. It checks the graph transport permutation and its
colour order, and checks the transported adjacency against the covered
representative when supplied. Glued validation checks the input cut and
joining, claimed matching and transport, full and marked groups, and the
reported orbit, placement and matching count identities. The Lean executables
replay the exact instance and certificate from the paired producer row.

CPU is user plus system time reported by Linux `wait4`, including GNU time's
wrapper overhead. Wall time runs from launch through reap. Peak RSS is read
from GNU time on the same invocation. The wall timeout sends SIGINT to the
process group and allows 100 ms before SIGKILL. A forced kill can leave CPU
or RSS blank. The CSV records the exit code and distinguishes `timeout`,
`exhausted`, `unsupported`, `missing`, `blocked`, `failed`, `invalid`, and
`validation-limit` from `ok`. `unsupported` identifies a glued case above
degree 12. `validation-limit` identifies the cap of 4096 generators at any
one level of the independent subgroup calculation. Failures other than
`unsupported` make the harness exit nonzero after recording all rows.

For replay, `input_bytes` includes the instance and certificate files. For
`glued` it counts the cut and mate CLI arguments with their terminating NULs.
`output_bytes` includes stdout and any files written by the measured process.
The cover proof is stdout and contributes only once. The stderr, instance
and certificate sizes are also listed separately. Cover search counts come
from stderr and are cross-checked against the emitted node records and copy
tokens. The optional artifacts directory must be new and preserves the
exact inputs, stdout, stderr, local RSS reports and certificates per sample.
Record the Git revision, toolchains, hardware and command with the raw CSV.
