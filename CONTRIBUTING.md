# Working on canonicalisation

Each new algorithm begins with the result a caller should be able to
check. Keep search choices local to the producer. A different discovery
order, cache or implementation language should still give a verifiable
answer to the same mathematical problem.

## The local loop

1. Read the [contract](docs/protocol.md) and [implementation plan](docs/plan.md).
2. Run `make demo`. The proofs in `target/demo/` are short enough to inspect.
3. For Rust, use `cargo test --locked`. For a single Lean module, run
   `cd lean` and then, for example, `lake build Canon.Signed`.
4. Run `make check` from the repository root. This includes a mathematical
   oracle that enumerates the generated group independently of the two
   orbit traversals. `make replay` adds a fresh kernel replay.

The minimum Rust version is 1.85. The Lean version is fixed in
[lean-toolchain](lean/lean-toolchain). Install its toolchain through elan.
The new build does not depend on any file under `archive/`.

## Mathematical changes

Give every consequential result and algorithm a structured proof and a
Lean proof. Start a paper proof with assumptions and a precise claim.
Number the main steps `⟨1⟩1`, `⟨1⟩2` and so on. Nest subproofs beneath the
step they discharge. Cite the earlier step or lemma used for each
inference and close with QED. The [orbit proof](docs/proofs/orbit.md) is a
short example.

State representations, action direction, equality, ordering, witness
semantics and failure cases. Prove soundness and the intended completeness
guarantee, including what happens as resources run out. Keep the executable
model and its theorems together. Import the module in [Canon](lean/Canon.lean)
and index both proofs in the [proof catalogue](docs/proofs/README.md).
Distinguish a proved algorithm, evidence checked for one input and tests
of an implementation.

For new certificate rules include a hand-checked positive example, an
adversarial mutation and a small independent oracle. Seed random inputs
explicitly. Reject unsupported cases and incomplete answers.

## Performance work

Use `cargo bench --locked --bench orbit > orbit.csv` for a local baseline.
Check a fixture's expected image, sign and state count before timing it.
The [harness](benches/orbit.rs) includes action validation, search,
certificate construction and destruction in the Rust call. It omits text
conversion, path requests and Lean verification. Calibration batches warm
the process, then the harness records 21 batch averages. The median and
nearest-rank 95th percentile describe those batch averages.

For a performance claim, record the Git revision, toolchain, hardware,
flags, input family, outputs requested and raw samples. Compare identical
mathematical work. Include checker cost, certificate bytes and peak memory
when discussing a complete verified calculation.
