# Proof index

Start with [the verifier contract](answer.md). The producer can change
without changing what acceptance means. Each paper proof uses nested
Lamport steps. Read the top level first, then descend into a step to
inspect its dependencies. The names in the last column are in `Canon`.

| Result or algorithm | Structured proof | Lean module and entry points |
|---|---|---|
| Input validation, indexing, injective action | [Action](action.md) | [Action](../../lean/Canon/Action.lean) · `validInput_iff`, `Generator.Valid.step_getElem`, `step_valid`, `step_injective` |
| Discovery tree and exact orbit | [Orbit](orbit.md) | [Orbit](../../lean/Canon/Orbit.lean) · `checkOrbit_iff`, `checkOrbit_exact` |
| Indexed paths, lexicographic minimum and signs | [Answer](answer.md) | [Answer](../../lean/Canon/Answer.lean) · `walk_iff`, `checkAnswer_iff`, `Canonical.unique` |
| Full acceptance contract and agreement | [Answer](answer.md) | [Verify](../../lean/Canon/Verify.lean) · `verify_iff`, `verify_agree` |
| Return paths, equivalence and cancellation | [Signed](signed.md) | [Signed](../../lean/Canon/Signed.lean) · `Verified.reroot`, `same_image_iff`, `zero_iff`, `zero_value` |
| Existence for every valid input | [Existence](existence.md) | [Existence](../../lean/Canon/Existence.lean) · `verify_exists` |
| FIFO search, exhaustion and tree recovery | [Search](search.md) | [Search](../../lean/Canon/Search.lean) · `search_exact`, `search_none_iff`, `search_discovery` |
| All generators fix the unsigned input | [Fixed words](fixed.md) | [Fixed](../../lean/Canon/Fixed.lean) · `Fixed.fixesInput_iff`, `Fixed.accepted` |
| One-generator traversal with no visited table | [Cyclic actions](cyclic.md) | [Cyclic](../../lean/Canon/Cyclic.lean) · `Cyclic.walk_eq_search`, `step_verified` |
| Online minimum tracking and parent chase | [Extraction](extract.md) | [Extract](../../lean/Canon/Extract.lean) · `Extract.pathTo_spec`, `minimum_spec`, `extract_verified` |
| Executable reference solver | [Solver](solve.md) | [Solve](../../lean/Canon/Solve.lean) · `solve_spec`, `solve_verified`, `solve_exhausted_iff`, `solve_sufficient` |
| Three-wire cancellation and automorphism count | [Three lines](signed.md#three-parallel-lines) | [ThreeLines](../../lean/Canon/ThreeLines.lean) · `ThreeLines.verified`, `cancellation_iff`, `automorphisms_exact` |
| Reduction of signed port moves to mate words | [Port networks](network.md) | [Network](../../lean/Canon/Network.lean) · `Network.transport_iff`, `orbit_iff`, `answer_exact` |
| Transport cosets and successive stabilisers | [Composition](composition.md) | [Composition](../../lean/Canon/Composition.lean) · `Composition.transport_iff`, `compose`, `pair_transport_iff`, `tie_independent` |
| Stabiliser generators for arbitrary right actions | [Schreier](schreier.md) | [Schreier](../../lean/Canon/Schreier.lean) · `Schreier.schreier_generates`, `fromTree_exact` |
| Exact membership and order for a valid chain | [Stabiliser chains](chain.md) | [Chain](../../lean/Canon/Chain.lean) · `Chain.sift_sound`, `chain_exact` |

## Reproduce the checks

- `make audit` builds the library, runs [the axiom audit](../../lean/Audit.lean)
  and replays local modules with Lean's kernel.
- `make replay` replays the library and its dependencies in a fresh kernel
  environment. This uses the same kernel implementation.
- `make check` runs the local audit, Rust tests and cross-language tests.

The axiom audit covers the declarations imported by [Canon](../../lean/Canon.lean).
It permits only `propext`, `Quot.sound` and `Classical.choice` as transitive
axiom dependencies. It rejects new axioms even when no theorem uses them.
Builds treat Lean warnings as errors. The three-wire examples use kernel
reduction directly.

## Scope of verification

`solve` operates on a typed `Problem`. `verify` checks a typed `Certificate`
against that problem independently of `solve`. The proofs cover the pure
Lean definitions, including search failure and the accepted result.
The Lean and Rust parsers, file I/O, formatting, native code generation,
resource availability and correspondence of the Rust implementation to
the Lean model remain outside the theorems. The cross-language tests
exercise these boundaries. Complexity estimates are analytic cost models.

A new consequential algorithm needs a structured proof, an executable
definition or precise mathematical specification in Lean, named correctness
theorems, and regression cases that would fail if its assumptions were
violated. Add the module to `Canon` and link both proofs here. Mark future
work in the [plan](../plan.md) until those obligations are met.
