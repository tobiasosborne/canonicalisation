# Proof index

Start with [the verifier contract](answer.md). The producer can change
without changing what acceptance means. Each paper proof uses nested
Lamport steps. Read the top level first, then descend into a step to
inspect its dependencies. The names in the last column are in `Canon`.
The second table lists recovered Lean results whose separate written
proofs were unfinished at the checkpoint.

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
| Executable chain construction and generator compression | [Building a chain](build-chain.md) | [BuildChain](../../lean/Canon/BuildChain.lean) · `BuildChain.build_exact`, `build_complete`, `compress_exact` |
| Two matchings, their cycles and connectivity | [Alternating cycles](alternating.md) | [Alternating](../../lean/Canon/Alternating.lean) · `Alternating.decompose_spec`, `profile_eq_iff`, `connected_iff_profile_length` |
| Bijection between wiring classes and partitions | [Wirings](wiring.md) | [Wiring](../../lean/Canon/Wiring.lean) · `Wiring.signature_eq_iff`, `signature_range`, `stabiliserBij`, `classes_ten` |
| Order and sign for a family of alternating cycles | [Cycle symmetries](cycle-symmetry.md) | [CycleSymmetry](../../lean/Canon/CycleSymmetry.lean) · `CycleSymmetry.family_order`, `family_parity`, `transported_odd_iff` |
| Enumeration, survival counts and the $20!$ sum | [Counting partitions](partitions.md) | [Partitions](../../lean/Canon/Partitions.lean) · `Partitions.count_partitions_ten`, `count_surviving_ten`, `orbitCount_sum_ten` |
| Stabiliser order and survival for arbitrary paired wirings | [Paired wirings](paired.md) | [Paired](../../lean/Canon/Paired.lean) · `Paired.paired_blocks_exact`, `survivors_ten`, `connected_survivors_ten` |
| Quartic graphs, rational curvature bases and ordinary reductions | [Quartic atlas](quartic.md) | [Quartic](../../lean/Canon/Quartic.lean) · `Quartic.extensions_exact`, `Quartic.Tensor.tensor_inverse`, `Quartic.normal_form`, `Quartic.reduction_exact`, `Quartic.verifyBasis_iff`, `Quartic.Ordinary.verify_exact`, `Quartic.Certificate.accepted` |
| Character after imposing loop and parallel-edge symmetries | [Edge symmetries](quartic-character.md) | [Character](../../lean/Canon/Quartic/Character.lean) · `Character.transport`, `diagonal_invariants`, `cycle_trace` |
| Compact quartic keys, scalar and basis ranks and uniform draws | [Index](quartic-index.md) | [Index](../../lean/Canon/Quartic/Index.lean) · `Index.quartic_round_trip`, `scalar_inverse`, `inverse`, `order`, `sample_fibre`, `sample_inverse` |
| Complete basis from a packed directory and global rank resolution | [Packed replay](quartic-index.md#independent-packed-file-replay) | [Directory](../../lean/Canon/Quartic/Directory.lean) · `Directory.certified`, `resolve` |
| Signed rational basis on literal mate words | [Compact replay](quartic-compact.md) | [Complete](../../lean/Canon/Quartic/Complete.lean) · `Compact.complete_sound`, `Compact.Complete.basis`, `reduce`, `dimension` |
| Odd-determinant bases of single contractions | [Ordinary replay](quartic-ordinary.md) | [OrdinaryAtlas](../../lean/Canon/Quartic/OrdinaryAtlas.lean) · `Ordinary.complete_sound`, `Ordinary.Complete.basis`, `reduce`, `word_inj` |
| Sparse rational identities and separating probes | [Sparse sums](quartic-sparse.md) | [Sparse](../../lean/Canon/Quartic/Sparse.lean) · `Sparse.direct_sum`, `add_scaled`, `identity`, `witness` · [Probes](../../lean/Canon/Quartic/Probes.lean) · `Sparse.equal_iff`, `separates`, `raw_expansion` |
| Complete quartic atlas, graph symmetry and global dimension | [Atlas checker](quartic-check.md) | [QuarticCheck](../../lean/Canon/QuarticCheck.lean) · `QuarticCheck.check_sound`, `QuarticCheck.Atlas.dimension`, `QuarticCheck.complete_sound` |
| Quartic character averages, elimination and exact counts | [Quartic counts](quartic-counts.md) | [QuarticCounts](../../lean/Canon/QuarticCounts.lean) · `QuarticCounts.diagram_count`, `curvature_count`, `contraction_dimension` |

## Additional checked Lean results

| Result | Lean module and entry points |
|---|---|
| Faithful position, label and sign encoding | [Embedding](../../lean/Canon/Embedding.lean) · `Embedding.faithful`, `step_eq`, `signed_orbit_iff`, `odd_stabiliser_iff` |
| Coset certificate soundness given a valid chain and a sound bound checker | [Coset](../../lean/Canon/Coset.lean) · `Coset.verify_exact`, `Exact.signs`, `Exact.zero_iff` |
| Paired orbit sizes, exact division and the factorial sum for all pair counts | [WiringOrbit](../../lean/Canon/WiringOrbit.lean) · `Wiring.orbit_size`, `Partitions.orbitCount_mul_div`, `Partitions.orbitCount_sum` |
| Streaming partitions without omissions or repetitions | [Successor](../../lean/Canon/Successor.lean) · `Successor.no_between`, `signatures_nodup`, `signatures_perm` |
| Port table decoding, representative entries and possible signs | [PairCheck](../../lean/Canon/PairCheck.lean) · `PairCheck.readRaw_iff`, `readBoundary_iff`, `representative_get`, `reaches_iff` |
| Limb arithmetic and bounds on intermediate values | [Order](../../lean/Canon/Order.lean) · `Order.add_spec`, `mulWord_spec`, `product_spec`, `div_fits` |

See the [handoff](../handoff.md) for the limits of these results.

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
