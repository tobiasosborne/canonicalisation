# Proof index

Start with [the verifier contract](answer.md). The producer can change
without changing what acceptance means. Each paper proof uses nested
Lamport steps. Read the top level first, then descend into a step to
inspect its dependencies. The names in the last column are in `Canon`.
Each link to Lean gives a place to start checking the precise statement
and its hypotheses. A proof of a checker covers the result it accepts.
The optimisations of a separate Rust producer have their own paper proofs.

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
| The common answer, its transport coset and one-sift membership | [Contract](common-answer.md#a-the-contract) · [Membership](common-answer.md#b-membership-in-one-sift) | [AnswerReplay](../../lean/Canon/AnswerReplay.lean) · `Answer.Witnessed.sift_sound`, `Witnessed.misses_iff`, `Complete.sift_iff`, `Complete.agree` · [AnswerSupport](../../lean/Canon/AnswerSupport.lean) · `Support.membership_iff` · [AnswerBoundary](../../lean/Canon/AnswerBoundary.lean) · `withLegs_signs` for a correct lift |
| Guarded choice of a word strategy, given an exact fallback | [Strategies](common-answer.md#c-guarded-strategies-for-words) | [AnswerStrategy](../../lean/Canon/AnswerStrategy.lean) · `Answer.fixed_complete`, `two_complete`, `dispatch_complete`, `produce_agree` |
| Replay of a word answer bound to its input, with two scopes and an image budget | [Replay](common-answer.md#d-replay-bound-to-the-callers-input) | [AnswerWord](../../lean/Canon/AnswerWord.lean) · `Answer.check_witnesses_iff`, `check_complete_iff`, `check_inconclusive_iff`, `check_monotone`, `check_binds_input`, `check_verified` |
| Transport cosets and successive stabilisers | [Composition](composition.md) | [Composition](../../lean/Canon/Composition.lean) · `Composition.transport_iff`, `compose`, `pair_transport_iff`, `tie_independent` |
| Arrows between two inputs and descent of coefficients | [Changing coordinates](skeleton.md) | [Skeleton](../../lean/Canon/Skeleton.lean) · `Skeleton.normalise_iff`, `same_iff`, `contains_iff`, `signs`, `Fibres.extend_invariant`, `extend_unique` |
| Sums, local stabiliser quotients, gluing and equations across orbits | [Coefficient descent](coefficients.md) | [Coefficients](../../lean/Canon/Coefficients.lean) · `coordinate_iff`, `glue_commutes`, `mixed_iff` |
| Surviving scalar lines and exact rational cancellation | [Scalar lines](lines.md) | [ScalarLine](../../lean/Canon/ScalarLine.lean) · `Line.equal_iff`, `Line.transport`, `coset_zero`, `coset_unique` |
| Forest certificates, free coordinates, existence and action generators | [Phase equations](line-check.md) | [LineCheck](../../lean/Canon/LineCheck.lean) · `forced`, `dimension`, [LineForest](../../lean/Canon/LineForest.lean) · `complete`, `canonical`, [LineAction](../../lean/Canon/LineAction.lean) · `solutions_iff`, `obstruction`, `symbol` |
| Coordinates of curvature contractions from one shared coefficient quotient | [Curvature descent](curvature-coefficients.md) | [CurvatureCoefficients](../../lean/Canon/CurvatureCoefficients.lean) · `global_iff`, `directory`, `ordinary`, `atlas_descent` |
| All slot pairings counted before cancellation | [Orbit mass](invariant-mass.md) | [PairCount](../../lean/Canon/PairCount.lean) · `mate_size`, [InvariantMass](../../lean/Canon/InvariantMass.lean) · `orbit_mass`, `matchings` |
| Dimensional antisymmetrisation, arbitrary contraction and sharpness | [Five wires](antisymmetriser.md) | [Antisymmetriser](../../lean/Canon/Antisymmetriser.lean) · `contracted`, `four_dimensions`, `sharp` |
| Staged rational quotients and separation | [Checked equations](linear.md) · [Native solver](linear-native.md) | [Linear.Check](../../lean/Canon/Linear/Check.lean) · `checked`, `result`, `Certified.normal_iff` |
| Curvature derivatives, marked relations and raw query witnesses | [Covariant identities](covariant.md) | [Completeness](../../lean/Canon/Covariant/Completeness.lean) · `query_iff`, [Coordinates](../../lean/Canon/Covariant/Coordinates.lean) · `coordinates`, [Protocol](../../lean/Canon/Covariant/Protocol.lean) · `answers` |
| Least words, marked sources and the generation and counting arguments | [Words](invar-words.md) · [Counts](invar-counts.md) · [Identities](invar.md) | [Covariant replay](covariant.md) checks the supplied presentation. The character and geometric generation arguments have separate hypotheses. |
| Geometric separation assuming the sample evaluations lift | [From samples to metrics](covariant.md) | [Samples](../../lean/Canon/Linear/Samples.lean) · `independent`, [Geometry](../../lean/Canon/Covariant/Geometry.lean) · `geometric_iff`, `sample_separator` |
| Comparing multiplication phases on representative stabilisers | [Gauge descent](gauge-descent.md) | [GaugeDescent](../../lean/Canon/GaugeDescent.lean) · `Skeleton.descent_identity`, `lift_exact`, `compare_iff` · [BarDescent](../../lean/Canon/BarDescent.lean) · `Bar.classify_on_loops`, `free_witness` |
| Stabiliser generators for arbitrary right actions | [Schreier](schreier.md) | [Schreier](../../lean/Canon/Schreier.lean) · `Schreier.schreier_generates`, `fromTree_exact` |
| Exact membership and order for a valid chain | [Stabiliser chains](chain.md) | [Chain](../../lean/Canon/Chain.lean) · `Chain.sift_sound`, `chain_exact` |
| Executable chain construction and generator compression | [Building a chain](build-chain.md) | [BuildChain](../../lean/Canon/BuildChain.lean) · `BuildChain.build_exact`, `build_complete`, `compress_exact` |
| Faithful position, label and sign encoding | [Embedding](embedding.md) | [Embedding](../../lean/Canon/Embedding.lean) · `Embedding.faithful`, `step_eq`, `signed_orbit_iff`, `odd_stabiliser_iff` |
| Minimum and entire stabiliser from a covering trace | [Coset search](coset.md) | [Coset](../../lean/Canon/Coset.lean) · `Coset.verify_exact`, `Exact.signs`, `Exact.zero_iff` |
| Concrete bound, chain verification, certified replay and explicit reference production | [Replay](coset-replay.md) | [CompactCoset](../../lean/Canon/CompactCoset.lean) · `CompactCoset.check_verified`, [CosetCheck](../../lean/Canon/CosetCheck.lean) · `CosetCheck.solve_complete`, `Verified.agree` |
| Two matchings, their cycles and connectivity | [Alternating cycles](alternating.md) | [Alternating](../../lean/Canon/Alternating.lean) · `Alternating.decompose_spec`, `profile_eq_iff`, `connected_iff_profile_length` |
| Bijection between wiring classes and partitions | [Wirings](wiring.md) | [Wiring](../../lean/Canon/Wiring.lean) · `Wiring.signature_eq_iff`, `signature_range`, `stabiliserBij`, `classes_ten` |
| Order and sign for a family of alternating cycles | [Cycle symmetries](cycle-symmetry.md) | [CycleSymmetry](../../lean/Canon/CycleSymmetry.lean) · `CycleSymmetry.family_order`, `family_parity`, `transported_odd_iff` |
| Enumeration, survival counts and the $20!$ sum | [Counting partitions](partitions.md) | [Partitions](../../lean/Canon/Partitions.lean) · `Partitions.count_partitions_ten`, `count_surviving_ten`, `orbitCount_sum_ten` |
| Stabiliser order and survival for arbitrary paired wirings | [Paired wirings](paired.md) | [Paired](../../lean/Canon/Paired.lean) · `Paired.paired_blocks_exact`, `survivors_ten`, `connected_survivors_ten` |
| Orbit sizes, exact division and the factorial sum for all pair counts | [Fibres](wiring-orbit.md) | [WiringOrbit](../../lean/Canon/WiringOrbit.lean) · `Wiring.orbit_size`, `Partitions.orbitCount_mul_div`, `orbitCount_sum` |
| Streaming partitions without omissions or repetitions | [Successor](successor.md) | [Successor](../../lean/Canon/Successor.lean) · `Successor.no_between`, `signatures_nodup`, `signatures_perm` |
| Paired certificate acceptance, classification and existence | [Complete checker](pair-check.md) | [PairCheck](../../lean/Canon/PairCheck.lean) · `reaches_iff` · [PairVerify](../../lean/Canon/PairVerify.lean) · `verify_iff`, `images_iff` · [PairNormal](../../lean/Canon/PairNormal.lean) · `representative_exact`, `has_certificate` |
| Torus equivalence and dual cycles | [Torus](torus.md) | [Torus](../../lean/Canon/Torus.lean) · `Echelon.classifies`, `Echelon.alternative` · [Elimination](../../lean/Canon/Elimination.lean) · `eliminate`, `echelon` · [Turn](../../lean/Canon/Turn.lean) · `roots`, `klein_classes` |
| Twisted transporters and SPT classes | [Pointed](pointed.md) | [Pointed](../../lean/Canon/Pointed.lean) · `associativity_iff`, `Klein.classify`, `parity_obstruction` · [Bar](../../lean/Canon/Bar.lean) · `classify`, `classify₃`, `realise` |
| Twisted groupoid centres, regular classes and gauge transport | [Inertia](inertia.md) | [Inertia](../../lean/Canon/Inertia.lean) · `centre_iff`, `shift_mul`, `verified_obstruction`, `centre_dim`, `Klein.dimensions` |
| Rust-to-Lean phase witnesses | [Replay](pointed.md#replay-rust-witnesses-in-lean) | [PhaseCheck](../../lean/Canon/PhaseCheck.lean) · `gauge_iff`, `excludes`, `complete` |
| Crossed duality and heptagons | [Crossed](crossed.md) | [CrossedNumber](../../lean/Canon/CrossedNumber.lean) · `Root.same_sound` · [Crossed](../../lean/Canon/Crossed.lean) · `check_sound`, `coherent` |
| Crossed gauge, stacking and obstructions | [Crossed](crossed.md) | [CrossedGauge](../../lean/Canon/CrossedGauge.lean) · `inequivalent`, `layer_exchanges`, `swapped_obstructed` |
| Gauged fusion, modular data and Verlinde relations | [Crossed](crossed.md) | [CrossedGauging](../../lean/Canon/CrossedGauging.lean) · `gauged_is_ising_pair`, `pair_modular`, `layers_bijective` |
| Fibonacci and Yang–Lee associators | [Fusion and gauges](fibonacci.md#b-gauge-classes) | [Fibonacci](../../lean/Canon/Fibonacci.lean) · `cells_exact`, `pentagon_iff`, `forced`, `sufficient` · [FibonacciClass](../../lean/Canon/FibonacciClass.lean) · `classification`, `equivalent_iff` |
| Galois action, dimensions and positivity | [Fields and metrics](fibonacci.md#e-positive-and-orthonormal-bases) | [FibonacciConjugate](../../lean/Canon/FibonacciConjugate.lean) · `conjugate_inequivalent`, `no_character`, `powers_fibonacci` · [FibonacciPositive](../../lean/Canon/FibonacciPositive.lean) · `positive_iff`, `orthogonal_iff` · [FibonacciField](../../lean/Canon/FibonacciField.lean) · `two_classes`, `no_orthogonal` |
| Braided Fibonacci classes and torus data | [Braiding and modularity](fibonacci.md#f-braidings) | [FibonacciBraid](../../lean/Canon/FibonacciBraid.lean) · `braided_classification`, `four_roots` · [FibonacciModular](../../lean/Canon/FibonacciModular.lean) · `torus`, `verlinde`, `nondegenerate_iff` |
| Braid matrices and link closures | [Paths and traces](fibonacci.md#h-the-braid-group-on-any-number-of-strands) | [FibonacciPaths](../../lean/Canon/FibonacciPaths.lean) · `mul_assoc'`, `far` · [FibonacciStrands](../../lean/Canon/FibonacciStrands.lean) · `cross_uncross`, `yang_baxter` · [FibonacciMarkov](../../lean/Canon/FibonacciMarkov.lean) · `closure_markov`, `closure_skein`, `closure_mirror` |
| Infinite projective order on a fixed charge | [Three strands](fibonacci-projective.md) | [FibonacciOrder](../../lean/Canon/FibonacciOrder.lean) · `trace_powers`, `trace_ne_two`, `infinite_order` · [FibonacciProjective](../../lean/Canon/FibonacciProjective.lean) · `determinant_powers`, `projective_powers` |
| Bounded enumeration of fusion paths | [Path budget](fibonacci-limits.md) | [FusionBudget](../../lean/Canon/FusionBudget.lean) · `exact_count`, `over_iff`, `prune_exact`, `stop`, `fits` |
| Fusion gauge criteria and channel counts | [Fusion](fusion.md) · [Proof coverage](category.md#proof-coverage-for-the-fusion-algorithms) | [FusionGauge](../../lean/Canon/FusionGauge.lean) · `Diagonal.equivalence`, `square_obstruction` · [FusionSpace](../../lean/Canon/FusionSpace.lean) · `Character.unique`, `count_exact` |
| Pointed, crossed and fusion conversions | [Category](category.md) | [Category](../../lean/Canon/Category.lean) · `pull`, `symmetry_gauge`, `twist`, `cup` |
| Ising classification after gauge fixing | [Reduced table](ising.md#deriving-the-table-from-the-pentagon) | [IsingClass](../../lean/Canon/IsingClass.lean) · `Ising.Reduced.classification` |
| Exact Ising pentagons, gauges and defect powers | [Ising](ising.md) | [Ising](../../lean/Canon/Ising.lean) · `Ising.pentagon`, `corruption`, `indicator_invariant`, `million`, `no_dimension` |
| Quartic graphs, rational curvature bases and ordinary reductions | [Quartic atlas](quartic.md) | [Quartic](../../lean/Canon/Quartic.lean) · `Quartic.extensions_exact`, `Quartic.Tensor.tensor_inverse`, `Quartic.normal_form`, `Quartic.reduction_exact`, `Quartic.verifyBasis_iff`, `Quartic.Ordinary.verify_exact`, `Quartic.Certificate.accepted` |
| Exact counts, intermediate bounds and checked conversion | [Digit arithmetic](order.md) | [Order](../../lean/Canon/Order.lean) · `add_spec`, `product_spec`, `div_fits` · [OrderOps](../../lean/Canon/OrderOps.lean) · `fused_loop_spec`, `divRem_spec`, `multiply_spec`, `less_iff`, `checkedSub_spec`, `narrow_spec` |
| Character after imposing loop and parallel-edge symmetries | [Edge symmetries](quartic-character.md) | [Character](../../lean/Canon/Quartic/Character.lean) · `Character.transport`, `diagonal_invariants`, `cycle_trace` |
| Compact quartic keys, scalar and basis ranks and uniform draws | [Index](quartic-index.md) | [Index](../../lean/Canon/Quartic/Index.lean) · `Index.quartic_round_trip`, `scalar_inverse`, `inverse`, `order`, `sample_fibre`, `sample_inverse` |
| Complete basis from a packed directory and global rank resolution | [Packed replay](quartic-index.md#independent-packed-file-replay) | [Directory](../../lean/Canon/Quartic/Directory.lean) · `Directory.certified`, `resolve` |
| Signed rational basis on literal mate words | [Compact replay](quartic-compact.md) | [Complete](../../lean/Canon/Quartic/Complete.lean) · `Compact.complete_sound`, `Compact.Complete.basis`, `reduce`, `dimension` |
| Odd-determinant bases of single contractions | [Ordinary replay](quartic-ordinary.md) | [OrdinaryAtlas](../../lean/Canon/Quartic/OrdinaryAtlas.lean) · `Ordinary.complete_sound`, `Ordinary.Complete.basis`, `reduce`, `word_inj` |
| Sparse rational identities and separating probes | [Sparse sums](quartic-sparse.md) | [Sparse](../../lean/Canon/Quartic/Sparse.lean) · `Sparse.direct_sum`, `add_scaled`, `identity`, `witness` · [Probes](../../lean/Canon/Quartic/Probes.lean) · `Sparse.equal_iff`, `separates`, `raw_expansion` |
| Complete quartic atlas, graph symmetry and global dimension | [Atlas checker](quartic-check.md) | [QuarticCheck](../../lean/Canon/QuarticCheck.lean) · `QuarticCheck.check_sound`, `QuarticCheck.Atlas.dimension`, `QuarticCheck.complete_sound` |
| Quartic character averages, elimination and exact counts | [Quartic counts](quartic-counts.md) | [QuarticCounts](../../lean/Canon/QuarticCounts.lean) · `QuarticCounts.diagram_count`, `curvature_count`, `contraction_dimension` |
| Coset pruning and transport of stabilisers | [Search tree](coset-search.md) | [CompactCoset](../../lean/Canon/CompactCoset.lean) · `CompactCoset.check_verified` for the emitted certificate |
| Sorting repeated blocks, signs and multiplicities | [Sorting](block-sort.md) · [Reference](block-reference.md) | [Blocks](../../lean/Canon/Blocks.lean) · `Blocks.blocks_exact`, [protocol](../../lean/Canon/BlockProtocol.lean) · `Blocks.run_exact` for shapes without cells |
| Signed operations on written tensor products | [Tensor model](tensor-model.md) · [Typed replay](tensor-replay.md) | [TensorSemantics](../../lean/Canon/TensorSemantics.lean) · `Tensor.Verified.written_iff`, `cancel_iff`, `least`, `product` |
| Sparse graph search and signed lifts | [Graph proof](sparse.md) · [Tensor proof](sparse-tensor.md) | [SparseReplay](../../lean/Canon/SparseReplay.lean) · `sound`, `Verified.both`, [SparseOrder](../../lean/Canon/SparseOrder.lean) · `checked_bound` for a lower bound |
| Interpreting sparse witnesses as incidence maps | [Signed lifts](sparse-tensor.md) | [SparseIncidence](../../lean/Canon/SparseIncidence.lean) · `checked_iso`, `checked_automorphisms` |
| Search under specified pruning and equivariance hypotheses | [Search tree](sparse.md) | [SparseSearch](../../lean/Canon/SparseSearch.lean) · `minimum`, `full` |
| Executable coverage of the coloured refinement tree | [Coverage](sparse-coverage.md) | [Tree](../../lean/Canon/SparseCoverage/Tree.lean) · `Leaf.transport` · [Replay](../../lean/Canon/SparseCoverage/Replay.lean) · `replay_sound` · [Check](../../lean/Canon/SparseCoverage/Check.lean) · `sound`, `Verified.attained` |
| Global canonicality, all automorphisms, exact order and certificate existence | [Coverage](sparse-coverage.md) | [Exact](../../lean/Canon/SparseCoverage/Exact.lean) · `exact_result`, `Verified.canonical`, `Verified.transports`, `Verified.bound_to_input` · [Complete](../../lean/Canon/SparseCoverage/Complete.lean) · `complete`, `has_certificate` |
| Full signed tensor stabiliser, all transports, graph-order product and cancellation iff | [Signed coverage](sparse-tensor.md#exact-signed-coverage) | [Lifts](../../lean/Canon/SparseTensorCover/Lifts.lean) · `full` · [Verify](../../lean/Canon/SparseTensorCover/Verify.lean) · `verify_sound`, `Verified.automorphisms`, `Verified.transports` · [Order](../../lean/Canon/SparseTensorCover/Order.lean) · `fibre`, `Verified.order` · [Written](../../lean/Canon/SparseTensorCover/Written.lean) · `sound`, `Solution.canonical`, `Solution.cancel_iff`, `Solution.product` |
| Incidence graphs, all flag transports and lifted generators | [Flag incidence](flag-incidence.md) | [Iso](../../lean/Canon/FlagIncidence/Iso.lean) · `isoBij` · [Exact](../../lean/Canon/FlagIncidence/Exact.lean) · `checked_full`, `checked_order`, `checked_routes` |
| Raw quartic words, cuts, agreement with checked frames and signs | [Flag incidence](flag-incidence.md) | [Glued](../../lean/Canon/FlagIncidence/Glued.lean) · `prefix_result`, `whole_result`, `Framing.agree`, `Framing.signed` · [Binding](../../lean/Canon/FlagIncidence/Binding.lean) · `quartic_bound`, `piece_bound`, `swap_iff` |
| Open slots, normal boundary kernel, quotient and both glued piece reports | [Flag incidence](flag-incidence.md) | [Local](../../lean/Canon/FlagIncidence/Local.lean) · `Local.result` · [Quotient](../../lean/Canon/FlagIncidence/Quotient.lean) · `piece_result`, `Transport.kernel_normal`, `Transport.quotient_mul` · [Agreement](../../lean/Canon/FlagIncidence/Agreement.lean) · `piece_frame_result`, `Side.effect_at`, `PieceReplay.Agreement.boundary`, `gluing_agree`, `closed_agree` |
| Parity lifts of cubic gadgets and geometric colour refinement | [Sparse specialisations](sparse.md) | [SparseCFI](../../lean/Canon/SparseCFI.lean) · `lifts_exact`, `lifts_count` · [SparsePlane](../../lean/Canon/SparsePlane.lean) · `mark_invariant` |
| Flat rank-one contractions and their full stabiliser | [Vectors](vector.md) | [VectorCheck](../../lean/Canon/VectorCheck.lean) · `VectorContraction.check_verified`, `check_iff` |
| Connected components, repeated classes, full and pinned groups | [Components](component-replay.md) | [ComponentCheck](../../lean/Canon/ComponentCheck.lean) · `Component.Solution.exact`, `vanishes`, `alternating` · [ComponentConnectivity](../../lean/Canon/ComponentConnectivity.lean) · `Solution.connected` |
| Complete lists of marked gluings and their stabilisers | [Open networks](open.md) | [OpenReplay](../../lean/Canon/OpenReplay.lean) · `Open.Replay.check_verified`, `Open.typed_gluings_exhaust` |
| Counting typed matchings and projecting paired symmetries | [Counting and augmentation](open.md#a-polynomial-instead-of-a-branching-tree) | [OpenPolynomial](../../lean/Canon/OpenPolynomial.lean) · `typedFast_order`, `roll_correct`, `width` · [OpenExtension](../../lean/Canon/OpenExtension.lean) · `Wick.project_pair`, `Typed.force_left`, `Typed.force_right` |
| One closed quartic matching from caller slots, its representative, groups and signs | [Glued replay](glued.md) | [Protocol](../../lean/Canon/Glued/Protocol.lean) · `Glued.Protocol.replay_sound`, `replay_consequences` · [Check](../../lean/Canon/Glued/Check.lean) · `Glued.check_sound`, `Verified.uniqueSigns` · [Boundary](../../lean/Canon/Glued/Boundary.lean) · `compatible_iff`, `Verified.boundary` |
| Ordinary coordinates from one full flag group | [Glued replay](glued.md) | [Spectrum](../../lean/Canon/Glued/Spectrum.lean) · `Glued.probes_iff` · [Curvature](../../lean/Canon/Glued/Curvature.lean) · `curvature_sound` · [Literal](../../lean/Canon/Glued/Literal.lean) · `literal_iff`, `literal_basis` |
| Composing labelled quartic pieces before or after coefficient reduction | [Glued composition](glued.md#b-composition-before-or-after-reduction) | [Positions](../../lean/Canon/Glued/Positions.lean) · `Glued.Descent.join_slots` · [Lines](../../lean/Canon/Glued/Lines.lean) · `Reading.commutes`, `Reading.checked`, `Reading.composed` · [Composition](../../lean/Canon/Glued/Composition.lean) · `Bianchi.commutes` · [Relations](../../lean/Canon/Glued/Relations.lean) · `Bianchi.reduced_checked` |
| All contractions by cutting and reassembling typed products | [Wick contractions](wick.md) | [Wick](../../lean/Canon/Wick.lean) · `Wick.glue_split`, `split_glue`, `augment`, `same_cut`, `double_count`, `placements_cover` |
| QED enumeration, coverage and cuts | [QED generation](qed.md) | [QEDCoverage](../../lean/Canon/QEDCoverage.lean) · `exhaustive`, `annihilation_proper`, [QEDCuts](../../lean/Canon/QEDCuts.lean) · `deletion_iff`, [QEDReplay](../../lean/Canon/QEDReplay.lean) · `accepted_one` |
| One oriented fermion circle, exact counts, two-chord split and replay | [QED chords](qed-chords.md) | [QEDChords](../../lean/Canon/QEDChords.lean) · `Single.canonical`, `Single.classification`, `Single.order`, `Single.unique_decoration`, `mem_tables`, `count_closed`, `Single.split_exact`, `graph_part_count`, `Replay.accepted` · [General replay](../../lean/Canon/QEDChords/Coverage.lean) · `QEDReplay.accepted_one_complete` |
| QED graphs, signs, single-edge deletion and tensor translation | [QED graphs](qed-graph.md) | [Canonical](../../lean/Canon/QEDGraphCanonical.lean) · `complete`, `order_exact`, [Sign](../../lean/Canon/QEDGraphSign.lean) · `negative_eq_contraction`, [Bridge](../../lean/Canon/QEDGraphBridge.lean) · `irreducible_iff`, [Ports](../../lean/Canon/QEDPorts.lean) · `network_iff` |
| Directed QED answers, marked transport cosets and placement counts | [Propagator marks](qed-mark.md) | [Mark](../../lean/Canon/QEDGraphMark.lean) · `scan_members`, `stabiliser_group`, `transport_coset`, `marked_complete`, `multiplicity_exact`, `scalar_action` · [Replay](../../lean/Canon/QEDReplay.lean) · `accepted_mark`, `mark_bound` |
| QED census from recurrences and kernel-computed reference values | [QED counts](qed-counts.md) | [QEDCounts](../../lean/Canon/QEDCounts.lean) · `diagrams_exact`, [QEDReferences](../../lean/Canon/QEDReferences.lean) · `bhabha_five`, `bhabha_six`, `annihilation_connected` |
| Primitive quartic graphs, decompletions and cuts | [Power counting](primitive.md) · [Census](primitive-census.md) | [Primitive](../../lean/Canon/Primitive.lean) · `primitive_iff_subgraphs`, `check_iff_deletion`, `deletion_connected` · [Flow](../../lean/Canon/PrimitiveFlow.lean) · `two_paths`, `maximal` |
| Period moves and products modulo supplied identities | [Move witnesses](primitive-moves.md) | [Twist](../../lean/Canon/PrimitiveTwist.lean) · `verify_iff`, [Quotient](../../lean/Canon/PrimitiveQuotient.lean) · `forest_exact`, [Products](../../lean/Canon/PrimitiveProducts.lean) · `exact_words` |
| Repetition with exchange of identical factors | [Wreath powers](power.md) | [Power](../../lean/Canon/Power.lean) · `Power.check_verified` |
| Projecting local sign changes to one shared sign | [Projection](power.md) | [SharedSign](../../lean/Canon/SharedSign.lean) · `SignedImage.shared_exact`, `SignedImage.power_order` |
| Exact connected counts and inversion from totals | [Multisets](connected.md) | [Connected](../../lean/Canon/Connected.lean) · `Connected.check_iff`, `unique`, `certificate_sound`, `has_certificate` |
| Pair coordinates and braid representation | [Defects](defect.md) · [Lean derivation](defect-replay.md) | [Defect](../../lean/Canon/Defect.lean) · `coordinates`, `within`, `across` · [DefectClifford](../../lean/Canon/DefectClifford.lean) · `gamma_anti`, `exchange_odd` · [DefectBraid](../../lean/Canon/DefectBraid.lean) · `transport`, `exchange_artin` |
| Measurements, ancillas and alternating cycles | [Projections](defect-replay.md#2-measurement-semantics) | [DefectMeasure](../../lean/Canon/DefectMeasure.lean) · `repair`, `post_live` · [DefectBorn](../../lean/Canon/DefectBorn.lean) · `probability` · [DefectProtocol](../../lean/Canon/DefectProtocol.lean) · `distant`, `measurement_exchange`, `Cycle.cycle` |
| Signed matching and independent trace replay | [Replay](defect-replay.md#3-typed-replay-and-the-trust-boundary) | [DefectLedger](../../lean/Canon/DefectLedger.lean) · `initial_realises`, `cross_realises`, `cut_realises` · [DefectTrace](../../lean/Canon/DefectTrace.lean) · `check_sound`, `run_exact`, `calibrate` |
| Signed cycle powers and a million-strand full twist | [Powering](defect-replay.md#4-a-full-twist-on-one-million-defects) | [DefectPower](../../lean/Canon/DefectPower.lean) · `Motion.jump`, `million_channel` · [DefectSector](../../lean/Canon/DefectSector.lean) · `trace_charge`, `million_scalar`, `million_live` |

See the [handoff](../handoff.md) for the limits of these results.

## Reproduce the checks

- `make audit` builds the library, runs [the axiom audit](../../lean/Audit.lean)
  and replays local modules with Lean's kernel.
- `make replay` replays the library and its dependencies in a fresh kernel
  environment. This uses the same kernel implementation.
- `make check` runs the local audit, Rust tests and cross-language tests.
- `make tables-check` generates and kernel-checks the connected-count
  certificates for the four [published tables](../data/quartic-counts.csv).

The axiom audit covers the declarations imported by [Canon](../../lean/Canon.lean).
It also rejects any source under `lean/Canon/` absent from the import graph.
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
