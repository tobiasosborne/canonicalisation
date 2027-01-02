# Handoff · 2 January 2027

**`main` holds two independent parts and an optional bridge.** The
stabilised Rust and Lean library fills the repository outside `research/`
and `bridge/`. The analytic QED calculation lives in
[research/qed](../research/qed/README.md), with its own checks. The library
build, tests and packages read neither directory. The
[bridge](#how-the-two-parts-meet) uses both parts.

- The **library** merges all six branches saved under `wip/2026-12-29/`,
  each with its unfinished item completed. [Below](#what-the-library-pass-added) we list what a caller
  gains. The sixteen-loop census remains paused.
- The **research** has the three-loop coefficient of one sector for every
  even photon number from 4 to 100, under stated hypotheses. The sector has one
  electron loop and only one-particle-irreducible, all-plus contributions.
  There is no formula for all photon numbers.

| Branch | What it holds |
|---|---|
| `main` | Everything. Merges go here first |
| `stabilisation/library` | The library without `research/`, kept for review. Outside `research/` it differs from `main` only in `README.md`, `AGENTS.md`, `bridge/`, this page, the [QED guide](qed.md) and the [QED programme](qed-programme.md) |
| `research/qed-analytic` | The research history. Its `research/` directory equals the one in `main` |
| `wip/2026-12-29/*`, `wip/2026-12-31/*` | Saved drafts, superseded by the merged versions and left as they were |

Work on the research stopped on 31 December with six unfinished drafts.
All six have been checked, completed and merged. The
[integration record](../research/qed/integration.md) says where each result
lives, which command checks it and what it leaves open.

**Known limitation of the history.** Three commits of the release branch,
`6a6ea33`, `8c2ce85` and `7b3403d`, show absolute home directory paths of
the development machine in `benches/baseline.md`, `benches/baseline.py`
and `docs/measurements/stabilisation.meta`. The last of the three removed
them. Commits before `e356138` contain such paths too, and two archived
review notes in `archive/v1/docs/review-2026-11/` still do. The history
was deliberately not rewritten.

### How the two parts meet

At four photons and two internal photons the two parts describe the same
630 labelled diagrams. The optional [bridge](../bridge/qed/README.md) uses this.
It matches the library's diagrams with the research's directed words one by
one. It takes the classes, representatives, stabilisers and weights from the
library and evaluates the research integrand only on the representatives, 61
for the all-plus state and 117 for ++−−. The weighted sums equal the stored
three-loop claims over $\mathbb Q(d)$. Lean proves that the accepted classes
are the diagrams isomorphic to a moved representative, and the sum formula for
any integrand with one value on each class. The full check decides that
property on all 630 diagrams. Lean does not see the integrand.

The moves and their signs are supplied by the bridge. At order $xy$ in the
all-plus frame 8 of the 16 moves have sign −1. The library then finds 5 classes
with an odd symmetry and 56 whose members cancel in pairs. So the sum is
zero for every integrand that follows the signs, with **none** evaluated.
Lean proves that step for any data its check accepts, and the check runs on the
630 diagrams in Lean's evaluator. The full check decides on all 630 diagrams
that this integrand follows the signs, and shows that unsigned weights give a
wrong, nonzero answer.

The [labelled four-photon sum](../research/qed/labelled/README.md) keeps its own
list as an independent comparison. It agrees with the calculation in a
constant background field, where no photon is labelled. At six photons the
bridge matches and classifies 45,360 diagrams and evaluates none. From six
photons on, only the background calculation has been evaluated.

The bridge lives on `main` only, in `bridge/`, and is not part of `make check` or
`research/qed/check.sh`. Nothing in the library uses a research result, and no
research check imports the library. Both read the same
[toolchain pin](../lean/lean-toolchain).

### What was tested

"Tonight" means the night of 2 January 2027, on one laptop with Linux Mint
22.3, Rust 1.99.1 and the [pinned Lean toolchain](../lean/lean-toolchain).

| Command | Revision | Result | Time |
|---|---|---|---|
| **Run tonight, library, from a fresh clone** | | | |
| `make rust-test` and `make lean`, side by side | `46bda00` | Passed. 545 tests, 8 skipped | 3.5 min |
| `make check` | `46bda00` | Passed. The Lean audit covers 24,918 declarations in 338 modules | 4.6 min after the two builds |
| `make check` again, with the new documents | `17b76b8` | Passed | 3.3 min |
| `make deep-check`, which adds the curvature, atlas, table, QED and million-item checks | `17b76b8` | Passed | 4.3 min |
| `make replay`, fresh Lean kernel | `46bda00` | Passed | 5.8 min |
| `cargo +1.85.0 test --locked` | `46bda00` | Passed. 545 tests, 8 skipped | 3.4 min |
| `cargo package --locked`, then its test suite | `46bda00` | Passed. 545 tests, 8 skipped. The package holds 287 files, none from `research/` | 1.3 min for the suite |
| `make book` | `164db80` and this page | Passed | 1 min |
| **Run tonight, research, from a clean export** | | | |
| `bash research/qed/check.sh --full` | `b9fd310` | Passed | 12 min |
| `bash research/qed/check.sh --extended` | `1fae446` | Passed | 30 min |
| `bash research/qed/check.sh --quick` | `3e747aa` | Passed | 4 min |
| `bash research/qed/exchange/check.sh --hundred`, the 100-photon row by Wick rank | `089bd2b` | Equal to the stored row | 7 min |
| `bash research/qed/exchange/stream.sh`, which generates all 49 rows of the crossed stream again | `089bd2b` | Equal to the stored rows | 69 min |
| `bash research/qed/adjacent/check.sh --full` | `c707d6f` | Passed | 3 min |
| The adjacent part in position space at 14 to 22 photons, now `adjacent/direct.py` | `553217d` | Equal to the stored rows | 47 min, in parallel |
| **Run last, on the final tree, from a fresh clone, each exit code recorded** | | | |
| `bash research/qed/check.sh --full` | `6b74d8a` | Passed | 10 min |
| `bash research/qed/check.sh --extended` | `6b74d8a` | Passed | 23 min |
| `make check` | `6b74d8a` | Passed. The Lean audit covers 24,918 declarations in 338 modules | 5 min |
| `make book` | `6b74d8a` | Passed, 133 chapters | 1 min |
| **Run for the bridge, one at a time, from a fresh clone** | | | |
| `bash bridge/qed/check.sh`, first run including both builds | `2b93bf1` | Passed. 630 diagrams matched, 61 and 117 evaluated, both stored claims recovered | 1.5 min |
| `bash bridge/qed/check.sh --full` | `2b93bf1` | Passed. All 630 diagrams evaluated in both frames, one value on every class | 6.4 min |
| `bash research/qed/check.sh --quick`, in an export without the library or the bridge | `2b93bf1` | Passed | 2.2 min |
| `make check` | `2b93bf1` | Passed. Lean audit unchanged, 24,918 declarations in 338 modules | 5 min |
| `make book` | `2b93bf1` | Passed, 133 chapters | 1 min |
| **Run after an independent review of the bridge, one at a time, from a fresh clone** | | | |
| `bash bridge/qed/check.sh`, first run including both builds | `95fc875` | Passed. The library's readers refuse each damaged claim for the stated reason | 1.5 min |
| `bash bridge/qed/check.sh --full` | `95fc875` | Passed. One value on every class in both frames | 6.3 min |
| `bash research/qed/check.sh --quick`, in an export without the library or the bridge | `95fc875` | Passed | 2.1 min |
| `make check` | `95fc875` | Passed. Lean audit unchanged | 4.8 min |
| `make book` | `95fc875` | Passed, 133 chapters | 0.8 min |
| **Run with the library's signs at order $xy$, one at a time, from a fresh clone** | | | |
| `bash bridge/qed/check.sh`, first run including both builds | `e6f9250` | Passed. 315 odd transports, of which 15 lie in the 5 classes forced to zero, no integrand needed at that order, nine changes of sign refused in Lean | 1.6 min |
| `bash bridge/qed/check.sh --full` | `e6f9250` | Passed. All 630 values follow the signs under all 16 moves, their sum is zero, unsigned weights give a nonzero answer | 6.4 min |
| `make book` | `e6f9250` | Passed, 133 chapters | 0.8 min |
| **Run after an independent review of the signs, one at a time, from a fresh clone** | | | |
| `bash bridge/qed/check.sh`, first run including both builds | `d24ee45` | Passed. Same counts as above | 1.9 min |
| `make book` | `d24ee45` | Passed, 133 chapters | 0.9 min |
| **Recorded earlier tonight** | | | |
| The run that produced the 49 stored rows | `8f259f3` | Poles and $X_r$ equal to the four-dimensional and lower-loop values. The [record](../research/qed/matching/streamed.md) has the digests | 75 min |
| **Unresolved** | | | |
| The three-loop limit, and every statement for all $n$ | | Open, see [below](#risks-and-open-questions-in-the-research) | |

The library sources at `46bda00` and `24d4b54` are the same, and later commits
on `main` leave them unchanged. Except for the bridge runs, the jobs ran side by side, so the
times are longer than they would be alone.

The review counted the 630 and 45,360 diagrams and every class in the
[table of the bridge](../bridge/qed/README.md) again with a separate short
script that uses neither part, and found the same numbers. The commit that
adds the review's rows changes only this page.

The rows on signs are also followed by a change to this page only. The library and
`research/` are the same as at `95fc875`, so their own checks were not repeated.

The review of the signs changed wording only, so it did not repeat `--full`. It
derived the 16 signs again from the external state and counted the signed
classes with a separate script that uses neither part. All numbers agree.

### What the library pass added

| Area | What a caller gets | Where to read | Replayed by |
|---|---|---|---|
| Common answer | One view of the representative, every transport, the input stabiliser, the sign and the evidence, for five kinds of input | [Guide](answer.md), [proof](proofs/common-answer.md) | `make answer-check` |
| Quartic gluing | The full, marked and boundary groups of a closed diagram from raw slots, five signs and curvature coordinates. Reducing before or after gluing agrees when the attachment keeps its labels | [Guide](glued.md), [proof](proofs/glued.md) | `make glued-check` |
| Graph coverage | Global canonicality, all automorphisms and the exact order of a coloured graph. A proof with at most $n^2$ generator tables always exists | [Guide](sparse-coverage.md), [proof](proofs/sparse-coverage.md) | `make sparse-check` |
| Signed tensor coverage, experimental | On acceptance, the canonical word, the sign or forced zero, the full signed stabiliser and its order, for contractions whose factors have full slot symmetries | [Guide](sparse-coverage.md#signed-tensor-coverage), [proof](proofs/sparse-tensor.md#exact-signed-coverage) | `make sparse-check` |
| Incidence bridge | The groups of a gluing and its pieces recovered from graph coverage, with the boundary kernel as a normal subgroup | [Proof](proofs/flag-incidence.md) | `make flag-check` |
| QED diagrams | A selector for one closed electron cycle. With no electron legs, at least one photon leg and at least one loop, an accepted replay list is proved complete. Marked propagators with exact multiplicities, a direct list of one-circle diagrams and the two-chord split | [Guide](qed.md), [marks](proofs/qed-mark.md), [circles](proofs/qed-chords.md) | `make qed-check` |
| Measurement driver | One command that runs the three existing instruments on matched inputs and keeps every raw sample. One small baseline is recorded | [Method](../benches/baseline.md), [baseline](measurements/stabilisation.md) | `benches/baseline.py` |

**Physics boundary.** The library's QED code counts and classifies diagrams. With
one electron circle and two internal photons there are 630 labelled
diagrams for four external photons and 45,360 for six. One third
alternate and two thirds are adjacent, for every positive number of
external photons. The physical Wick sign of a diagram is kept apart from
the relabelling character, which is always positive. No mark forces a
diagram to vanish. The library computes no amplitude, counterterm or
loop integral.

### Limits of the library

Each page states its own limits. These are the ones most likely to
mislead a caller.

- **Evidence is recorded in Rust, proved in Lean.** A Lean checker gives
  its own verdict on a file. It does not upgrade a Rust answer. Quartic
  and open answers stay `Produced` in Rust even after Lean accepts them.
  A sparse answer, with or without coverage, reaches checked maps and a
  lower bound on the order, never `Exact`. Only word answers and QED
  answers have a complete Rust check. The QED one repeats the producer's
  traversal. The independent test is the Lean replay.
- **A fast sparse answer is a witness.** It certifies the displayed
  paths and a lower bound on the group. Use coverage for the whole
  group. Coverage can cost exponentially more.
- **Composition needs labelled endpoints.** Reducing two pieces and
  then joining them agrees with reducing the whole only when the
  attachment travels with the pieces. Renumbering the legs without
  changing the joining can change the signs and the curvature
  coordinates. Nothing is proved for bare orders, unlabelled piece
  classes or symmetry-factor weights.
  For the readings that keep the cut, the composed result is tied to
  the reported sign only when the transport leaves the cut in place.
  The producer often moves it. Rust still solves the closed curvature
  problem. No open-piece optimiser exists.
- **Signed coverage is experimental.** Every factor needs its full slot
  action. Replay builds a dense stabiliser chain. A size guard bounds
  its tables but nothing bounds its time. In the one
  [recorded sample](measurements/signed-coverage.md) replay took 0.04 s
  for 6 cubic factors and 14 s for 24, while the proof grew fourfold.
  There is no existence theorem for signed proofs and no common
  evidence view.
- **Claim text is not canonical.** Several readers accept leading zeros
  and repeated generator rows. Compare claims after parsing.
- **A surviving sign is not a non-zero value.** Zero is certified by an
  odd symmetry. A further linear relation or a fusion rule can still
  remove a term that passes.
- **No theorem covers the Rust code.** Parsing, file handling, native
  execution and every Rust producer are tested, not proved. See the
  [verification boundary](proofs/README.md#scope-of-verification).
- **The baseline is small and local.** It covers six quartic fixtures
  with five process samples each and five word fixtures, pinned to one
  CPU of a shared laptop. It locates costs on those inputs and predicts
  nothing about other workloads. We make no general claim about speed.

### Risks and open questions in the research

- **The three-loop ratio may not tend to the predicted value.** If the
  ratio $c_n^{(3)}/c_n^{(1)}$ has an expansion in powers of $1/n$, the 49 exact rows
  put its limit at $0.487334852\,(\alpha\pi)^2$. This agrees with
  $(\alpha\pi)^2/2-\alpha^2/8$ to about twelve digits, and not with the
  [prediction](qed-programme.md#3-turn-the-sequence-into-a-generating-function)
  $(\alpha\pi)^2/2$. Two extrapolations agree, and both recover the
  known two-loop limit. This is evidence at finite order for the ratio in
  this sector. The expansion is not proved and nobody outside the project has
  confirmed the coefficients. See the [growth page](../research/qed/growth/README.md).
- **The two values of $X_r$ share two inputs.** This crossed rational number
  comes from two integrations that agree at all 49 orders. Both read the heat
  kernel, Wick contractions and spin trace from
  [one file](../research/qed/series/kernel.py), and both use the finite
  two-loop term $V_1$. An error there would move both. The
  [worldline route](../research/qed/worldline/README.md) checks $V_1$ at
  every order, and the [independent package](../research/qed/independent/README.md)
  derives the trace again from the same heat kernel. The momentum calculation
  avoids the kernel, through eight photons only.
- **The adjacent finite part $A_r$ has one integration beyond 22 photons.** It
  enters every three-loop coefficient and thus the ratio above. The
  [later rows](../research/qed/adjacent/README.md)
  are recomputed only modulo the prime 65,537, from the same analytic
  formula. That formula agrees with a direct integration at the ten orders
  from $n=2$ to $11$. An error it makes only at higher orders would pass.
- **The second derivation has gaps.** The [independent package](../research/qed/independent/README.md)
  reads $X_r$, the adjacent finite part $A_r$ and the finite remainder $R_0$
  only to compare stored tables. It does not recompute them.
- **No standard level generates rows 9 to 50 of the crossed stream.** Run
  `bash research/qed/exchange/stream.sh` after any change to the generator. It
  takes over an hour. The [record](../research/qed/matching/streamed.md)
  lists the runs so far.
- **Key three-loop statements are unproved for all $n$.** These are the
  cancellation of the extra periods, the agreement of the two integrations and
  the limit. Lean checks algebra and finite data. The integrals, the regulator and
  the on-shell conditions are hypotheses.

- **The bridge tests the diagram list, the classes and the weights, not the
  integrand.** The stored claims it recovers came from the same integrand and
  reduction at other representatives. The quick check also assumes that the
  integrand has one value on each class, which only `--full` decides.
- **The signed moves are tested on one vanishing sum.** At order $xy$ in the
  all-plus frame the library's odd transports and odd symmetries cancel all
  630 diagrams. A nontrivial sign character always gives zero on a complete
  list, so this says nothing about a nonzero signed sum. That the integrand
  follows the signs is an argument on paper, which `--full` decides on the
  values. The quick check tries three diagrams and six of the 16 moves.

### Next discussion

For the research:

1. Can the large-order behaviour of the three-loop integrals be derived, so
   that the limit of the ratio is settled one way or the other?
2. Is there a recurrence in $n$ with a derivation valid at every step?
3. Which outside calculation could confirm one three-loop coefficient
   beyond four photons?

For the library:

1. Should Rust record an accepted Lean replay, so that `Exact` can be
   reached for coverage, quartic and open answers?
2. Which reading of the glued example should the first open-piece
   reduction target, now that composition is proved for labelled
   attachments?
3. Is signed coverage worth a work limit and a direct membership test
   before the QED calculation needs it?
4. Should the gluing producer choose transports that keep the cut, so
   that the composition theorem covers every cut reading it reports?
5. The [bridge](../bridge/qed/README.md) writes its own word problem to rename the
   photons of a diagram and reverse its arrows, one process per diagram.
   Should `qed` offer these classes directly, with one replay for a whole list?

**The goal is a [compiler for mathematical physics](vision.md).** We want
the cost of a calculation to follow the amount of genuinely distinct
mathematics it contains. Canonicalisation gives us the maps and symmetry
groups to compute directly with equivalence classes. How much of the
expansion can we skip while proving that the requested observable is
unchanged?

**The agreed sequence** is to stabilise the Rust library and its Lean
checks, then tackle [three-loop photon scattering](qed-programme.md).
The [five research programmes](vision.md#five-research-programmes) explain
what we want these phases to contribute. The library is stable and the
amplitude calculation has its first sector. The compiler is future work.

The [original project](../archive/README.md) is unchanged. The active
build uses Rust 1.85 or later and [Lean 4.37.1](../lean/lean-toolchain).

## Phase 1. Stabilise the library

**Scope.** Make the following contract available alongside the specialised
Rust interfaces. Callers should be able to reuse an answer in a second
calculation without running the search again.

$$
\operatorname{Canon}(X)=
(\widehat X,\operatorname{Trans}(X,\widehat X),\operatorname{Aut}(X),\chi,\mathcal P).
$$

Keep the representative, a compact description of **all** transports,
the stabiliser, its action on coefficients and the evidence for each
claim. Only invertible changes of presentation define equivalence.
Physical fusion can branch into several channels.

**Walkthrough.** Glue two four-slot vertices along four
parallel edges. Trace the example from [Wick assembly](wick.md) to a
[quartic topology](quartic.md) and its [coefficient equations](coefficients.md).

1. What changes when we [forget the cut](open-networks.md#forgetting-the-cut)?
   Track the boundary action, the symmetries fixing the boundary and the
   multiplicity of each gluing.
2. Can we canonicalise the topology once and reuse its stabiliser to
   obtain the scalar symmetry factor, an alternating sign or zero, and
   a curvature basis modulo Bianchi? Spell out the extra coefficient
   data and relations each reading needs.
3. What can Lean already replay? The [gluing theorem](proofs/coefficients.md#composing-before-or-after-reduction)
   assumes compatibility with the defining equations. Identify where
   the example establishes that premise and where evidence is missing.

The [independent reference](../tests/data/README.md) enumerates all 105
pairings of the eight flags. With four parallel lines it finds 24 gluings
of the fixed pieces, 24 marked symmetries and 48 full symmetries. The first
two counts answer different questions. With two parallel lines and a loop
on each side they become 2 and 8. This second case catches a lost boundary
kernel that the first example cannot detect.

### Evidence for this release

1. **One public result.** A caller can distinguish a witness, a lower
   bound and a complete answer. A resource limit leaves an explicit
   inconclusive result. The [guide](answer.md#read-the-evidence) tabulates
   what each check establishes. The [coverage checker](sparse-coverage.md)
   proves minimality and the full group for the proofs it accepts, in the
   order of its own search tree. The faster [sparse search](sparse.md)
   remains a witness.
2. **One reproducible example.** The [glued example](glued.md) agrees
   with the specialised solvers and an independent enumeration of all
   105 pairings. Replay accepts each correct claim and rejects every
   corrupted one in its suite, including a lost boundary symmetry and
   each wrong sign. The answers to the three walkthrough questions are
   in the [proof](proofs/glued.md). It follows
   the [Lamport and Lean proof standard](../CONTRIBUTING.md#mathematical-changes).
3. **One baseline is recorded.** The [measurement page](measurements/stabilisation.md)
   compares matched outputs across the common answer, the specialised
   paths and Traces, with raw samples and trust limits. It was taken at
   `a1fb47e` on a clean tree. The driver records time, peak memory and
   certificate size for every graph and gluing process, with node counts
   for Traces and coverage. Word answers have in-process times only. The
   fast graph search and the word solver expose no node count.

Keep existing entry points and file formats working. In particular, keep
the fast sparse path available when a caller wants a witness. Measure a
separate coverage proof on the same input. If two algorithms choose
different representative orders, compare the transported objects and
symmetries. The [algorithm roadmap](plan.md) explains the individual engines.

## Phase 2. Compute a physical amplitude

The [QED programme](qed-programme.md) began by recovering both known
two-loop light-by-light coefficients. The three-loop all-plus
contribution with one closed electron loop is now [computed](../research/qed/README.md)
through 100 photons. What remains is a formula for arbitrary even
multiplicity, a proof of the large-multiplicity behaviour and the other
sectors. Keep this sector distinct from the full scattering amplitude.

Judge the result on two questions. What physics could we calculate that
was previously out of reach? Which new reduction can another domain use
with the same proof? The [test of generality](vision.md#the-test-of-generality)
suggests one way to find out.

## What the library does

A canonical representative answers one question about a tensor or graph.
The map to it and the symmetries that fix it answer several more. They
tell us which changes of notation are allowed, whether a sign is forced,
which attachments are distinct, and which linear combinations survive.

The shared mathematics is [transport between representatives](proofs/skeleton.md)
and [reduction of coefficient equations to stabilisers](proofs/coefficients.md).
The implementations expose different interfaces and different levels of
evidence. The [proof index](proofs/README.md) pairs each structured argument
with the relevant Lean statements and their assumptions.

| Question | Entry point | Evidence and scope |
|---|---|---|
| Can I rewrite this tensor, or does it vanish? | [Written tensors](tensor.md), [cosets](coset.md), [paired wirings](paired.md) | The checked routes recover the allowed moves and signs. An odd stabiliser forces zero over the rationals. A surviving sign does not rule out a further linear identity. |
| Can I build larger diagrams from smaller ones? | [Open networks](open-networks.md), [Wick assembly](wick.md) | Boundary groups retain the internal kernel. Lean checks coverage of marked gluing lists. Rust also restores symmetries across forgotten cuts and checks the resulting multiplicities. |
| Can I work on a large graph? | [Sparse graphs](sparse.md), [coverage](sparse-coverage.md), [public examples](frontier.md) | The sparse checker certifies the displayed paths, zero witnesses and a subgroup order lower bound. A [coverage proof](proofs/sparse-coverage.md) adds global minimality and the full group, at a cost that can grow exponentially. |
| Can I reuse an answer? | [Common answer](answer.md), [gluing](glued.md) | Every answer has the same parts. A symmetry acts on the input first, then the transport. The answer names its convention, and its evidence says which parts were checked. |
| Can I compare sums? | [Phase equations](coefficients.md), [rational quotients](linear.md) | One phase checker serves signed words, curvature modes and twisted centres. The linear checker verifies normal forms and separating assignments for the supplied equations. |
| Can I decide equivalence of symmetry data? | [Pointed modules](proofs/pointed.md), [fusion](fusion.md), [Fibonacci](fibonacci.md), [crossed examples](proofs/crossed.md) | Fixed labelled actions have gauge witnesses or separating cycles. The non-invertible examples cover specified families and scalar fields. A fusion channel need not be a change of presentation. |

## Results worth reproducing

**Quartic diagrams.** The [degree-12 atlas](quartic-index.md) has
2,897,432 topologies and 309,771,466 curvature basis elements in stable
dimension. Compiled Lean independently rebuilt the packed basis, checked
[every compact descriptor](measurements/atlas-join.md#checking-the-explicit-compact-file)
supplied by Rust and accepted an [ordinary basis of individual contractions](measurements/atlas-join.md#a-second-basis-of-ordinary-contractions)
of the same dimension. The [degree-100 tables](quartic-counts.md) count
without constructing that catalogue. Their independent residue checks
have a different scope from the small kernel evaluations.

**Curvature with derivatives.** The [marked calculation](proofs/covariant.md)
regenerates 13,728 equations on 5,159 columns. The connected
$\{0,1,3\}$ family goes from 3,099 to 1,387, 442, 53 and 42 dimensions.
Keeping both coupled families and products gives 152 dimensions.
Lean checks raw queries in the supplied presentation and the rank of
the supplied sample matrix. The geometric conclusion assumes those
samples lift to the stated rational metric evaluations. The
[general generation argument](proofs/invar.md) is a paper proof.
Counts and independence tests for products of dual scalars are in the
tree. Explicit epsilon-product reductions and the full exact derivative
calculation at order twelve remain open.

**QED.** The [diagram guide](qed.md) specifies which legs are fixed and
which cuts and fermion cycles are kept. Four-loop annihilation gives
10,584 one-particle-irreducible diagrams before the Furry filter.
Five-loop connected Bhabha scattering gives 1,162,266. The large-order
series and the individually replayed catalogues are different computations.
For one electron circle the [direct enumerator](qed.md#generate-one-electron-circle-directly)
and an [independent oracle](../tests/qed_chord_oracle.py) agree on all
630 and 45,360 diagrams with two internal photons.

**Primitive massless quartics.** The [direct census](primitive-census.md)
reached 82,698,184 completed primitive graphs at fifteen loops. The
sixteen-loop run stopped after 18 of 64 parts. No total is claimed for
that run. The [period move calculation](primitive.md) reaches twelve
loops. Its combined class counts agree with the reference there. The
split-only calculation finds 1, 3 and 13 additional reductions at ten,
eleven and twelve loops respectively. The reason remains unresolved.
Lean checks cuts and supplied transformation witnesses in the stated
fragment. Neither the fast census nor the analytic period identities
are fully formalised. No numerical integral evaluation is implied.

**Structured computations.** The [vector path](measurements/vector-replay.md)
handles a million slots. The [defect simulator](defects.md) handles
a million defects within a projective state representation. Neither
measurement predicts the cost of an arbitrary tensor expression.
The [tensor](measurements/tensor.md) and [graph](measurements/sparse.md)
measurements distinguish finding an answer from checking it.

## Verification

The library contains 553 Rust tests, including 52 documentation tests.
A default run skips eight opt-in tests. The Lean audit covers 24,918
declarations across 338 modules.

At `24d4b54` four runs passed. `make deep-check` contains `make check`
and `make invar-full-check`. `make replay` checked the Lean library in a
fresh kernel. The suite passed on Rust 1.85, and so did the suite of the
packaged crate. Each run of the suite passed 545 tests and skipped
eight. Later commits change only documentation and recorded
measurements. `make check` and `make book` passed again at `8be2e4a`.
The library sources have not changed since. The [table above](#what-was-tested)
says what was repeated on `main`.

At the starting point `e356138` the suite passed 480 tests, including 37
documentation tests, on both the default toolchain and Rust 1.85, with the
same eight skipped. The Lean audit covered 20,861 declarations across 266
modules. The fresh kernel replay passed. The full derivative replay checked
seven hierarchies, six commutator queries and fifteen rejection cases.

Run the following commands from the repository root.

```sh
make check
make replay
cargo +1.85.0 test --locked
make invar-full-check
make book
bash research/qed/check.sh --quick   # the research, independent of the library
```

`make check` includes the primitive graph replay. `make replay` checks the
Lean library and dependencies in a fresh kernel environment. The
[reading edition](reading.md) is optional and requires Pandoc.
The larger atlas files and external reference datasets are generated
locally. Reproduction commands and file digests are linked above.

The theorem statements concern typed inputs. A successful compiled
replay checks a particular file subject to parsing, I/O and native
execution. A proof of the checker does not verify the entire Rust
producer. See the [verification boundary](proofs/README.md#scope-of-verification)
before relying on a result.
