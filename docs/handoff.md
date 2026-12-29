# Handoff · 29 December 2026

**Paused at the user's request on 29 December 2026.** All workers stopped.
The last integrated code checkpoint on `main` is `0f8cc02`. It includes
the common result, the glued-quartic calculation, sparse coverage and
flag checkers, the signed-word checker, and the rooted QED circle theorem
and independent chord oracle. The sixteen-loop census remains paused.

### Where to resume

The following branches on `origin` preserve unfinished work. Inspect them
individually before integrating. The last column identifies the first
unfinished item or known failure.

| Branch under `wip/2026-12-29/` | Saved tip | Resume here |
|---|---|---|
| `answer` | `9c19695` | Additional transport tests passed locally. The guide, structured proof and catalogue links remain open. |
| `glued` | `2f5e678` | Rebuild the executable and parser theorem together. Finish the curvature composition proof, mutation checks and documentation. |
| `sparse` | `f527a2d` | Check the new fixtures and Makefile integration. The draft links refer to unwritten proof pages. The tensor extension is pending. |
| `incidence` | `793c1e0` | Resolve the `prefixFrame` cast in `FlagIncidence/Glued.lean`. The bridge is outside the umbrella imports. |
| `qed-adapter` | `6fae374` | The single-cycle selector (`86569bf`) and Rust adapter (`5849c2a`) have focused checks. The Lean multiplicity proof has two elaboration errors. |
| `qed-chords` | `2469509` | The matching encoder is outside the umbrella imports. Finish its inverse, coverage count, two-chord split and replay tests. |

**Physics boundary.** The [independent oracle](../tests/qed_chord_oracle.py)
matched all 630 four-photon and 45,360 six-photon three-loop words in the
one-electron-loop sector. On `main` the even-cycle filter alone still
admits two-cycle substitutions. The sector selector is on the adapter
branch. No amplitude, counterterm or loop integral was computed.

**Checks before the stop.** During integration, `make deep-check` and
`make replay` passed. The packaged Rust snapshot passed 507 tests on
1.85 with eight ignored. The subsequent signed-answer replay passed
92 independent group cases and 22 claim and scope checks. The Lean
audit then covered 23,407 declarations across 309 modules. These runs
span successive checkpoints. Repeat the full verification on a fixed
revision before release. The final measurements and the end-to-end
glued example replay remain open.

**The goal is a [compiler for mathematical physics](vision.md).** We want
the cost of a calculation to follow the amount of genuinely distinct
mathematics it contains. Canonicalisation gives us the maps and symmetry
groups to compute directly with equivalence classes. How much of the
expansion can we skip while proving that the requested observable is
unchanged?

**The agreed sequence** is to stabilise the Rust library and its Lean
checks, then tackle [three-loop photon scattering](qed-programme.md).
The [five research programmes](vision.md#five-research-programmes) explain
what we want these phases to contribute. The compiler and amplitude
calculation are future work.

The baseline for this pass is `786c241` on `main`. The
[original project](../archive/README.md) is unchanged. The active build
uses Rust 1.85 or later and [Lean 4.37.1](../lean/lean-toolchain).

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
   inconclusive result. In particular, keep the [sparse search](sparse.md)
   coverage assumptions visible until a checker discharges them.
2. **One reproducible example.** The glued example agrees with the
   specialised solvers and a small independent enumeration. Replay
   accepts the correct result and rejects a corrupted witness. Follow
   the [Lamport and Lean proof standard](../CONTRIBUTING.md#mathematical-changes).
3. **One recorded baseline.** Repeat the [verification commands](#verification)
   on the candidate revision. Compare identical outputs against the
   specialised paths. Record work avoided, producer time, certificate
   size, peak memory and checker time. Identify the strongest applicable
   external baseline and report any gaps in coverage or performance.

Keep existing entry points and file formats working. In particular, keep
the fast sparse path available when a caller wants a witness. Measure a
separate coverage proof on the same input. If two algorithms choose
different representative orders, compare the transported objects and
symmetries. The [algorithm roadmap](plan.md) explains the individual engines.

## Phase 2. Compute a physical amplitude

After stabilisation, start the [QED programme](qed-programme.md) by
recovering both known two-loop light-by-light coefficients. Then
derive the three-loop all-plus contribution with one closed electron
loop, test the large-multiplicity prediction through 100 photons and
seek a formula for arbitrary even multiplicity. Keep that sector
distinct from the full scattering amplitude.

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
| Can I work on a large graph? | [Sparse graphs](sparse.md), [public examples](frontier.md) | The sparse checker certifies the displayed paths, zero witnesses and a subgroup order lower bound. Global minimality and full group generation still depend on search hypotheses. |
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

At the baseline, the Rust suite passed 480 tests, including 37 documentation
tests, on both the default toolchain and Rust 1.85. Eight opt-in tests
were skipped in each default run. The Lean audit covered 20,861 declarations
across 266 modules. The fresh kernel replay passed. The full derivative
replay checked seven hierarchies,
six commutator queries and fifteen rejection cases.

Run the following commands from the repository root.

```sh
make check
make replay
cargo +1.85.0 test --locked
make invar-full-check
make book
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
