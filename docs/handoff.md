# Handoff · 29 December 2026

The code checkpoint is `b8bd9de` on `main`. Both final programmes have
closed. The [original project](../archive/README.md) is unchanged. The
active build uses Rust 1.85 or later and [Lean 4.37.1](../lean/lean-toolchain).

## Start the next session with a discussion

**Implementation is paused.** The last reviewed results are at `9c2b7d4`.
The proposals below are choices for discussion. No new programme, worker
or interrupted census should start until we agree on the direction.

The central question is what one canonicalisation result should let a
physicist do. Our proposed contract is

$$
\operatorname{Canon}(X)=
(\widehat X,\operatorname{Trans}(X,\widehat X),\operatorname{Aut}(X),\chi,\mathcal P).
$$

Keep the representative, a compact description of **all** transports,
the stabiliser, its action on coefficients and the evidence for each
claim. Only invertible changes of presentation define equivalence.
Physical fusion can branch into several channels.

**Suggested first demonstration.** Build a quartic graph by gluing open
pieces. Canonicalise it once. From that same stabiliser recover the
scalar symmetry factor, an alternating sign or zero, and a curvature
basis modulo Bianchi. Can a single public result and one replay support
all three readings while retaining the specialised engines' speed?

Three possible priorities emerged in the review.

1. **One library.** Agree on that result and how a caller distinguishes
   a witness, a bound and a proof of completeness.
2. **The computational frontier.** Close the sparse search coverage gap,
   compare matched workloads and choose a physical calculation where
   symmetry reduces the work of evaluating an observable. Diagram counts
   alone cannot answer that last question.
3. **Computational symmetry theory.** Extend the common mathematics to
   representation-valued coefficients, fusion multiplicities, module
   categories and more general SPT, SET and defect problems.

Decide which scientific result would make the strongest next test,
which parts can share proofs, and what independent check would convince
someone outside the project. The unresolved evidence is recorded below.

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

The integrated Rust suite passed 480 tests, including 37 documentation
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
