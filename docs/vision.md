# A compiler for mathematical physics

Imagine writing down a Lagrangian and asking for the coefficient of a
particular observable. You specify the fields, interactions, symmetries
and conventions. The system works out which terms can contribute, which
calculations can be shared and which integrals still need to be evaluated.
You get the result and an explanation you can check independently.

**We want to change which problems physicists can afford to ask.**
Our guiding question is how closely the cost of a calculation can follow
the amount of genuinely distinct mathematics it contains. Even a single
surviving integral may be hard. We want to expose that difficulty early
and spend the computation there.

## What can we avoid building?

Consider three requests about a family of contractions.

| What the physicist wants | What the library can already do in specific families |
|---|---|
| How many independent terms are there? | [Count quartic invariants](quartic-counts.md) without constructing a single diagram. |
| Give me one diagram of each kind. | [Generate cycle shapes](paired.md) directly, recovering the exact number of labelled wirings per shape. |
| Reduce this particular contraction. | [Look up its topology](quartic-index.md) and work in the corresponding local basis. |

The requested output changes the best algorithm. The [word solver](../src/answer/word.rs)
already recognises fixed inputs and involutions and records its choice.
Choosing among the wider range of algorithms is still largely the caller's
job. A compiler should recognise the structure, choose a route whose
assumptions hold, and explain the choice.

## What must survive a reduction?

Take an antisymmetric tensor $A_{ij}$ with two open legs. Exchanging the
legs changes its sign. Attach a symmetric tensor $S^{ij}$ and the
contraction vanishes. Attach another antisymmetric tensor $B^{ij}$ and
the two signs cancel each other. The contraction can survive.

The useful intermediate result remembers **how the open legs transform**.
Discarding $A$ on seeing a minus sign would lose the second answer.
The [open network API](open-networks.md#symmetries-of-one-piece)
distinguishes a sign change that moves a leg from one that fixes the
whole boundary.

This is the reason for the [common result](../src/answer.rs)

$$
\operatorname{Canon}(X)=
(\widehat X,\operatorname{Trans}(X,\widehat X),\operatorname{Aut}(X),\chi,\mathcal P).
$$

Keep a representative, a compact description of every allowed move to
it, the symmetries of the input, their action on coefficients and the
evidence for each claim. For a signed word, $\chi$ is a sign character.
More general problems can require linear maps on a space of coefficients.
The [action groupoid](proofs/skeleton.md) explains why passing to one
representative per orbit can preserve all the maps between objects.

For an operation $\circ$, ask when reduction $Q$ admits a corresponding
operation $\widehat{\circ}$ on reduced inputs such that

$$
Q(X\circ Y)\simeq Q(X)\mathbin{\widehat{\circ}}Q(Y).
$$

The two routes must give the same answer for every permitted use of
the output, including signs, weights and boundary data. For gluing sums,
[`glue_commutes`](proofs/coefficients.md#composing-before-or-after-reduction)
proves this when gluing respects the defining equations in each input.
An efficient implementation still has to exploit that freedom and justify
the premise for its concrete gluing rule. For labelled quartic pieces the
library now [proves the premise](proofs/glued.md#b-composition-before-or-after-reduction).
Its producer does not yet use it.

Keep three kinds of structure distinct. Invertible relabellings identify
presentations. [Linear identities](linear.md) can couple several orbits.
Physical operations can have several outputs, as when
[two defects fuse](fusion.md) into either the vacuum or a fermion.
Identifying those channels would erase physically meaningful information.

## Five research programmes

These are connected research questions. The [handoff](handoff.md)
sets the order of work.

1. **Mathematical foundations.** When can we compose, contract, sum,
   restrict, induce or decompose directly on reduced data? Give each
   consequential algorithm a structured Lamport proof and a named Lean
   theorem with explicit assumptions.
2. **Computational engine.** Aim to beat the fastest applicable specialist
   implementations on matched workloads. Keep the general interface
   simple enough for a physicist to use. Measure the solver and the
   complete checked calculation, including peak memory and proof cost.
3. **Symbolic computation.** Teach the system to select, combine and
   discover reductions. A boundary action may suggest double cosets and
   a small separator may allow dynamic programming. For a family of
   problems, look for a pattern in how one size reduces to smaller sizes.
   A heuristic can suggest a recurrence. Prove the initial conditions
   and the step before using it for unseen inputs.
4. **Frontier physics.** Use [nonlinear QED](qed-programme.md) to test
   whether the methods enable a new scientific result. A hundred photons
   would be a striking example. A generating function could explain the
   whole sequence.
5. **Generalised symmetries.** Extend the calculus to tensor and module
   categories, fusion multiplicities, symmetry-protected and
   symmetry-enriched topological phases (SPT and SET), and defects.
   The [existing examples](proofs/fusion.md#scope-against-a-full-symmetry-enriched-phase)
   cover specific families.

## The test of generality

What does the next physicist inherit? If two subtraction terms in QED
can share a calculation because their marked subgraphs are equivalent,
identify exactly what the equivalence preserves. Then try the same
transport and multiplicity argument on a marked tensor contraction.

A successful transfer gives the second problem a reusable algorithm,
a proof of when it applies and a measured saving. The physicist should
be able to supply new domain rules without having to write another solver.
