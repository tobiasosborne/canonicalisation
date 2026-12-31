# One answer, one coset, and evidence for each claim

**Namespace** `Canon.Answer`, in [AnswerReplay](../../lean/Canon/AnswerReplay.lean),
[AnswerWord](../../lean/Canon/AnswerWord.lean),
[AnswerSupport](../../lean/Canon/AnswerSupport.lean),
[AnswerStrategy](../../lean/Canon/AnswerStrategy.lean),
[AnswerBoundary](../../lean/Canon/AnswerBoundary.lean) and
[AnswerExamples](../../lean/Canon/AnswerExamples.lean)

The [guide](../answer.md) shows how to use the interface. This page proves
what a [`Canon`](../../src/answer.rs) means, what one membership test
decides, why the direct strategies for words can replace the general
search, and what each replay establishes. Theorem names without a prefix
are in `Canon.Answer`. Other prefixes are relative to `Canon`.

## Setting

$K$ is a group acting on objects from the right, so $x\cdot(gh)=(x\cdot g)\cdot h$.
**Products act in written order.** $S$ is a finite list in $K$ and
$P=\langle S\rangle$ is the *allowed* group. Write
$P_x=\{g\in P: x\cdot g=x\}$ for the input stabiliser. The sign is a map
$\chi$ from $K$ to bits with $\chi(gh)=\chi(g)\oplus\chi(h)$. The action on
objects need not be faithful. A finite list of generators can generate an
infinite group. Each numerical order below assumes a finite group of the
stated size, or derives its size from a chain or listing.

For a signed word, $g=(p,q,e)$ acts by $y_i=q(x_{p(i)})$ and $\chi(g)=e$.
Positions pull back and labels push forward, so $gh$ has tables
$i\mapsto p_g(p_h(i))$ and $j\mapsto q_h(q_g(j))$
(`Embedding.validWordAction`, `Embedding.decode_step`, `Embedding.step_mul`).
For flags, vertices and open networks every table is a pushforward.

A **proposal** (`Proposal`) for $x$ is an image $c$, a sign $s$, a transport
$t$, a list $U$ of fixers and a number $k$. The fixers are in input
coordinates. The *displayed coset* is $\langle U\rangle t$ and the
*displayed sign* $\sigma(t,U)$ is zero if some $u\in U$ is odd, and
otherwise $\chi(t)$ (`Coset.resultSign`).

- **W** (`Witnessed`): $t\in P$, $x\cdot t=c$, $\langle U\rangle\subseteq P_x$,
  $|\langle U\rangle|=k$ and $s=\sigma(t,U)$.
- **C** (`Complete`): W, and also $c\le x\cdot g$ for all $g\in P$ and
  $\langle U\rangle=P_x$, so that $\{g\in P:x\cdot g=c\}=\langle U\rangle t$.

W says nothing about minimality and lets $\langle U\rangle$ be a proper
subgroup.

## A. The contract

**Assume** $t\in P$ and $x\cdot t=c$. A1 needs no order on the objects.

**Prove**

- **A1** For every $g$, the conditions $g\in P$ and $x\cdot g=c$ hold iff
  $gt^{-1}\in P_x$, and iff $t^{-1}g\in P_c$. Hence the set of transports is
  $P_xt=tP_c$, and it has $|P_x|$ elements.
- **A2** Under W, every element of $\langle U\rangle t$ is a transport, there
  are exactly $k$ of them, and $k\le|P_x|$ for finite $P_x$, with equality
  iff $\langle U\rangle=P_x$.
- **A3** Under C, $s$ lists exactly the signs of all transports. It is zero
  iff $P_x$ contains an odd element. Under W alone, $s$ describes the signs
  in $\langle U\rangle t$, and $s=0$ already proves that both signs reach $c$.
- **A4** Under C, a zero sign leaves $c$, $t$, $\langle U\rangle$, $k$ and the
  coset exactly as constrained as a nonzero sign.
- **A5** If $\le$ is antisymmetric, two proposals satisfying C for the same
  $x$, $S$ and $\chi$ have equal $c$, $s$, $k$, $\langle U\rangle$ and
  $\langle U\rangle t$. Only $t$ and the list $U$ can differ.

**⟨1⟩1. A1** (`Skeleton.bitorsor`, `Skeleton.order`).

> **⟨2⟩1.** Since $t\in P$, the elements $g$, $gt^{-1}$ and $t^{-1}g$
> either all belong to $P$ or all lie outside it. Within $P$, if $x\cdot g=c$,
> then $x\cdot gt^{-1}=c\cdot t^{-1}=x$. Conversely, if $gt^{-1}$ fixes $x$,
> then $x\cdot(gt^{-1})t=x\cdot t=c$.
>
> **⟨2⟩2.** Likewise $c\cdot t^{-1}g=x\cdot g$, which equals $c$ iff
> $t^{-1}g$ fixes $c$.
>
> **⟨2⟩3.** The bijection $k\mapsto kt$ has inverse $g\mapsto gt^{-1}$.
> `Skeleton.order` counts the transports given a finite listing of $P_x$. QED.

**The order of the factors matters.** Elements of $P_x$ act on the input, so
they stand to the left of $t$. The product $tk$ is a transport for
$k\in P_c$ and need not be one for $k\in P_x$. The guide runs a three-position example in
which $kt$ reaches the minimum and $tk$ does not.

**⟨1⟩2. A2.** For $u\in\langle U\rangle$ we have $ut\in P$ and
$x\cdot ut=x\cdot t=c$ (`Witnessed.transports`). The count is ⟨1⟩1.⟨2⟩3
(`Witnessed.coset_order`). If the finite group $P_x$ has order $n$, a list of
$\langle U\rangle$ without repetition sits inside a list of $P_x$. Equal
lengths force equal sets (`order_inclusion`, `Witnessed.lower_bound`). QED.

**⟨1⟩3. A3.**

> **⟨2⟩1.** Some generator in $U$ is odd iff some element of
> $\langle U\rangle$ is odd, since a product of even elements is even
> (`Coset.any_negative_iff`).
>
> **⟨2⟩2.** If $u\in\langle U\rangle$ is odd then $t$ and $ut$ have opposite
> signs. Otherwise every $ut$ has sign $\chi(t)$. So $\sigma(t,U)$ allows
> exactly the signs in $\langle U\rangle t$ (`Witnessed.displayed_signs`).
>
> **⟨2⟩3.** Under W with $s=0$, both $t$ and $ut$ are transports by ⟨1⟩2
> (`Witnessed.zero`). A larger group cannot undo this. A nonzero $s$ can
> still turn into zero when a missing odd fixer is added.
>
> **⟨2⟩4.** Under C the displayed coset is the whole set
> (`Complete.signs`, `Complete.zero_iff`). QED.

A coefficient with $f(x\cdot g)=(-1)^{\chi(g)}f(x)$ for $g\in P$ therefore
satisfies $f(x)=(-1)^{\chi(t)}f(c)$. If $P_x$ has an odd element then
$f(x)=-f(x)$, which forces $f(x)=0$ over the rationals. This is an
equivalence in the rational coefficient quotient, not only an implication
(`Coefficients.coset_zero`).

**⟨1⟩4. A4.** The definition of C mentions $s$ only in $s=\sigma(t,U)$. The
membership theorem `Complete.sift_iff` has no hypothesis on $s$. QED.

**⟨1⟩5. A5** (`Complete.agree`). Two minima of one orbit are $\le$ each
other. Both fixer lists generate $P_x$, so the orders agree. By C both
cosets are the set of all transports to the common image. The signs agree by
A3. QED.

## B. Membership in one sift

[`Transports::contains`](../../src/answer/membership.rs) validates $g$,
forms $r=gt^{-1}$, rejects $r$ if it moves a point outside the support of
$U$, and sifts what is left through one stabiliser chain of
$\langle U\rangle$.

**Assume** a valid chain for $\langle U\rangle$ (`Chain.Valid`). For B4 also
assume that the images of all points determine an element of $K$.

**Prove**

- **B1** The sift accepts iff $g\in\langle U\rangle t$.
- **B2** Under C it accepts iff $g\in P$ and $x\cdot g=c$.
- **B3** Under W an acceptance is still correct. Some real transport is
  rejected iff $\langle U\rangle\ne P_x$.
- **B4** Discarding the points fixed by every element of $U$ changes nothing,
  provided motion of a discarded point is rejected first.

**⟨1⟩1. B1** (`sift_transport_iff`). The sift accepts $r$ iff
$r\in\langle U\rangle$, by [the chain theorem](chain.md) (`Chain.Valid.sift_iff`).
Cancel $t$ on the right.

**⟨1⟩2. B2** (`Complete.sift_iff`). Combine B1 with the description of all
transports in C. No comparison of words is made during a query. QED.

**⟨1⟩3. B3** (`Witnessed.sift_sound`, `Witnessed.misses_iff`). Acceptance and
A2 give a transport. If $k\in P_x\setminus\langle U\rangle$, then $kt$ is a
transport and its residue $k$ is rejected. If no such $k$ exists, then
$\langle U\rangle=P_x$ by W. Apply B1 and A1, which allow a nonminimal $c$. QED.

**A negative answer is therefore conclusive only for a full stabiliser.**
With `OrderEvidence::LowerBound` the caller must read `false` as "outside
the displayed coset".

**⟨1⟩4. B4.** Let $D$ be the discarded points and $K_D$ the elements fixing
each point of $D$.

> **⟨2⟩1.** $K_D$ is a subgroup and contains $U$, so it contains
> $\langle U\rangle$. It maps the other points to each other
> (`Support.subgroup`, `Support.outside`, `Support.invariant`).
>
> **⟨2⟩2.** Two elements of $K_D$ that agree on the retained points agree
> everywhere, hence are equal by faithfulness (`Support.injective`).
>
> **⟨2⟩3.** Thus $r\in\langle U\rangle$ iff $r\in K_D$ and the restriction of
> $r$ belongs to the restriction of $\langle U\rangle$
> (`Support.membership_iff`). The first condition is needed. An outsider that
> exchanges two discarded points restricts to the identity.
>
> **⟨2⟩4.** Let $\rho$ renumber the retained points. If $\rho$ is
> multiplicative and injective on $K_D$ and preserves the identity, a chain
> for $\langle\rho(U)\rangle$ decides membership and gives the order
> (`Support.compressed_iff`, `Support.compressed_order`). QED.

For a word the points are the $n$ positions, the $m$ labels and two sign
points (`Embedding.faithful`). Both sign points are always retained. A
position is moved by a pullback iff it is moved by the pushforward, so the
support can be read from the supplied table (`Support.position_active_iff`,
`Support.fixes_outside`).

Rust restricts the **residue** $gt^{-1}$ for coset membership. The transport
itself can move points fixed by every displayed fixer. With no generators
Rust skips compression and checks the full residue for identity. Lean uses
the active points as a base and sifts full maps (`Support.build_exact`).

**Errors and refusals.** A malformed table is an error. A well-formed map
outside the coset returns `Ok(false)`. The open and QED versions return
`false` in both cases.

**The other conventions.** Flags and vertices use B1 with their own
pushforwards as points. An open network sifts all components of a move in
the chain of its `BoundaryGroup`. A QED answer needs no chain. The residue
must be an automorphism of the input, and one root then identifies it
(`QEDGraph.Mark.root_iff`, `QEDGraph.Iso.rigid`).

## C. Guarded strategies for words

[`Word::solve`](../../src/answer/word.rs) selects a producer by the first
guard that holds.

1. **Fixed.** Every generator fixes the unsigned word. Return $c=x$, $t=1$,
   $U=S$ and the order of $P$.
2. **Involution.** $S=[g]$, and both tables of $g$ square to the identity on
   *all* positions and labels. Return the smaller of $x$ and $x\cdot g$ with
   the corresponding transport, $U=[\,]$ and $k=1$.
3. **Cosets.** Otherwise call the [general search](coset-search.md) on the
   original action.

**Assume** a valid action, a total order on words and a correct finite group
order for the fixed branch. For the third branch assume that every answer
returned by the fallback satisfies C.

**Prove** every returned proposal satisfies C. By A5 it then agrees with the
general answer in everything except the choice of $t$ and $U$.

**⟨1⟩1. Fixed** (`choose_fixed_iff`, `fixed_group`, `fixed_complete`). The
elements fixing $x$ form a subgroup containing $S$, so $P=P_x$. The orbit is
$\{x\}$. Every transport to $x$ lies in $P=\langle S\rangle\cdot 1$. The sign
is zero iff a generator is odd, by A3. In particular an odd element that
moves nothing visible gives zero. QED.

**⟨1⟩2. Involution** (`choose_involution_iff`, `involution_group`,
`involution_stabiliser`, `two_complete`).

> **⟨2⟩1.** The two table tests are equivalent to $g^2=1$ in $K$. The sign of
> a square is always positive (`square_iff`). Hence $P=\{1,g\}$.
>
> **⟨2⟩2.** The first guard failed, so $x\cdot g\ne x$. Thus $P_x=1$ and
> neither a tie nor a cancellation can occur here. If $x\cdot g=x$, guard 1
> has already taken the input, with $P_x=P$ and the sign of $g$ included.
>
> **⟨2⟩3.** The orbit is $\{x,x\cdot g\}$. The strict comparison in Rust and
> the test $x\le x\cdot g$ in Lean choose the same word because the two words
> differ. QED.

**Test the square, not the effect.** The move on $[1,0]$ that exchanges the
two positions and cycles three unused labels returns the word after two
steps. Its square is a nontrivial fixer of order three. The guard refuses it
(`Examples.check_the_square`).

**⟨1⟩3. The general case.** This branch applies the hypothesis. The Lean
theorem for the dispatcher takes an exact fallback and a correct order
calculation as explicit assumptions (`dispatch_complete`).

> **⟨2⟩1.** For the *Lean reference* both assumptions are discharged. The
> fallback is the explicit solver `CosetCheck.solve`, followed by its checker
> (`fallback_complete`, `produce_complete`, `produce_exists`).
>
> **⟨2⟩2.** For the *Rust search* the assumption is the paper proof in
> [coset-search](coset-search.md). A particular Rust answer can be settled by
> a complete replay (part D) or by its [coset certificate](coset-replay.md). QED.

**⟨1⟩4. Agreement** (`produce_agree`). Apply A5 to the guarded result and any
other complete proposal for the same problem.

**⟨1⟩5. Node budget** (`dispatch_exhausted_iff`). A budget of zero returns no
answer. Either direct strategy costs one node. The third branch passes the
budget on. The Lean reference counts rows of its explicit table and Rust
counts visited cosets, so **the two node counts are not comparable**. QED.

## D. Replay bound to the caller's input

[`Word::check`](../../src/answer/word.rs) takes the action from the caller
and the proposal from an untrusted source. It builds one chain for $P$ from
the caller's generators and one for $\langle U\rangle$. With
`Check::Complete` it then enumerates the unsigned orbit $x\cdot P$ from the
caller's generators, up to the image budget $b$.

| Verdict | Lean | Rust |
|---|---|---|
| accepted | `accepted` | `Ok(Outcome::Answer(_))` |
| inconclusive | `inconclusive` | `Ok(Outcome::Inconclusive(Exhausted::Images { .. }))` |
| rejected | `rejected` | `Err(WordError::{Transport, Fixer, Sign, Order, Minimum, Coverage})` |
| invalid action | `rejected` | `Err(WordError::InvalidAction(_))` |

**Prove**, for the Lean definition `check`,

- **D1** At scope `witnesses` it accepts iff the action is valid and W holds.
- **D2** At scope `complete b` it accepts iff the action is valid, C holds and
  $|x\cdot P|\le b$.
- **D3** At scope `complete b` it is inconclusive iff the action is valid, W holds and
  $|x\cdot P|>b$. A budget of $|x\cdot P|$ settles such a check, and a larger
  budget never changes a settled verdict.
- **D4** One proposal is accepted for at most one input word.

**⟨1⟩1. The chains.** The checker constructs both chains itself on the
supports from part B, and construction always succeeds
(`Support.build_complete`, `Support.build_exact`, `Support.chains_valid`).
Sifting then decides $t\in P$ and $u\in P$ for each $u\in U$, and the product
of the level sizes is $|\langle U\rangle|$.

**⟨1⟩2. D1** (`witnesses_iff`, `check_witnesses_iff`). If each $u\in U$ lies
in $P_x$, so does $\langle U\rangle$. The remaining clauses of W are tested
literally. QED.

**⟨1⟩3. D2.** Let W hold and let $O$ be the enumerated orbit.

> **⟨2⟩1.** The search returns every image exactly once iff there are at most
> $b$ images, counting $x$ (`orbit_fits`, `exhausted_iff`). A fixer or a sign
> never adds an image. The bare negative element on an empty word fits in
> $b=1$ (`Examples.hidden_boundary`).
>
> **⟨2⟩2.** By orbit and stabiliser $|P|=|O||P_x|$. So $|P|=|O|k$ iff
> $k=|P_x|$ iff $\langle U\rangle=P_x$, by A2 (`index_iff`). This single
> integer comparison excludes a proper subgroup.
>
> **⟨2⟩3.** Comparing $c$ to every member of $O$ decides minimality. With
> ⟨2⟩2 this gives C (`exact_of_minimum`, `covered_iff`, `check_complete_iff`). QED.

**⟨1⟩4. D3** (`check_inconclusive_iff`, `check_rejected_iff`,
`check_monotone`). Local failures are tested first, so exhaustion never
hides a bad witness. Exhaustion returns no view, even though W has been
established. An inconclusive claim **can still be false**. For example, the
checker does not report a smaller word that it met before running out.
Whatever is not rejected at the complete scope is accepted at the weaker one
(`check_weaken`). QED.

**⟨1⟩5. D4** (`Witnessed.input_unique`, `check_binds_input`). If
$x\cdot t=c=y\cdot t$ then $x=c\cdot t^{-1}=y$. This binds the word, even
within one orbit. **The proposal does not determine the allowed group.** A
witnessed claim remains valid when generators are added to $S$. Even a
complete claim can hold for two groups. For $x=c=[0,1]$, take $t=1$,
$U=[]$, $k=1$ and positive sign. Both the trivial group and the group
generated by a negative slot swap satisfy C, with orbit sizes one and two
respectively. The caller must supply $S$ again, and the view records the
pair it was checked against as `Subject::Word`. QED.

**⟨1⟩6. What the evidence reports.** The fields of `Evidence` are private.
Only the checkers in the module can set them.

| Method | After `Witnesses` | After `Complete` |
|---|---|---|
| `reachability`, `fixers` | `Checked`, by D1 | `Checked` |
| `canonicality`, `completeness` | origin only | `Checked`, by D2 |
| `coefficient` | `Checked` iff the sign is zero, by A3 | `Checked` |
| `order` | `LowerBound`, by A2 | `Exact`, by D2 |

The origin is `Claimed` for a submission and `Produced` for a solver's own
output. The type records that a check ran. It does not carry a proof term.

**⟨1⟩7. Relation to the coset checker** (`check_verified`, `from_verified`,
`compact_replay`). Acceptance at the complete scope gives the same
statement, `CosetCheck.Verified`, as an accepted coset certificate. In the
other direction, an accepted compact certificate is accepted here iff its
orbit fits in $b$. Every valid action has an acceptable proposal
(`check_exists`). QED.

### Scope of the Lean executable

[`canon-answer-check`](../../lean/AnswerCheck.lean) reads the action and the
claim from separate files, and the scope and budget from its command line. It
runs the definition `check` to which D1 to D4 apply. Exit code 0 means
accepted, 1 means rejected or malformed, and 2 means inconclusive. The
theorems concern typed inputs. Parsing, printing, file access and compiled
code are outside them.

Both checkers settle witnesses before testing orbit capacity. Lean builds
both chains before testing witnesses. Rust checks the maps and sign before
building a separate subgroup chain, using the caller's support for both.
Each can reuse the first chain for equal generator lists. The theorems do
not apply to the Rust source. The [tests](../../tests/answer_transports.rs)
compare it with enumeration on small actions, and
[answer_replay.py](../../tests/answer_replay.py) compares Rust proposals with
the Lean verdicts and with a separate enumeration in Python.

## E. The other conventions

Each specialist supplies its own objects, group and order. A1 applies to
each right action given one allowed transport. A2 counts the displayed
transports under W. Apply A3 and A4 separately to each sign
character with the stated hypotheses. For open coefficients, prescribe the
leg permutation first. Curvature coordinates need a separate linear argument.
**The strongest check differs.**

| Convention | Objects and allowed group | $\chi$ | Best check in Rust | Replay in Lean |
|---|---|---|---|---|
| `Word` | Words, $\langle S\rangle$ | $e$ | Complete | `canon-answer-check`, `canon-check` |
| `Open` | Open networks under signed slot moves, factor exchanges and, if free, leg exchanges | Move sign | None | `canon-check` on the compiled word |
| `Sparse` | Coloured graphs, all vertex permutations | Trivial | Witnesses | `canon-sparse-check` for a tensor term, lower bound |
| `SparseCoverage` | The same | Trivial | Witnesses | `canon-sparse-cover-check`, complete |
| `Quartic` | Closed slot matchings, $S_4\wr S_n$ | Several | None | `canon-glued-check`, complete |
| `Qed` | Directed diagrams, vertex permutations with fixed external names | Trivial | Complete, sharing the traversal | `canon-qed-check` on an enumeration or `--mark` on a marked claim |

**⟨1⟩1. Open networks.** An element is a tuple of occurrence, port and leg
permutations and a sign, with all tables pushed forward. The transports form
one coset by [C1 of the open proof](open.md#one-piece)
(`Open.left_torsor`, `Open.skeleton_transport`). Let $\rho$ send a move to
its leg permutation and let $N$ be its kernel on the stabiliser $H$.

> **⟨2⟩1.** To realise the leg permutation $\lambda$ on a transport, lift
> $\lambda\rho(t)^{-1}$ to $h\in H$ and return $ht$. A lift exists iff some
> transport has leg action $\lambda$ (`residual_iff`, `withLegs_none_iff`).
>
> **⟨2⟩2.** All transports with leg action $\lambda$ are $Nht$. Their signs
> are read from $ht$ and the generators of $N$, as in A3
> (`withLegs_signs`). They take both values iff $N$ has an odd element
> (`withLegs_zero_iff`). Thus an odd exchange of legs is an antisymmetry and
> an odd element of the kernel is a cancellation. QED.

These theorems assume that the lift is correct and that the kernel
generators are complete (`Lifts` and the hypothesis `gen`). The Rust
functions `BoundaryGroup::lift` and `kernel_generators` are tested, not
verified. For one input, an accepted certificate for the compiled word gives
the order of $H$ and detects an odd element (`Open.network_verified`).

**⟨1⟩2. Sparse graphs.** `check_sparse` tests the image, that each generator
is an automorphism, and the order of the subgroup they generate. This is W
for the group of all vertex permutations. The trivial character makes the
sign positive by definition. Canonicality and completeness rest on
[the sparse proof](sparse.md). Its
[tensor replay](sparse-tensor.md#a-certified-lower-bound-on-the-generated-vertex-group)
also certifies a lower bound only (`Sparse.Count.checked_bound`).

**⟨1⟩3. Sparse coverage.** `Coverage::check_witnesses` makes the same test.
The search tree is replayed only by the separate Lean checker. Acceptance
there gives a canonical representative, all isomorphisms to it and the exact
automorphism group and order (`Sparse.Coverage.Verified.canonical`,
`Sparse.Coverage.Verified.transports`, `Sparse.Coverage.Verified.full`,
`Sparse.Coverage.Verified.order`,
[proof](sparse-coverage.md)). No verdict travels back to Rust.
`Coverage::canon` still reports `Produced` for the order and
`Coverage::check_witnesses` reports `LowerBound`.

**⟨1⟩4. Quartic gluings.** The view describes the group that forgets the
cut. Its coefficient has two sign readings, a symmetry factor and rational
coordinates. An accepted `glued-v1` claim fixes the input, representative,
orders and signs of the *unmarked* matching (`Glued.check_sound`,
`Glued.Verified.uniqueInput`, `Glued.Verified.uniqueRep`,
`Glued.Verified.uniqueOrders`, `Glued.Verified.uniqueSigns`).
`Glued.Verified.literal` gives the rational identity for any evaluation
satisfying the curvature equations. Signs that keep the cut can depend on
where the transport puts it, which is why the common view omits them.
They remain on
[`glued::Analysis`](../../src/glued.rs).

**⟨1⟩5. QED diagrams.** The Lean model of `canonicalise` is complete and
lists the whole coset (`QEDGraph.complete`, `QEDGraph.order_exact`,
`QEDGraph.Mark.coset`, `QEDGraph.Mark.transports_exact`). In Rust,
`check_qed` runs `Canonical::verify` on every field and awards complete
evidence. [Its proof](qed-graph.md#f-checking-a-result) finds the symmetries
and the diagram sign by separate methods, but tests leastness by running
**the same rooted traversal as the producer**. This is a recomputation, not
an independent check of that traversal. For the diagrams of an enumeration,
`canon-qed-check` recomputes the representative, transport, root orbit and
order with the Lean model (`QEDBatch.sound`, `QEDReplay.test_iff`).
`QEDReplay.accepted` states the resulting transport, count and selection
properties. No Rust function writes a single unmarked `QedAnswer` in that
format. Every relabelling permutes the ordered fermion fields evenly
(`QEDGraph.Mark.Carries.even`), so its
character is trivial. The Wick sign of the diagram is `Class::negative`,
a property of the class that no transport changes
(`QEDGraph.Mark.Carries.classification`). The stabiliser of a marked
diagram is exact in the model (`QEDGraph.Mark.stabiliser_exact`,
`QEDGraph.Mark.marked_complete`, `QEDGraph.Mark.transport_coset`).
A new mark reports `Produced` even when the diagram was checked.
`check_qed_mark` rechecks a marked claim
against the caller's graph and edges with the producer's traversal.
`canon` on its returned answer reports `Checked` and an `Exact` order.
`canon-qed-check --mark` recomputes the whole marked
answer in Lean and accepts only an equal claim
(`QEDReplay.accepted_mark`, `QEDReplay.mark_bound`). See the [mark proof](qed-mark.md).

## Comparing answers

**⟨1⟩1. Two inputs, one algorithm.** Let $t,u\in P$, $x\cdot t=c$ and $y\cdot u=d$ with
$c$ and $d$ least in their orbits under one group $P$ and one antisymmetric
order. Then $c=d$ iff $x$ and $y$ are related by $P$, and if so all moves from
$x$ to $y$ are $P_x\,tu^{-1}$ (`Skeleton.same_iff`, `Skeleton.member_iff`,
`Composition.relative_transport`). Enumerating or testing all such moves
from the first answer requires its full stabiliser. Agreement
of $P$ is a hypothesis. For word answers from the general search,
`transporters_to` tests it by mutual membership (`Skeleton.compatible_iff`).

**⟨1⟩2. One input, two algorithms.** Let $(c_1,t_1,U_1)$ and $(c_2,t_2,U_2)$
be complete for the same action and allowed group $P$ under two different
orders. The images can differ. Both fixer lists generate $P_x$ on the *same
input*, so $\langle U_1\rangle=\langle U_2\rangle$
(`Coset.Exact`), and $t_1^{-1}t_2$ takes $c_1$ to $c_2$. Compare the
subgroups by sifting each $u\in U_2$ in the first answer, as
$u t_1\in\langle U_1\rangle t_1$, and compare orders. Inclusion and equal
finite orders imply equality by `order_inclusion`. This comparison alone
cannot establish completeness or minimality. The test
[flag_bridge.rs](../../tests/flag_bridge.rs) does this for `Sparse`,
`SparseCoverage` and `Quartic`.

## Properties without a Lean theorem

| Property | Support |
|---|---|
| Each Rust function follows its Lean model | Reading, tests and cross-language replay |
| `PointSupport` computes a $\rho$ as in B4. It numbers the retained points in increasing order | Argument. The retained set is invariant and the numbering is a bijection on it. Tested with 24,000 labels |
| `StabilizerChain::build` returns a valid chain | [Paper](build-chain.md), tests. Lean proves its own construction |
| The Rust coset search is exact | [Paper](coset-search.md), or per input by certificate or complete replay |
| `BoundaryGroup::lift` and `kernel_generators` satisfy the hypotheses of E⟨1⟩1 | Tests by enumeration |
| The open representative is the least compiled word, with legs numbered in port order | [Paper](open.md), tests |
| Callers cannot replace the subject of a checked view or mutate the borrowed inputs while using it | Private fields and the Rust borrow checker |
| Rust writes an `answer-v1` claim that Lean reads as intended | [Cross-language tests](../../tests/answer_replay.py) |
| Rust awards the documented evidence and preserves it on borrowed views | [Evidence table tests](../../tests/answer.rs), [QED mutations](../../tests/qed_answer.rs) |

Every theorem named on this page uses only the axioms permitted by the
[audit](README.md#reproduce-the-checks).

## Executable checks

| Kind | Where |
|---|---|
| Positive | [tests/answer.rs](../../tests/answer.rs), `Examples.hidden_boundary`, `Examples.flipped_boundary` |
| Rejected mutations | A transport outside the group with the right image. An allowed map that moves the input offered as a fixer. A proper subgroup claimed as complete with enough images. The same claim for another word of the same length and alphabet. A wrong sign or order |
| Inconclusive | A valid witness with a budget one image short. The same proposal for two actions with different orbit sizes, with a budget that fits only the smaller orbit |
| Oracle | [tests/answer_transports.rs](../../tests/answer_transports.rs) enumerates the group for every one- and two-generator action on two positions and three labels, up to generator order. It recomputes the guard, minimum, sign, order, coset and exact image budget independently of the stabiliser chains and coset search |

```sh
cargo test --locked --test answer --test answer_transports
cargo build --locked --example answer
(cd lean && lake build Canon.AnswerExamples canon-answer-check)
python3 tests/answer_replay.py target/debug/examples/answer \
    lean/.lake/build/bin/canon-answer-check
```
