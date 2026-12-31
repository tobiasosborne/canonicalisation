# Setwise marks on directed QED diagrams

[Rust adapter](../../src/answer/qed.rs) ·
[Lean action and counting](../../lean/Canon/QEDGraphMark.lean) ·
[Lean replay](../../lean/Canon/QEDReplay.lean) ·
[Guide and format](../qed.md#marking-propagators)

## Assumptions and claim

Take a connected nonempty [directed diagram](qed-graph.md#setting)
$g$ with the three valid vertex tables and individually pinned external
labels. Let $M$ be a list of distinct internal propagators, possibly
empty. Ignore the order of the list. A marked isomorphism carries the
whole set onto the target set. It may permute its members. Use the same
hypotheses for a second input $(h,N)$.

A map lists the new name of each old vertex and fixes all external names.
Apply products in written order, so $(st)(v)=t(s(v))$. Write $p$ for the
result of `canonicalise g`, $C=p.\mathrm{graph}$ for its representative
and $t=p.\mathrm{image}$ for its chosen map. Use the rooted graph order
of the [graph proof, C](qed-graph.md#c-the-least-code-and-its-ties),
choosing the least input root among ties. The mark breaks ties
**on that graph**.

**Claim.** The joint key $(C,B)$ with the least sorted transported set $B$
classifies marked diagrams up to directed isomorphism. If $w$ is the first
transport attaining it, all transports are $Hw$, where
$H=\{s\in\mathrm{Aut}(g):M^s=M\}$. The retained roots describe $H$
without repetitions. The exact quotient $|\mathrm{Aut}(g)|/|H|$ counts
the distinct placements on $g$. Every transport preserves the physical
class and has positive relative sign. A successful marked replay checks
these claims for the caller's own graph and marks.

Unless qualified, Lean names below are in `Canon.QEDGraph.Mark`.
`Carries s g m h n` means a table isomorphism and a permutation of the
list of moved edges onto the target list.

## A. Recover all maps in input coordinates

**⟨1⟩1. Enumerate without repetitions.** The graph proof gives an
isomorphism $t:g\to C$ and a duplicate-free list of all automorphisms
$a$ of $C$ (`QEDGraph.transport`, `QEDGraph.mem_symmetries`,
`QEDGraph.symmetries_nodup`).
Prepending $t$ gives all maps $g\to C$ exactly once, since prepending
$t^{-1}$ undoes it. Appending $t^{-1}$ gives all input automorphisms
$s=tat^{-1}$ exactly once. Their number is $p.\mathrm{order}$ by
`QEDGraph.order_exact`. Appending $t$ again restores the original list
**in order**. QED by `Maps.pre`, `Maps.post`, `transports_exact`,
`input_exact`, `coset` and `input_scan`.

**⟨1⟩2. Index the list by a single vertex.** Put $r=t^{-1}(0)$ and
$R(s)=t(s(r))$. For $s=tat^{-1}$ this equals $a(0)$.

> **⟨2⟩1.** If two input automorphisms have the same $R$, cancel $t$.
> They agree at $r$, hence everywhere by connectedness and rigid ports
> (`QEDGraph.Iso.rigid`, `root_injective`). This needs the automorphism
> test first. An arbitrary array agreeing at one position need not work.
>
> **⟨2⟩2.** The roots are a permutation of $p.\mathrm{orbit}$ by
> `roots_exact`. On $C$ the chosen map is the identity by
> `QEDGraph.idempotent`. Its chosen root is therefore zero by
> `QEDGraph.image_root`. Thus the tied roots, in increasing order,
> are exactly the images of zero in the Lean symmetry list
> (`QEDGraph.symmetry_root`). The orbit is also strictly increasing
> by `QEDGraph.orbit_exact`, proving list
> equality (`roots_ordered`). Root zero gives the identity by ⟨2⟩1
> (`input_first`).
>
> **⟨2⟩3.** A subsequence inherits this order. Given the pre-check in
> ⟨2⟩1 (`QEDGraph.isIso_iff`), finding the root in the subsequence is
> necessary and sufficient for membership by `root_iff`.
> Rust stores the increasing indices into
> the verified orbit and binary-searches their values. If the entire list
> survives, it omits the index vector. QED.

## B. Restrict the group and minimise the set

**⟨1⟩3. Validate and transport edges.** Represent a fermion by
$[0,x,y]$ with $x,y<n$ and successor $s_g(x)=y$. Represent a photon
by $[1,x,y]$ with $x<y<n$ and mate $m_g(x)=y$. These are exactly the
constructor and field orders in [Rust `Edge`](../../src/qed/graph.rs)
(`Edge.code_lt`). A tadpole is legal. The two opposite arrows of a
two-cycle and a photon on the same pair are three different edges.

> **⟨2⟩1.** Apply the map to both ends. Reorder photon ends by minimum
> and maximum. The reciprocal mate law makes this the same propagator
> whichever endpoint becomes smaller (`internal_push`). Applying two maps
> in sequence gives the result for their product (`push_compose`,
> `move_compose`). The inverse restores a valid edge, hence the whole
> list (`push_back`, `move_back`).
>
> **⟨2⟩2.** By ⟨2⟩1 distinct valid entries remain distinct and repeated
> entries remain repeated. Thus the producer may check duplicates after
> transport and sorting (`marking_move`, `validate_mark`). Invalid edges,
> including reversed photon pairs and external legs, fail before transport.
> Two sorted lists agree exactly for permutations of the same entries
> (`sorted_eq`, `label_eq`). Sorting before the next map consequently
> leaves the comparison unchanged (`scan_label`). QED.

**⟨1⟩4. Retain the full setwise stabiliser.** Put $A=M^t$ and compare
$A^a$ with **the initial $A$**, even after finding a smaller image.
By ⟨1⟩3, equality holds exactly when $M^{tat^{-1}}=M$ (`relative`,
`stabiliser_pullback`). By ⟨1⟩1–2 these indices expand to exactly $H$
and their stored values are $R(H)$ in order (`scan_members`,
`stabiliser_exact`, `retained_spec`). The identity fixes the set,
successive fixers fix it and applying the inverse to an equality of
sets gives a fixer again. QED by `Carries.refl`, `Carries.trans`,
`Carries.symm` and `stabiliser_group`.

**⟨1⟩5. Choose the joint key.** By ⟨1⟩1 and ⟨1⟩3 the sorted $A^a$
range over all images on $C$. Start at $t$ and replace the incumbent
only on strict decrease. This is the left-biased minimum in `witness`
(`witness_scan`). The witness attains a valid least set by `witness_spec`
and `key_valid`. With an empty mark all images tie. With order one there
is a single candidate. In both cases the initial choice and entire
group survive, justifying the fast paths.

> **⟨2⟩1.** A marked isomorphism of two inputs gives equal graph
> representatives by `QEDGraph.complete`. Prepend this isomorphism to
> the second witness. It attains the second least set on behalf of the
> first input, bounding the first minimum from above. Apply the same
> argument to its inverse. Antisymmetry and ⟨1⟩3 give equal sorted sets.
>
> **⟨2⟩2.** Conversely, on equal keys compose the first witness with
> the inverse of the second. This carries the first graph and set onto
> the second by ⟨1⟩3. QED by `between` and `marked_complete`.

**⟨1⟩6. Recover the whole transport coset.** For any marked map
$u:(g,M)\to(h,N)$, another list $v$ gives such a map exactly when
$vu^{-1}\in H$. Forward, compose with the inverse. Backward, append
$u$ to the fixer and cancel. Even for a malformed candidate, composition
with the two inverse permutations restores each entry, since external
values are fixed. Rust rejects wrong lengths and out-of-range entries
early. The residual automorphism test catches repetitions. Apply ⟨1⟩2
and ⟨1⟩4 to the residual. In particular take $u=w$ or the map in
⟨1⟩5. QED by `contains_transport` and `transport_coset`.

## C. Count placements and read the sign

**⟨1⟩7. Divide exactly.** Map each input automorphism to the sorted
image of $M$ on $g$. Removing repeats lists precisely the distinct
placements (`placements_exact`). Each fibre is a copy of $H$ by ⟨1⟩6,
without repetitions since the final map is invertible (`fibre`).
Partitioning a finite duplicate-free list into these fibres gives
$|\mathrm{placements}|\,|H|=p.\mathrm{order}$ by `equal_fibres`.
The identity belongs to $H$ by ⟨1⟩4, so the divisor is positive.
QED by `multiplicity_exact`. The action on placements can have a kernel.

**⟨1⟩8. Separate the two signs.** With fixed external ordering the
relative Wick sign is the parity of the outgoing permutation times
$(-1)^c$ for $c$ closed circles, under the [field convention](qed-graph.md#d-the-sign)
(`QEDGraph.negative_eq_contraction` proves the parity identity).
Every marked map is a directed isomorphism. The entire classification,
including this bit, agrees at the two ends by `QEDGraph.classify_eq`
and `Carries.classification`. Hence the XOR of their negative bits
is false for every map. There is at least one map to the key by ⟨1⟩5,
and the identity for the stabiliser by ⟨1⟩4. In both applications the
attainable bits are exactly those allowed by `Sign.positive`
(`scalar_action`). Of the three scalar outcomes, only positive
describes the retained members (`stabiliser_character`).

> **⟨2⟩1.** The comparison above only sees the two endpoints. For a fixer
> it compares a graph with itself, so it would miss a sign carried by the
> move. That sign needs its own argument.
>
> **⟨2⟩2.** A move takes $\bar\psi_v\psi_v$ to the fields at its new
> vertex and leaves the external fields in place. Two vertices in the
> opposite order contribute four inversions of fields, and the two fields
> of one vertex stay in order. The permutation of the fields is
> therefore even, even when the permutation of the vertices is odd
> (`fieldOrder_even`). This holds for every marked map (`Carries.even`).

Thus a physical minus survives relabelling and no odd fixer exists that
could force a scalar zero. QED. No extra arrow reversal, Furry
cancellation, linear identity or fusion rule enters the action.

## D. Replay, binding and limits

**⟨1⟩9. Recheck a Rust claim.** Require the [graph check](qed-graph.md#f-checking-a-result)
before interpreting roots. Check the positive scalar and test distinct
input edges against the graph's internal edge list. For each input
automorphism $s$, test whether $M^s=M$ and compare $(M^s)^t$ with the
proposed minimum. Require no smaller set and the proposed map at the
first equality. By `input_scan` and ⟨1⟩5 this is equivalent to the
producer's choice (`first_hit_iff`). Match the retained orbit values in
order by ⟨1⟩4. Check the proposed multiplicity times their number against
the full order by ⟨1⟩7, rejecting overflow. Only then bind complete Rust
evidence to the borrowed graph and input slice. Replaying a graph alone
leaves any derived mark at producer status. QED.

**⟨1⟩10. Replay independently in Lean.** In
[`Canon.QEDReplay`](../../lean/Canon/QEDReplay.lean) the input tables
and edges are separate arguments from the claim. Recompute the graph
answer, validate the marking, and compare the entire list of fields
with `markDetails`. By `checkMark_iff` the test succeeds precisely for
these data. Thus every well-formed input has an accepting record by
`QEDGraph.canonicalise_isSome`. Apply ⟨1⟩1–8 to the recomputed result
to obtain `VerifiedMark` (`accepted_mark`). Its `even` field applies
⟨1⟩8 to every marked transport, including each stabiliser member.
The reader reports the first bad edge or field. Splitting on graph
validity, marking validity and exact field equality gives
`markError_none_iff`, so a missing diagnostic is precisely acceptance.

> **⟨2⟩1.** Suppose the same fields pass for two inputs. The target
> graph and marked witness agree literally. The inverse witness
> therefore gives both original graphs from the same source, forcing
> the tables to agree by `QEDGraph.Iso.unique`.
>
> **⟨2⟩2.** Decoding the flat triples after encoding recovers the edge
> list by induction (`parseEdges_code`). Equal encoded sets at the
> target therefore give equal original sets by the common inverse in
> ⟨2⟩1 and `move_back`. QED by `mark_bound`.

**⟨1⟩11. Termination and scope.** By rigidity there are at most $n$
automorphisms. The scans visit finite lists, using finite maps, sorts
and equality tests. Rust expands one symmetry at a time. Orders and
multiplicities fit `usize` on a representable graph by ⟨1⟩2 and ⟨1⟩7.
Lean uses natural numbers and materialises lists of maps. Allocation,
time and command-line size can limit a run. Failure to finish supplies
no checked result. QED for the claim by ⟨1⟩1–10.

The proofs concern typed Lean values. The Rust implementation of
⟨1⟩9 shares graph traversal, symmetry expansion and edge pushforward
with the producer. The Lean run checks an individual record independently.
Text and command-line parsing, I/O, native execution and correspondence
of the Rust code to the model remain outside the kernel proof.

| Rust operation | Lean result used |
|---|---|
| `QedGroup::elements`, `order` | `input_exact`, `input_first`, `roots_ordered`, `scan_members`, `stabiliser_exact`, `retained_spec` |
| `QedGroup::contains` | `root_iff`, `retained_spec` after the underlying automorphism test |
| `QedCanon::mark` | `validate_mark`, `Edge.code_lt`, `scan_label`, `stabiliser_pullback`, `scan_members`, `witness_scan`, `stabiliser_group` |
| `QedMarked::canon`, `QedCanon::class` | `witness_spec`, `key_valid`, `marked_complete`, `Carries.classification`, `Carries.even`, `scalar_action`, `stabiliser_character` |
| `QedCanon::contains_transport` | `contains_transport`, `transport_coset` (use the empty mark for a plain graph) |
| `QedMarked::transporter_to` | `between`, `marked_complete`, `transport_coset` |
| `QedMarked::multiplicity` | `fibre`, `placements_exact`, `multiplicity_exact` |
| `QedMarked::claim`, `check_qed_mark` | `input_scan`, `first_hit_iff`, ⟨1⟩9 and the separate replay specification in ⟨1⟩10 |

## Hand check and executable tests

Let `incoming = []`, `next = [1,2,3,0]`, `photon = [2,3,0,1]`
and mark photon $\{1,3\}$. The arrows force each automorphism to be
a rotation, and all four preserve the two opposite photon pairs.
The graph is already canonical, with $t=1$ the identity.

| Rotation | Transported photon | Retained for the input set |
|---:|---|---|
| 0 | $\{1,3\}$ | yes |
| 1 | $\{0,2\}$ | no |
| 2 | $\{1,3\}$ | yes |
| 3 | $\{0,2\}$ | no |

The roots are $[0,2]$, the least set contains only photon $\{0,2\}$,
and the first witness is $[1,2,3,0]$. Rotation three is another
transport. Submitting it as the **first** witness fails replay.
The order goes from four to two, the multiplicity is $4/2=2$,
and the single fermion circle gives a negative class with positive
move character.

[The Rust tests](../../tests/qed_answer.rs) independently enumerate
successor permutations and photon pairings with external labels.
For one circle and $f$ paths, connectivity needs at least $f$ internal
photons to join $f+1$ components, so $f\le n/2$. Through four vertices
this gives 924 labelled connected one-circle tables. The tests add
four two-circle or open-line examples. For every set of size at most
two they try every vertex permutation on typed links and compare
fixers, placements, first maps and both directions of equality of the
joint keys (11,196 inputs with marks, 538 classes). Larger subsets on selected
graphs also have an independent coloured-flag test. The
[cross-language tests](../../tests/qed_replay.py) exercise the example,
alternate numberings, mixed marks and rejection of changed claims or
caller inputs. Kernel examples and the reader test distinguish the
reversed arrow $1\to0$, a repeated $13$ photon, the absent $01$ photon
and a multiplicity of one in the hand example. On the singleton
$[0],[1]$, the photon at zero is external and cannot be marked. Rust
checks the precise offending edge in `NotInternal` and separately
identifies duplicates, root and multiplicity errors. These tests check
implementations on finite cases.
