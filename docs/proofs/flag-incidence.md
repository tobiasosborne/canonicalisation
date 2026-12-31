# Checking quartic symmetry groups from the caller's slots

**Namespace** [Canon.FlagIncidence](../../lean/Canon/FlagIncidence.lean).
The [executable](../../lean/FlagMain.lean) reads a raw mate word and one
or two sparse coverage certificates. A caller can keep the word and cut
fixed while changing the search or checking a second result by a
[frame chain](../../lean/Canon/Glued/Frame.lean).

A loop has two distinct ends. Two parallel lines have four. Contracting
each line to an adjacency count would hide symmetries of these ends.
Keeping the flags makes the input stabiliser available for signs and
later gluings, including when a coefficient cancels.

## A. Encoding and all transports

**Assume** finite diagrams $D$ and $E$ with the same vertex palette size
$k$. Each flag has one owner and a natural number colour. A mate is
optional, reciprocal and distinct from its source. A transport is a pair
of bijections on vertices and flags preserving both colourings, owners
and optional mates. Every local slot permutation satisfying those
conditions is allowed.

**Prove** transports correspond bijectively to colour-preserving graph
isomorphisms on the finite node sets. A graph map is a pushforward.
Functions on natural numbers are compared on actual nodes, or extended
by the identity outside the graph when literal function equality is needed.

**⟨1⟩1. Construct the graph.** Number the $n$ vertices first and flag $i$
by $n+i$. Keep vertex colours below $k$ and add $k$ to each flag colour.
A flag row lists its owner and, if paired, its offset mate. Each vertex
row lists its offset flags in increasing order. These rows are closed,
sorted, duplicate-free, loopless and symmetric by
[Diagram](../../lean/Canon/FlagIncidence/Diagram.lean),
`row_vertex`, `row_flag`, `closed`, `sorted`, `nodup`, `loopless` and
`symmetric`. A physical loop gives an edge between distinct flag nodes
of the same owner.

**⟨1⟩2. Lift and restrict.** Use
[Transport](../../lean/Canon/FlagIncidence/Transport.lean) and
[Iso](../../lean/Canon/FlagIncidence/Iso.lean).

> **⟨2⟩1.** A transport acts separately on the two blocks. Its inverse
> undoes both bijections. The four combinations of endpoint sorts in
> ⟨1⟩1 give respectively no edge, ownership in either direction and
> paired flags. Each condition is preserved and reflected. Thus the
> combined permutation is an isomorphism (`Transport.iso`).
>
> **⟨2⟩2.** For the converse, the colour threshold recovers both
> sorts (`Diagram.colour_lt`), including isolated vertices. Restrict
> the isomorphism and its inverse. Each flag's unique vertex neighbour
> recovers its owner. Testing all possible flag neighbours recovers its
> optional mate, including absence. This constructs `ofIso`.
>
> **⟨2⟩3.** The two operations undo one another by `ofIso_push` and
> `Transport.faithful`. Thus `iso_iff`, `isoBij` and `readTransport_iff`
> also account for exchanges among parallel lines and both ends of a
> loop. The table reader checks the exact length.

**⟨1⟩3. QED.** By ⟨1⟩2 the correspondence is bijective. Applying $a$
then $b$ gives $b\circ a$ on the graph (`Transport.push_trans`).
For any transport $t$ to a fixed target, all such transports are uniquely
$a$ followed by $t$, with $a$ an input symmetry. Undo $t$ to recover
$a$ (`Transport.routes`).

## B. What the coverage check supplies

**Assume** `Coverage.Verified D.graph c` and, for comparisons, the
corresponding fact for $E$ and $d$. These facts follow from successful
[coverage checks](../../lean/Canon/SparseCoverage/Check.lean) by
`Coverage.sound`. No premise about the Rust search is needed.

**Prove** the submitted generator list lifts in order to the full input
group of order `c.order`. Equality of the two graph representatives
decides existence of a transport and yields all of them.

**⟨1⟩1. Separate the coverage facts.** `Verified` supplies graph closure,
the image length and isomorphism, legality of every generator, positive
order and a covered refinement tree. The
[coverage theorems](../../lean/Canon/SparseCoverage/Exact.lean) deduce
attainment, minimality in that tree, `Verified.canonical`,
`Verified.full`, `Verified.transports` and `Verified.order`. In particular
the order counts distinct input tables. A list of legal loops or a
subgroup order lower bound alone would leave fullness open.

**⟨1⟩2. Interpret the list.** Map each generator through A.⟨1⟩2,
retaining repetitions (`liftGenerators`, `checkedGenerators`). The lifts
display the submitted arrays entry by entry (`checkedGenerators_push`).
Induct on a forward word using A.⟨1⟩3. Conversely the reachable set
is finite, contains the identity and is closed under the generators.
By injectivity each generator permutes this set, so it is closed under
inverses too ([Generators](../../lean/Canon/FlagIncidence/Generators.lean),
`generated_iff`, `full_iff`). Apply ⟨1⟩1 to obtain `checked_full`.
`tableBij` transfers the exact count to transports (`checked_order`).

**⟨1⟩3. QED.** By ⟨1⟩1 and A.⟨1⟩2, the representatives agree exactly
when a diagram transport exists. Follow the first image then undo the
second. By ⟨1⟩2 and A.⟨1⟩3 every route arises from a generated input
symmetry followed by this map. There are exactly `c.order` routes
([Exact](../../lean/Canon/FlagIncidence/Exact.lean), `checked_canonical`,
`through_push`, `checked_routes`). This comparison uses the coverage
ordering. A quartic canonicaliser may choose different coordinates.

## C. Closed words and frames

**Assume** `checkQuartic n left w c` succeeds. The array $w$ has
$4n$ slots in blocks of four. For the independent comparison assume
`Frame.check` succeeds with bases covering all vertices and all slots
of the same frame. For the sign statement supply a move $t$ and a
`Glued.Character` on the frame group.

**Prove** the projected list generates precisely the marked group of the
prefix cut, and the full group when `left = n`. The order and subgroup
agree with the frame check. The projected list suffices for the supplied
character on the transport coset.

**⟨1⟩1. Bind the input.** By
[Words](../../lean/Canon/FlagIncidence/Words.lean), `readMatching_iff`,
and [Replay](../../lean/Canon/FlagIncidence/Replay.lean),
`checkQuartic_iff`, the cut lies in $[0,n]$ and a fixed-point-free
involution $M$ writes back exactly $w$. The checked graph is built from
that $M$. Vertex colour 0 is the prefix, colour 1 its complement and
every flag has colour 2.

**⟨1⟩2. Convert to moves.** Ownership forces every block to move together.
Tabulate the flag permutation and inverse. Every mate-preserving block
permutation conversely determines its vertex permutation, obtained from
the first slot of each block. Preserving colours is precisely preserving
the ordered sides ([Quartic](../../lean/Canon/FlagIncidence/Quartic.lean),
`moveBij`, `cut_slots_iff`, `quartic_iso_iff`). All vertices have colour
0 when `left = n`. The cut may also be carried to an arbitrary side by
a transport (`canonical_transport`).

**⟨1⟩3. Transport generation and order through a frame.** A
[Framing](../../lean/Canon/FlagIncidence/Glued.lean) is a bijection from
the diagram symmetries to the frame fixers. Its projection sends
`a.trans b` to `(project b).mul (project a)` because `Move.mul` applies
the right operand first. `Glued.moves` writes group multiplication in
application order.

> **⟨2⟩1.** Idempotence forces the projected identity to be the identity.
> Apply the product law to inverse pairs to obtain `Framing.one` and
> `Framing.inv`. Induct on generated words from B.⟨1⟩2 and transfer size
> along the bijection. This gives `Glued.Exact` by `Framing.exact`.
>
> **⟨2⟩2.** `Frame.check_exact` supplies another exact list on the same
> predicate. Equality of sizes and equivalence of membership follow
> (`Framing.agree`). Generator order and choice may differ.
>
> **⟨2⟩3.** The character hypothesis is
> $\chi(tg)=\chi(t)\mathbin{\mathrm{xor}}\chi(g)$ for each fixer $g$ and
> every $t$. By [Glued.reading_exact](../../lean/Canon/Glued/Signs.lean)
> and ⟨2⟩1 an odd generator detects exactly the presence of an odd
> fixer (`Framing.signed`). In this case both signs occur, forcing
> cancellation of an invariant rational scalar (`Glued.Signed.cancel`).
> The group remains available. A concrete interpretation as routes to
> a target also requires $t$ to map the input to that target.

**⟨1⟩4. QED.** Instantiate ⟨1⟩3 by `whole` or `marked` from ⟨1⟩2.
The latter accepts any ordered side. For the prefix, `initial_colour`
identifies the colour functions and `prefixFrame_project` gives the
literal `toMove` projection. Apply ⟨1⟩1 and B.⟨1⟩2 to get `prefix_result`
and `whole_result`, including `FrameResult.agree`.

## D. Open pieces, normal kernel and quotient

**Assume** `checkPiece m w c d` succeeds. Use the same caller word
for both checks. A free slot is encoded by the local length $4m$.
Write $H$ for the free group, $K$ for the pointwise leg kernel and $B$
for the image on the ordered legs.

**Prove** the free, pinned and induced lists generate $H,K,B$
respectively. The kernel is normal, $H/K\cong B$ and the printed
division $|B|=|H|/|K|$ is exact.

**⟨1⟩1. Identify the two graphs.** `readPiece_iff` and `checkPiece_iff`
give one partial matching with the required owners and uniform colours.
A final round trip excludes every larger sentinel. The vertex map is
forced by the slot map (`piece_faithful`). Number the free flags in
increasing order. `Diagram.numbering` is bijective. Pinning gives free
leg $j$ colour $3+j$ and matched flags colour 2 (`readPiece_pin_colour`).

**⟨1⟩2. Recover the kernel.** Between two presentations, preserving
pin colours means sending each rank to the same rank. Within one
presentation this fixes each free slot by injectivity of numbering.
Hence `pinBij` identifies pinned transports with precisely those free
transports satisfying this extra condition
([Boundary](../../lean/Canon/FlagIncidence/Boundary.lean), `pin_iso_iff`,
`Transport.fixesBoundary_iff`, `pinned_canonical`). Apply B.⟨1⟩2 to both
graphs. Forgetting the pin colours respects composition and inverses,
so the unpinned generators of $d$ generate exactly $K$
(`pinned_generators`).

> **⟨2⟩1. Read either group on the local slots.** Replace each missing
> mate by a fixed point. Distinctness ensures these are the only fixed
> points. A block permutation commutes with the resulting wiring exactly
> when it preserves the partial matching. Pinning the fixed points adds
> exactly the kernel condition (`Local.fixed_iff`, `Local.fix_iff`).
>
> **⟨2⟩2.** Tabulate the flag permutation and inverse. Ownership
> ensures both respect blocks. Conversely read the vertex and slot
> tables of each fixing move. As in C.⟨1⟩2 these are inverse operations.
> Compose with `pinBij` for the kernel, then apply C.⟨1⟩3. Thus
> [Local.result](../../lean/Canon/FlagIncidence/Local.lean) gives both
> frame results from the piece word alone.

**⟨1⟩3. Form the quotient.** Use
[Quotient](../../lean/Canon/FlagIncidence/Quotient.lean).

> **⟨2⟩1.** Restrict to open occurrences and change coordinates by the
> numbering of ⟨1⟩1. This commutes with composition (`Transport.onLeg_trans`).
> Mapping a word maps every letter, and each image word lifts via the
> same letters (`image_generators`). Its identity fibre is $K$
> (`Transport.fixes_iff_one`).
>
> **⟨2⟩2.** The identity fibre is a subgroup. Conjugation preserves it
> since the two outside permutations cancel (`Transport.kernel_subgroup`,
> `Transport.kernel_normal`). Two maps have the same effect precisely
> when following the first by the inverse of the second belongs to $K$
> (`Transport.same_coset`, `Transport.coset_eq`).
>
> **⟨2⟩3.** By ⟨2⟩2 each coset determines a unique realised permutation
> and any lift gives the inverse on classes. The product descends by
> ⟨2⟩1. The bijection preserves multiplication (`Transport.quotient`,
> `Transport.quotient_mul`).

**⟨1⟩4. QED.** For each realised permutation choose a lift. Undoing it
gives a bijection from the fibre to the pinned group (`boundaryFibre`).
Thus $|B||K|=|H|$ by `numbered_boundary_order`. By B.⟨1⟩2 and positivity of
the pinned order, `c.order / d.order` counts the image and quotient with
zero remainder (`piece_orders`, `piece_result`). With no legs, $K=H$.
With every slot free the kernel is trivial by ⟨1⟩1. These statements
include the empty piece.

## E. Comparing both sides of a gluing

**Assume** an ambient matching $M$ and a side $C$ of its vertices. For
the two-sided comparison assume an accepted `Glued.check input C r` and
accepted `checkPiece` calls on `input.left` and `input.right`.

**Prove** each local list, extended by the identity off its side,
generates the corresponding frame group or kernel. Both orders and the
boundary image agree with the glued report on that side. If a closed word
splits into the same input at a prefix cut, accepted `checkQuartic` calls
at that cut and at `left = n` agree with the marked and full reports.

**⟨1⟩1. Verify the local coordinates.** Enumerate the vertices of $C$
in increasing order. Send a local slot to the same place at its ambient
vertex. This is increasing and hits exactly the selected flags, hence
lists `Glued.flags C` in order (`Side.flags_eq`). The ambient internal
wiring preserves this set and squares to the identity. Its fixed points
there are exactly the crossing ends (`Side.embed_wire`, `Side.fixed_iff`).
An internal mate's index in the list is its local number. A crossing
mate's absent index is the list length. Thus `Side.word` and `Side.read`
recover exactly [Glued.part](../../lean/Canon/Glued/Input.lean), including
for noncontiguous $C$ ([Side](../../lean/Canon/FlagIncidence/Side.lean)).

**⟨1⟩2. Extend and restrict.** Act as the local permutation on ⟨1⟩1
and fix the other slots pointwise. This respects vertex blocks and
commutes with internal wiring (`Side.extend_fix`). Conversely every
piece fixer preserves the side and restricts to a transport. Restriction
and extension undo each other on both sorts. Composition satisfies the
law of C.⟨1⟩3 (`Side.extend_restrict`, `Side.restrict_extend`,
`Side.extend_trans`). This constructs `Side.free`. By D.⟨1⟩2 and
`Glued.kernel_iff`, the same extension gives `Side.pinned`
([Piece](../../lean/Canon/FlagIncidence/Piece.lean), `Side.kernel_extend`).

**⟨1⟩3. Compare boundary actions.** Filter the ordered list in ⟨1⟩1 to
obtain the same leg numbering (`Side.legs_eq`). At rank $j$ the ambient
effect lists the embedded slot of the image rank (`Side.effect_at`).
Conjugating a pointwise fixer by a piece move still fixes every leg.
Two effect lists agree exactly for a relative move in the kernel
(`Glued.kernel_normal`, `Glued.effects_eq_iff`, `Side.same_effect`).
Apply C.⟨1⟩3 to both frames and D.⟨1⟩4 to
[Glued.image_size](../../lean/Canon/Glued/Cut.lean). This proves the
two exact groups and the size of `Glued.Effects` (`piece_frame_result`).

> **⟨2⟩1. From local ranks to ambient slots.** For any permutation of
> the leg ranks generated by the free sparse list, D.⟨1⟩3 gives a
> transport with that action. Extend it by ⟨1⟩2. Exactness of the
> glued piece report puts the extension in its generated group.
> By `Side.effect_at`, each entry of the effect list is the embedded
> slot at the indicated image rank.
>
> **⟨2⟩2. From slots to ranks.** Restrict a generated glued move by
> ⟨1⟩2. Extending restores it, so ⟨2⟩1 gives the same effect list.
> The embedding and inverse numbering are injective. Hence agreement
> at each slot forces equality of the rank permutations. Apply
> `image_generators` to the restriction. This proves equality of the
> realised permutation sets (`PieceReplay.Agreement.boundary`), even
> if the two lists of generators differ.

**⟨1⟩4. QED.** [Glued.check_sound](../../lean/Canon/Glued/Check.lean)
identifies the split of `r.input` with the caller's two arrays and
joining. The local degrees follow from their lengths. Its piece checks
independently establish exactness of their full lists and their filtered
kernel lists. A general generating set need not contain generators of
the kernel as a sublist. Use the separately checked lists here.
Apply ⟨1⟩3 to both sides and compare membership and size on the same
predicates ([Agreement](../../lean/Canon/FlagIncidence/Agreement.lean),
`PieceReplay.agree`, `gluing_agree`). The split determines the closed
matching (`Glued.Verified.uniqueInput`), so C.⟨1⟩4 and `Glued.check_sound`
describe the same full and marked groups (`closed_agree`).

## F. Input binding and limits

**Assume** a typed word and proposed cut or piece. **Prove** some
certificate exists exactly for a valid instance. Reusing an accepted
proof forces the same input in its original coordinates.

**⟨1⟩1. Existence.** The finite readers check length, bounds and
reciprocity. The graph construction traverses finite tables and lists.
Coverage replay has graph size plus one as recursion fuel and consumes
a finite proof. A.⟨1⟩1 gives closed graphs, so
[Coverage.has_certificate](../../lean/Canon/SparseCoverage/Complete.lean)
gives accepting certificates. Conversely acceptance entails the reader
conditions of C.⟨1⟩1 or D.⟨1⟩1 (`quartic_checkable_iff`,
`piece_checkable_iff`).

**⟨1⟩2. Reuse.** With the same certificate the two images are the same
table, so undoing one after the other gives the identity on the input
(`Verified.bound_to_input`). Node count fixes the degree. A.⟨1⟩2
then fixes the colours and mates (`diagram_bound`). For prefix cuts
two different valid lengths would disagree in colour at the smaller
length. For partial words either proof already fixes all mates.

**⟨1⟩3. QED.** Apply the reader round trips to ⟨1⟩2
([Binding](../../lean/Canon/FlagIncidence/Binding.lean), `quartic_bound`,
`piece_bound`). With no legs the free and pinned graphs coincide.
Otherwise even one open flag changes colour, so swapping the proofs
fails (`swap_iff`). Reassigning distinct ranks alone leaves the
pointwise kernel and its order unchanged. The actual colours bind a
proof to the requested ranks. Equality of pinned representatives permits
a rank-preserving change of coordinates by D.⟨1⟩2.

**Verification boundary.** These are proofs about typed Lean values.
The [Rust encoding](../../src/sparse/flags.rs), [gluing adapter](../../src/glued/incidence.rs),
DIMACS and certificate parsing, text conversion, I/O and native execution
are tested separately. The explicit Rust gluing and glued protocol
support at most twelve vertices. The flag checker has no fixed degree
cap. Search can exhaust its node budget, and either process can run
out of memory or time. Existence in ⟨1⟩1 promises no particular producer
budget or speed. The CLI computes the boundary order from the two
accepted orders. It accepts no separate numerical boundary claim.
The group check supplies no linear relations or fusion rule.

## Reproduce the comparison

The two forms of the command are

```text
canon-flag-check closed LEFT proof.cover MATE…
canon-flag-check piece free.cover pinned.cover MATE…
```

Supply one number per slot. For a closed word, `LEFT` counts the
vertices in the prefix. Setting it to the total requests the full
group. For a piece, the local width denotes a free slot.

For example, join two loops by two parallel edges. These commands
run from the repository root.

```sh
cargo build --locked --example glued --bin canon-sparse-cover
(cd lean && lake build canon-flag-check)
for kind in cut full left left-pinned; do
  target/debug/examples/glued graph "$kind" 1 4 5 3 2 0 1 7 6 >"target/$kind.dimacs"
  target/debug/canon-sparse-cover "target/$kind.dimacs" 10000 >"target/$kind.cover"
done
lean/.lake/build/bin/canon-flag-check closed 1 target/cut.cover 4 5 3 2 0 1 7 6
lean/.lake/build/bin/canon-flag-check closed 2 target/full.cover 4 5 3 2 0 1 7 6
lean/.lake/build/bin/canon-flag-check piece target/left.cover target/left-pinned.cover 4 4 3 2
```

The cut and full orders are 8 and 16. The left group has order 4,
its kernel has order 2, and both permutations of the legs occur.
The [kernel example](../../lean/Canon/FlagIncidence/FrameExamples.lean)
applies `gluing_agree` to this same word, cut and both piece checks.

Run `make flag-check`. The [replay test](../../tests/flag_replay.py)
exports DIMACS, calls `canon-sparse-cover` and checks coverage against
the caller's raw words. It closes the submitted permutations, compares
all 105 eight-slot pairings at cuts 0, 1 and 2 with the
[exhaustive oracle](../../tests/quartic_reference.py), and checks the
[first four reference fixtures](../../benches/glued_reference.md). For the
same words and cuts it replays the separate glued claim with
[canon-glued-check](../../lean/GluedMain.lean). It compares all orders
and the actual sets of leg permutations. For the latter it projects
the glued generators before closing them and restricts the sparse
group after closure. It distinguishes malformed lengths, self-mates,
repeated or out-of-range slots and oversized cuts from proof failures.
[Small Lean examples](../../lean/Canon/FlagIncidence/Examples.lean)
include a loop with two legs, a rank-changing map and a corrupted order.
The [frame example](../../lean/Canon/FlagIncidence/FrameExamples.lean)
checks a standalone piece and its extension on the right. Omitting its
loop flip and lowering both orders preserves the product identity but
fails the frame check (`Examples.Loop.lost_kernel`).

With four parallel lines the marked order is $4!=24$. Exchanging the
vertices doubles the full order to 48. With two parallel lines and a
loop on each side, each loop flips independently. The pointwise kernel
of the marked action has order $2\cdot2=4$. Exchanging the two lines
gives marked order 8 and exchanging sides gives full order 16.
The replay also rejects altered tables and tree records, substitutions
of isomorphic words, and a valid proof for a different assignment of
leg colours. Another substitution gives exact arithmetic $12/4=3$ in
place of the correct $12/2=6$. Removing the loop flip from both proofs
of a piece and halving both orders keeps the correct quotient $2/1$.
These proofs fail before any quotient is printed.
