# One oriented electron circle with fixed photon names

**Namespace** [Canon.QEDChords](../../lean/Canon/QEDChords.lean)

Use the [QED graph conventions](../qed.md#what-is-fixed). A table with
$N$ vertices numbers them from zero. A photon entry below $N$ is another
vertex. Entry $N+j$ denotes external photon $j$. An isomorphism sends an
old vertex to its new name and commutes with the successor and photon
tables, fixing all external names. It preserves the arrows. There is no
additional identification by reversal.

## A. Reading one circle from the tables

**Assume** `QEDGraph.Valid g`, empty `incoming` and exactly one entry in
`(classify g).cycles`. These are `Single g`. For the rooted statements
assume also that there is at least one external photon.

**Prove** the graph is connected. Starting at the unique contact of
photon zero and following the arrows gives the existing canonical
numbering. The only closed loop has length $N$, the sign is negative,
the automorphism order is one, and deleting any single internal
propagator preserves connectivity.

**Lean** [Orbit](../../lean/Canon/QEDChords/Orbit.lean) and
[Circle](../../lean/Canon/QEDChords/Circle.lean).

**⟨1⟩1. Every vertex lies on a cycle of the successor $s$.**
The incoming list is empty, so validity makes $s$ a permutation of the
$N$ vertices (`Single.inside`, `Valid.succ_inj`).

> **⟨2⟩1.** If $s^i v=s^j v$ with $i<j$, cancel $i$ applications
> of $s$ to get $s^{j-i}v=v$.
>
> **⟨2⟩2.** Among $v,sv,\ldots,s^Nv$ two entries coincide. Otherwise
> a list of $N+1$ distinct entries fits in $N$ places. By ⟨2⟩1 a
> positive return exists by step $N$. Choose the first one.

**⟨1⟩2. Every vertex reaches zero.** By ⟨1⟩1 a vertex with no smaller
successor iterate has a first return with all intermediate values
strictly larger. The graph reader reports it by `QEDGraph.loopAt_iff`.
This applies to zero. A second such vertex would produce a
second list entry even if both lengths coincided. Sorting preserves
length, contrary to `Single.one`. Hence every positive vertex reaches a
smaller one. Induct on the vertex number, as in the proof of
`Single.reaches`.

**⟨1⟩3. Each tour visits all vertices exactly once before returning**
(`Single.reaches`, `Single.tour_exact`).

> **⟨2⟩1.** By ⟨1⟩1 a step along a cycle of length $m$ can be undone
> by $m-1$ further forward steps. Induct on a path to undo the whole
> path. By ⟨1⟩2, go from any vertex to zero and from zero to
> any other vertex.
>
> **⟨2⟩2.** Before first return all visits are distinct by ⟨1⟩1.
> Later visits repeat these by induction on the step number. By ⟨2⟩1
> the first tour therefore permutes all $N$ vertices. It also proves
> connectivity since any cut closed under the edges is closed under $s$
> (`Single.diagram`, `QEDGraph.edges_closed`).

**⟨1⟩4. The canonical image of $s^ir$ is $i$ for $0\le i<N$**, where
$r$ carries photon zero (`Single.root`, `Single.canonical`).

> **⟨2⟩1.** The external-label permutation gives a vertex carrying
> $N$. It is unique by `Valid.mate_inj`. There is no incoming line, so
> `roots` lists just this vertex.
>
> **⟨2⟩2.** At step $i$ of `lay` the visited prefix comprises the
> first $i$ iterates and the fuel is $N-i$. The next iterate for $i<N$
> is new by ⟨1⟩3. At exhaustion every photon leads to an external name
> or an already visited vertex. Thus `across` cannot extend the list
> (`Single.trace_eq`).
>
> **⟨2⟩3.** By ⟨2⟩1 the chosen image is the inverse of this tour.
> The image intertwines both ports by `QEDGraph.image_iso`, giving
> successor table $[1,2,\ldots,N-1,0]$ and photon entry $N$ at zero.
> Conversely, an isomorphism between two tables in this form fixes
> zero by its photon and then every vertex by induction along the
> arrows, so the tables agree (`Circle.unique`).

**⟨1⟩5. Read the sign and group.** In the numbering of ⟨1⟩4 only zero
reports a cycle and its length is $N$ (`Circle.cycles`). The external
fermion permutation is empty, hence the negative bit is true
(`Circle.negative`). This agrees with the parity of the full contraction
including the field order at the vertices (`Single.wick`,
`QEDGraph.negative_eq_contraction`). The contact in ⟨1⟩4 fixes one
vertex. Apply `QEDGraph.boundary_order` and `QEDGraph.order_exact`
to get order one (`Single.order`). Any two maps to the same target
agree at the contact, so rigidity gives equality (`Single.transport_unique`).

**⟨1⟩6. Every deletion preserves connectivity.** Let $n=N-1$. The first
$n$ fermion propagators, in positions $0$ through $n-1$, form the path
tree rooted at zero with parent $v-1$ for $v>0$ (`Circle.edge`,
`Circle.tree`). The propagator in position $n$ joins $n$ to zero.
Its tree path contains every tree edge, by induction down from $n$.
Apply `QEDGraph.irreducible_iff` (`Circle.proper`).
The argument uses edge positions, so it covers the two parallel arrows
at $N=2$. At $N=1$ the tree has no edges.

**⟨1⟩7. QED.** Connectivity follows from ⟨1⟩3. Apply the classification
invariance `QEDGraph.classify_eq` along the image in ⟨1⟩4 to transfer
⟨1⟩5–6 to the input numbering (`Single.classification`).

## B. A bijection with attached matchings

**Assume** $N=n+1$ vertices and $P=p+1$ individually fixed photon names.
In a `Rooted g n p` table, validity and the circle of A hold, vertex
zero carries photon zero and the external photon count is $P$. A
`Decoration n p` is a fixed-point-free involution on
$\mathrm{Fin}(n)\sqcup\mathrm{Fin}(p)$ satisfying `QEDCounts.Attached`,
so no two external names are paired.

**Prove** rooted tables and decorations are in bijection. Every
`Single` graph of these dimensions has exactly one decoration up to
directed isomorphism and exactly one map to its encoding.

**Lean** [Decoration](../../lean/Canon/QEDChords/Decoration.lean) and
[Inverse](../../lean/Canon/QEDChords/Inverse.lean).

**⟨1⟩1. Write a decoration.** Reserve vertex zero for label zero.
Number the remaining positions $i+1$ and the remaining labels $N+j+1$.
These ranges are disjoint and avoid $N$ (`number_inj`, `number_ne`).
Write $N$ at zero, then the numbered mate at each other vertex, using
the successors of A (`encode_root`, `encode_mate`, `encode_circle`).
The involution supplies reciprocal internal pairs, with no self-pair.
Every external name has a vertex partner by attachment and has just
one by injectivity. This proves validity and the label count
(`encode_rooted`).

**⟨1⟩2. Read a rooted table.** Remove vertex zero and its photon.

> **⟨2⟩1.** At any remaining vertex, a target of zero would require a
> return from zero, whose target is $N$. A target of $N$ would repeat
> the name at zero. Every other target falls in one of the ranges of
> ⟨1⟩1 by validity (`Valid.mate_inj`, `Valid.labels`).
>
> **⟨2⟩2.** Invert these ranges at the vertices. At an external name
> find the position of its value in the photon table. This position
> exists, is unique and is positive by the label permutation and ⟨2⟩1.
> Internal pairs return by validity. External pairs return by uniqueness
> of the contact. No point maps to itself, and all external points map
> to vertices. This gives `decode` with the vertex equation `decode_mate`.

**⟨1⟩3. The maps are inverse.** After writing and reading, the vertex
equations of ⟨1⟩1–2 and injectivity of numbering give the original
vertex mates. These determine the external mates by attachment and
involution (`decoration_ext`, `decode_encode`). Reading and writing
restores the whole photon table, including zero. The successor and
incoming tables are forced by the circle (`Circle.eq_ring`,
`encode_decode`). These are the two laws of `rootedBij`.

**⟨1⟩4. QED.** A rooted table has one reported cycle by A and is its
own least table (`Rooted.single`, `Rooted.least_eq`). By `Circle.unique`
and ⟨1⟩3, two encodings are isomorphic exactly when their decorations
agree (`same_encode_iff`). In an arbitrary numbering, directed
isomorphisms preserve the set of photon names in both directions
(`names_eq`). Thus A gives a rooted least table of the same dimensions
(`Single.rooted`). Decode it and use A's canonical image. Any other
encoding reached is isomorphic to this one, hence equal with the same
decoration. The maps agree by `Single.transport_unique`. This is
`Single.unique_decoration`.

## C. Enumeration and exact cardinality

**Assume** arbitrary natural $n,p$ in the convention of B.

**Prove** the executable list `tables n p` contains exactly one canonical
table per class in B. It is empty unless $n=2c+p$ for a natural $c$.
In that case its size is $n!/(2^c c!)$.

**Lean** [Insert](../../lean/Canon/QEDChords/Insert.lean) and
[Enumerate](../../lean/Canon/QEDChords/Enumerate.lean).

**⟨1⟩1. Inserting a pair is injective in its data.** Relabel the old
tips together with two new points. Keep the old involution on the old
part and exchange the new points. The resulting matching determines
the old one for any fixed relabelling, by restricting to the
old points. The two public injection results below use this fact.

> **⟨2⟩1.** With $n+1$ positions and $p+1$ names remaining, choose
> position $i$ for the last name. Increase every old position at or
> above $i$ by one. This embeds the old positions in order and misses
> exactly $i$ (`skip_lt`, `skip_inj`, `skip_cases`). The added pair is
> attached and the last name determines $i$ (`addLabel_at`,
> `addLabel_mate`, `addLabel_inj`).
>
> **⟨2⟩2.** With $n+2$ positions and no names remaining, pair the last
> position with any of the $n+1$ earlier positions $i$. Use the same
> embedding among the earlier positions. The last partner determines
> $i$ (`addChord_at`, `addChord_inj`).

**⟨1⟩2. The list has no repetitions.** The empty matching supplies one
entry at $(0,0)$. A lone remaining vertex without a name or a name
without any remaining vertex gives an empty list. Otherwise use the
appropriate case of ⟨1⟩1 on the smaller list. Each recursive call
removes one or two positions. A repeated entry would force the same
chosen position and the same smaller entry by ⟨1⟩1, contradicting
distinct position indices or induction (`nodup_insertAll`,
`decorations_nodup`).

**⟨1⟩3. The list is exhaustive.** Its length satisfies the recurrence
`QEDCounts.photons`, since each insertion multiplies length by the
number of positions available (`length_insertAll`, `decorations_length`).
By [the photon count, C ⟨1⟩3](qed-counts.md#c-connected-diagrams),
`QEDCounts.photon_card` is the cardinality of precisely the attached
matchings of B. If a decoration were absent, prepending it to the
list of ⟨1⟩2 would give more distinct entries than this cardinality
(`mem_decorations`).

**⟨1⟩4. Evaluate the count.** The base cases and the two reductions
give the empty list whenever $n-p$ is odd or $n<p$
(`decorations_empty`). For $n=2c+p$, `QEDCounts.photons_closed` and
⟨1⟩3 give the exact product identity
$|\mathrm{decorations}(n,p)|\,2^c c!=n!$ (`count_mul`). Divide by
the positive factor (`count_closed`). The factors remove endpoint
order within a chord and order among chords. The arrow direction is
fixed and there is no further division by two.

**⟨1⟩5. QED for the list.** Map ⟨1⟩2–4 through B. The resulting tables are
distinct and exactly the rooted tables (`tables_nodup`, `mem_tables`,
`tables_length`). B supplies every input's unique transport. At
$(0,0)$ the graph has successor $[0]$ and photon table $[1]$. At
$(1,0)$ the list is empty. At $(1,1)$ the two opposite arrows are
distinct propagators, with successors $[1,0]$ and photons $[2,3]$.
With two chords the kernel evaluates the recurrence to 630 at
$(7,3)$ and 45,360 at $(9,5)$ (`four_photons`, `six_photons`).

### Rust traversal

[Circles](../../src/qed/chords.rs) accepts the **total** named photon
count $P>0$ and $c$. It keeps the arrow table fixed throughout.

**⟨1⟩6. Invariant.** At depth $k$ the ordered free list consists of
the positions still available in C ⟨1⟩1. The occupied positions
encode the $k$ chosen edges plus the root. Initially positions
$1,\ldots,N-1$ are free. While names remain, remove the chosen
position and write the highest remaining name. Then remove the largest
free position and its chosen partner at each step, writing both mates.
These are exactly the two choices of C ⟨1⟩1 in reverse insertion order.

**⟨1⟩7. QED for the traversal.** At a leaf every entry has been written.
On return, restore the chosen position at its saved index, then restore the
largest position if the partner was internal. Descendants used only
free positions by ⟨1⟩6, so the partner read during undo is intact.
Advance through each choice once and stop at exhaustion of the root.
The tests compare sets of rooted tables and their skeleton bits.
They do not require Rust and Lean to visit rows in the same order.
A visitor break returns early with no completeness claim.
Unrepresentable dimensions
and a missing root are errors. The stack and tables take linear space,
and ordered vector insertion or removal can move linearly many entries.

## D. Two chords

**Assume** B with $n=4+p$. Erase all named photon contacts when
reading the chord endpoints. Retain the full labelled diagrams when
counting.

**Prove** exactly one of two cyclic patterns occurs. It is invariant
under directed isomorphism. The alternating and adjacent parts have
sizes $(4+p)!/24$ and $(4+p)!/12$ respectively.

**Lean** [Split](../../lean/Canon/QEDChords/Split.lean).

**⟨1⟩1. Read the internal tips.** In arrow order keep $(v,w)$
precisely when the mate of $v$ is the internal vertex $w$
(`mem_endpoints`). Inserting a named contact at $i$ inserts no
internal pair. It applies the increasing embedding of C ⟨1⟩1 to both
coordinates of every old pair. Membership follows from
`addLabel_mate`, `addLabel_at` and `skip_cases`. Strict order of
the first coordinates makes these membership tests determine the
whole list (`endpoints_addLabel`). With no names left every position
is internal. Induction using C ⟨1⟩3 now gives $n-p$ tips for any
decoration (`endpoints_size`).

**⟨1⟩2. Classify four tips.** Write $a,b,c,d$ for their positions in
order. At $p=0$, C ⟨1⟩1 pairs $d$ with $a$, $b$ or $c$, forcing the
other pair. The kernel checks all three lists (`four_tips`).

| Pairs | Word in arrow order | Skeleton |
|---|---|---|
| $ad,bc$ | `abba` | Adjacent |
| $ac,bd$ | `abab` | Alternating |
| $ab,cd$ | `aabb` | Adjacent |

> **⟨2⟩1.** Each row states all four reciprocal entries of `Pattern`.
> Injective renaming preserves each pattern (`Pattern.map`). By
> ⟨1⟩1 and C ⟨1⟩3 induction on $p$ gives a pattern for every decoration
> of this size (`two_chords`).
>
> **⟨2⟩2.** The first tip has the third as mate exactly in the middle
> row. This is the test in `readFour`, proving that the returned
> skeleton is unique (`Pattern.read`, `Pattern.unique`, `split_iff`).
> By ⟨1⟩1 the test returns a skeleton exactly at $n=4+p$
> (`split_some_iff`).

**⟨1⟩3. Change the cut or numbering.** Moving the cut past one tip
preserves the middle pattern and exchanges the other two
(`Pattern.rotate`). Moving past an external contact changes nothing by
⟨1⟩1. Rust starts the walk at vertex zero. It checks validity, empty
incoming, more than four vertices, no early return to zero and exactly
four internal tips. The [cut test](../../tests/qed_chords.rs) moves
each of the five vertices to zero in turn for all three patterns with
one external photon. In Lean `graphSplit` reads the least table.
Directed isomorphisms between diagrams preserve that table by `QEDGraph.least_eq_iff`
(`graphSplit_invariant`). By B, reading the encoding gives the
decoration's own split (`graphSplit_encode`). Combining with ⟨1⟩2
classifies the original input (`Single.split_exact`).

**⟨1⟩4. QED.** The three base entries in ⟨1⟩2 contribute one
alternating and two adjacent diagrams. By ⟨1⟩1, adding a new name
preserves the split, while C gives $4+p+1$ choices for its position
(`split_addLabel`, `part_succ`). Induction multiplies each count and
the total by that same factor. Thus three times each filtered count
equals the total times its base multiplicity (`part_ratio`). Use C's
total $(4+p)!/8$ and ⟨1⟩3 for the two claimed counts on decorations
and ordinary tables (`part_count`, `graph_part_count`). The kernel
checks 210 and 420 at $P=4$, and 15,120 and 30,240 at $P=6$
(`four_photons_split`, `six_photons_split`). These are labelled diagram
counts. The split gives no equality or value of integrals.

## E. Replay against the caller's dimensions

**Assume** the caller supplies $n,p$ independently of a list of typed
`QEDBatch.Row` values. Each row supplies a graph and one extra field.
That field is empty outside the two-chord case, $[1]$ for alternating
and $[0]$ for adjacent.

**Prove** the batch starting with an empty set succeeds with final size
`(QEDCounts.photons n p).toNat` exactly when the submitted graphs are a
permutation of C's tables and all extra fields agree with D.

**Lean** [Replay](../../lean/Canon/QEDChords/Replay.lean).

**⟨1⟩1. Check one row.** Check validity, equality with the indicated
arrow table and empty incoming list, the photon at zero and the
external count. By B and `Circle.eq_ring`, this is equivalent to being
an encoding at the requested dimensions (`checkRooted_iff`,
`checkRooted_exact`). In particular a rotated table with the wrong
contact at zero fails. By B such a rooted table is its own least
table. Hence the local test compares the extra field to precisely the
graph's split (`Replay.good_iff`).

**⟨1⟩2. Cover the list.** By `QEDBatch.sound`, successful rows pass
⟨1⟩1 and are pairwise inequivalent. Thus the graphs are distinct and
all occur in C's list. By `tables_length` the two sizes agree, so
`QEDBatch.covers` gives the reverse inclusion. Using `tables_nodup`
yields the claimed permutation (`Replay.accepted`).

**⟨1⟩3. QED.** Conversely, a permutation of the list has no repeated
graph by C and no equivalent pair by B. All rows pass by ⟨1⟩1 when
their fields agree. Apply `QEDBatch.accepts` and its size theorem
(`Replay.accepts`). Premature termination supplies no completeness
claim. The checker stores the full set of graph keys.

## F. Exhaustiveness in the general graph replay

**Assume** no external fermions, $P=p+1$ fixed photon names and loop
rank $L=c+1$. Choose connected or proper and `one` or `one-even`.
Start the [general replay](qed.md#r-replay) with an empty set. Require
all transitions to succeed and the final size to equal `oneCount p c b`,
where $b$ requests even length. This check is in addition to the count
supplied by the caller.

**Prove** the canonical keys are a permutation of `oneTables p c b`.
A diagram in any numbering passes the specified cuts exactly when it
is isomorphic to a submitted input.

**Lean** [Coverage](../../lean/Canon/QEDChords/Coverage.lean),
`QEDReplay.accepted_one_complete`.

**⟨1⟩1. Embed the classes in C's list.** For any matching diagram,
`QEDReplay.Rule.one_iff` and the empty incoming list give `Single`.
Since $L>0$, `QEDCoverage.rank` gives $N+2=2L+P$, hence $N=2c+p+1$.
By A ⟨1⟩7 its cycle has length $N$ and the diagram is already 1PI.
For an odd $N$ with $b$ set, there is no such diagram. Otherwise B
⟨1⟩4 and `mem_tables` put the least graph in `tables (2*c+p) p`.
Equal keys imply isomorphism by `QEDGraph.least_eq_iff`, so this
embeds **graph classes into rooted tables**. This direction supplies
the upper bound even when the submitted inputs use arbitrary names.

**⟨1⟩2. Check the bound.** Take the empty list in the excluded parity
case and C's list otherwise. By C ⟨1⟩4–5 its length is zero or
$(2c+p)!/(2^c c!)$ respectively. The checker uses `QEDCounts.photons`
via `tables_length`, without generating the tables. By ⟨1⟩1 and
`QEDBatch.sound` the accepted keys form a distinct subset. Equality of
sizes gives reverse inclusion by `QEDBatch.covers`. Both lists are
duplicate-free, hence permutations.

**⟨1⟩3. QED.** For any matching diagram find its key by ⟨1⟩1–2 and
apply `QEDGraph.least_eq_iff`. Conversely, an isomorphism from a row
preserves the incoming length, photon count and classification by
`Iso.incoming`, `names_eq` and `QEDGraph.classify_eq`. Thus all request
conditions transfer from that row. The theorem needs no assumption
about producer coverage or the accuracy of the caller's estimate.

### Evidence and limits

At $P=1,c=0$ the unique table of C passes `one` and fails `one-even`.
[General replay tests](../../tests/qed_replay.py) compare the 630 keys
with the eight-vertex single-cycle slice of a separate 744-row stream.
Removing a middle row and supplying 629 as the expected count fails as
incomplete for both selectors. Without a fixed photon, with external
fermions or at zero loop rank, F gives no coverage guarantee.

The hand example has successors $[1,2,3,4,5,0]$ and photon table
$[6,3,4,1,2,7]$. The internal pairs $13,24$ alternate. The kernel
checks this and rejects a second cycle, self-pairing, a repeated
name and a rotation with the wrong root (`Replay.rooted_example`,
`Replay.reject_mutations`).

[The Rust tests](../../tests/qed_chords.rs) compare with the canonical
keys of the general single-cycle slice. [The Python oracle](../../tests/qed_chord_oracle.py)
independently chooses the endpoint subset, pairs its first remaining
tip and permutes the other external names. It compares all words and
skeleton bits, runs the [reader](../../lean/ChordMain.lean) and tests
mutations of individual rows, lists and dimensions. The full run
includes all 45,360 six-photon two-chord rows. These tests exercise
the producer and the cross-language boundary. Theorems B–F concern
typed Lean values. Parsing, I/O, native execution, resource availability
and the Rust implementation remain outside the kernel proof.
