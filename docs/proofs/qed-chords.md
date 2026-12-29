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
> of $s$ to get $s^{j-i}v=v$ (`cancel`, `distinct`).
>
> **⟨2⟩2.** Among $v,sv,\ldots,s^Nv$ two entries coincide. Otherwise
> a list of $N+1$ distinct entries fits in $N$ places. By ⟨2⟩1 a
> positive return exists by step $N$. Choose the first one (`period`).

**⟨1⟩2. Every vertex reaches zero.** By ⟨1⟩1 a vertex with no smaller
successor iterate has a first return with all intermediate values
strictly larger. The graph reader reports it by `QEDGraph.loopAt_iff`
(`reports`). This applies to zero. A second such vertex would produce a
second list entry even if both lengths coincided. Sorting preserves
length, contrary to `Single.one`. Hence every positive vertex reaches a
smaller one. Induct on the vertex number (`smaller`, `to_zero`).

**⟨1⟩3. Each tour visits all vertices exactly once before returning**
(`Single.reaches`, `Single.tour_exact`).

> **⟨2⟩1.** By ⟨1⟩1 a step along a cycle of length $m$ can be undone
> by $m-1$ further forward steps. Induct on a path to undo the whole
> path (`reverse`). By ⟨1⟩2, go from any vertex to zero and from zero to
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
> (`lay_tour`, `Single.trace_eq`).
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
Its tree path contains every tree edge, by induction down from $n$
(`climbs`). Apply `QEDGraph.irreducible_iff` (`Circle.proper`).
The argument uses edge positions, so it covers the two parallel arrows
at $N=2$. At $N=1$ the tree has no edges.

**⟨1⟩7. QED.** Connectivity follows from ⟨1⟩3. Apply the classification
invariance `QEDGraph.classify_eq` along the image in ⟨1⟩4 to transfer
⟨1⟩5–6 to the input numbering (`Single.classification`).
