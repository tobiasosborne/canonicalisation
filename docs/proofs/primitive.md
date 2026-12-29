# Which completed graphs give primitive periods?

Work in massless scalar $\phi^4$ theory in four dimensions, with unit
propagator weights. Our [graph convention](../primitive.md) excludes
tadpoles. We retain parallel edge occurrences. Write $n$ for the number
of vertices, $e(S)$ for the number of internal edges of a vertex set,
and $b(S)$ for the number crossing between it and its complement.

The [Lean development](../../lean/Canon/Primitive.lean) starts at a raw
list of pairs of natural numbers. The [small Rust checker](../../src/primitive.rs)
uses the same mathematical test, independently of the
[direct generator](primitive-census.md).

## One deletion detects all subdivergences

**Given** a loopless quartic multigraph $G$ on $n\ge3$ vertices and an
arbitrary vertex $k$. Put $D=G-k$. The four incident propagators at $k$
become external legs and are excluded from subgraph edge counts.

**Claim.** The following conditions are equivalent.

1. Every cut with both sides of size at least two has width greater than four.
2. Every proper vertex subset $S$ of $D$ with $|S|\ge2$ satisfies
   $e(S)+2<2|S|$.
3. $D$ has $2(n-2)$ edges. For any at least two vertices $S$ of $D$ and
   any sublist $F$ of its edges supported there, if the vertex set or
   edge list is proper, then $|F|+2<2|S|$.
4. $D$ is connected, $|E(D)|=2h_1(D)$, and each nonempty proper edge
   subgraph $F$ satisfies $|F|>2h_1(F)$.

**Proof.**

> **⟨1⟩1.** Each edge has two ends. Counting all ends gives $2n$
> edges. Counting ends at $S$ gives
> $4|S|=2e(S)+b(S)$. In particular the width is even. Removing $k$
> loses exactly four edges because each incident edge has just one
> endpoint there. These are `handshake` and `delete_length` in Lean.
>
> **⟨1⟩2.** Every cut has a unique side avoiding $k$. That side has
> between two and $n-2$ vertices exactly in the nontrivial case. Its
> induced edges survive deletion and both sides have equal width.
> Substitute step 1 to obtain $b(S)>4$ iff $e(S)+2<2|S|$.
> This proves 1 iff 2, formalised as `primitive_iff_sparse`.
>
> **⟨1⟩3.** A sublist of edges supported on $S$ has length at most
> $e(S)$. For the whole remaining vertex set a proper edge sublist has
> length less than $2(n-2)$. Conversely take the list filtered for both
> endpoints in $S$. This proves 2 iff 3. See `primitive_iff_subgraphs`.
>
> **⟨1⟩4.** Condition 1 implies that every nonempty proper subset of
> the completion has boundary at least four. A singleton has boundary
> four by the absence of loops. For a partition $A,B$ of the remaining
> vertices into two nonempty parts, $b(A)+b(B)$ counts the four lost
> edges once and each surviving crossing twice. Thus at least two
> surviving edges cross. This proves connectivity even after loss of
> another edge, as formalised by `deletion_connected`.
>
> **⟨1⟩5.** By step 4, $h_1(D)=2(n-2)-(n-1)+1=n-2$. Apply 3 to each
> edge-bearing connected component of a nonempty proper edge subgraph.
> Such a component has $v\ge2$ vertices and $m$ edges and satisfies
> $m+2<2v$, equivalently $m>2(m-v+1)$. Sum over components.
> Isolated vertices change neither side. This gives 4.
>
> **⟨1⟩6.** Under 4, a subgraph as in 3 with all edges must contain
> all vertices by connectivity. For the empty edge set the inequality
> holds directly. Otherwise use $h_1(F)=|F|-|S|+c$ with $c\ge1$
> connected components, including isolated vertices. Rearrangement gives
> $|F|+2\le |F|+2c<2|S|$. This proves 3. QED.

Lean proves the statements through step 4. Steps 5 and 6 use the usual
graph cycle-rank formula. The equivalence with convergence of the
period uses [Schnetz, Definition and Theorem 2.1 and Theorem 2.7](https://arxiv.org/pdf/0801.2856).
No real analysis enters the checker.

**Corollaries.** For $n\ge4$, a pair joined by two or more edges
has width at most four, with at least two vertices outside. Thus all
accepted graphs in these orders are simple, ruling out $n=4$. For
$n=3$ each of the three pair multiplicities must be two by the degree
equations. This graph has no nontrivial cut. A disconnected loopless
quartic graph cannot pass because each component has at least two vertices.

## Exhaustion and rejection certificates

**Claim.** On the raw list, acceptance of a positive claim is equivalent
to validity and condition 3 at any specified root. For any valid graph
failing the test there exists a valid negative certificate. A valid
negative certificate disproves condition 3 at every root.

> **⟨1⟩1.** Check endpoints, distinct ends, total size, and every
> incidence count. In Lean this is `valid_iff`. The chosen Rust and
> command-line size cap is a separate resource restriction.
>
> **⟨1⟩2.** To represent a subset of the first $r+1$ vertices, encode
> the first $r$ using a number below $2^r$ and add $2^r$ exactly when
> the last vertex is selected. This sets just the new bit. Starting with
> the empty mask proves coverage by induction.
>
> **⟨1⟩3.** Run through masks below $2^{n-1}$. These sides omit the
> last vertex. Their complements have exactly the same widths. Test the
> width by summing the XOR of endpoint bits for every occurrence.
> Together with step 2 this proves `check_iff` and
> `check_iff_deletion`. Skipping mask zero in Rust is immaterial.
>
> **⟨1⟩4.** A negative certificate supplies a bounded mask of nontrivial
> size and its width. Recompute the claimed width on the caller's
> original edges and compare with four. A failing positive loop iteration
> supplies these data. See `reject_sound` and `reject_complete`. QED.

Time is $O(n2^n)$ for the exhaustive Rust check, with $O(n)$ storage.
Replaying a single bad cut is linear. Exponential verification is kept
out of the direct generator's inner loop.

## External legs and automorphisms

**Claim.** Unlabelled four-leg decompletions of a fixed completion
correspond to its vertex orbits.

> **⟨1⟩1.** Finishing a four-leg graph attaches each leg to the same
> fresh vertex, including repeated endpoints. Compact numbering after
> deletion followed by completion just moves the chosen vertex to last
> place, preserving the order of the others.
>
> **⟨1⟩2.** An isomorphism carrying one chosen root to another restricts
> to an isomorphism of decompletions with equal leg multiplicities.
> Conversely any such isomorphism extends by sending the deleted vertex
> to its counterpart, since those multiplicities specify every lost edge.
>
> **⟨1⟩3.** Thus generators of the full vertex group suffice. Saturating
> a set by their forward actions visits the orbit, since inverses of
> permutations on finite sets are positive powers. For the double
> triangle all vertices are in one orbit. QED.

The [sparse solver](sparse.md) supplies the generators. This use of
its completeness is separate from the proof of the primitive test.
For the [identities and quotient](primitive-moves.md) we store actual
vertex pushforwards, so checking each reported isomorphism only requires
a permutation test and edge multiset equality.


## The directed cut search

The [fast search proof](primitive-census.md) uses a residual orientation.
[PrimitiveFlow](../../lean/Canon/PrimitiveFlow.lean) isolates the following
argument on lists of directed edges.

> **⟨1⟩1.** Equal in- and out-degrees at each vertex imply equal total
> incoming and outgoing incidence counts on any side. Internal arcs
> cancel once from each count. Thus width is twice the incoming count
> (`balanced_width`).
>
> **⟨1⟩2.** Reversing a directed path changes the incoming count by
> the indicator of its starting point minus that of its end. Intermediate
> terms telescope even on a walk. Splitting the arc multiset as the
> path plus unused occurrences proves `augment_cut` for one augmentation.
>
> **⟨1⟩3.** If the sources lie outside and the sink inside, after two
> augmentations the incoming count has dropped by two. The initial
> width is at most four precisely when no residual arc enters the
> side (`two_paths`).
>
> **⟨1⟩4.** For any side closed against entry, a path ending inside
> must start inside, by induction back along the path. So no vertex
> reached from the sources can lie in a separating closed side
> (`maximal`). The unreachable set is itself closed by the definition
> of reachability. QED.

The assumptions about balance, arc reversal and reachability refer to
the directed edge lists. The bitwise producer, selection of sources,
and pruning in the orderly generator have analytic proofs and tests.
The exhaustive Lean decision does not require any of those assumptions.
