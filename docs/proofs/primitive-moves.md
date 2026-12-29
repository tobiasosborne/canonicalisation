# Checking period relations

We start with [completed primitive scalar graphs](primitive.md).
Denote the period of a completion $G$ by $P(G)$. Its independence
of the vertex sent to infinity is [Schnetz, Theorem 2.7](https://arxiv.org/pdf/0801.2856).
The arguments here verify the hypotheses of published integral identities.
The analytic inputs are named at each use.

The [local Rust operations](../../src/primitive/moves.rs) act on labelled
graphs. They carry neither period values nor graph names. A [link](../../src/primitive/quotient.rs)
also gives a permutation identifying the resulting graph with a target.
The [Lean proofs](../../lean/Canon/PrimitiveQuotient.lean) cover the stated
counting identities and the forest theorem below.

## Finding separations

**Claim.** For a given separator size, the search enumerates each unordered
partition into two nonempty interiors with no crossing edge once per separator.

> **⟨1⟩1.** Increasing tuples list exactly the subsets of the prescribed
> size. The successor increases the last coordinate having room for its
> suffix and fills the suffix with the least legal values. No intervening
> legal tuple exists.
>
> **⟨1⟩2.** On the remaining vertices, seed a bit at the least vertex
> and repeatedly add unseen neighbours. Each bit added has a path from
> the seed. At termination closure under adjacency contains every such
> path. Remove the component and repeat, partitioning the remainder.
>
> **⟨1⟩3.** A crossing-free division must keep each component intact.
> Conversely every union of components gives such a side. Choose the
> first component on the left and exclude the full set. The odd masks
> below the all-ones mask give exactly these choices. QED.

Replay checks disjointness, range, absence of crossings and incidence
of every cut vertex with both interiors. In particular a candidate with
an unused terminal cannot serve as a four-terminal witness.

## Products

**Claim.** A three-vertex separation gives a product after restoring a
triangle on each side.

> **⟨1⟩1.** In a simple quartic graph a component isolated by removing
> three vertices has at least two vertices. Its boundary therefore has
> at least six edges by primitiveness and parity. There are only twelve
> incidences available, so there are exactly two components, both using
> six incidences, and no edges between terminals. See `three_cut`.
>
> **⟨1⟩2.** Moving a terminal into an interior of boundary six changes
> the boundary to $10-2a$ where $a$ edges joined that interior to the
> terminal. The result still has at least two vertices on each side, so
> $a\le2$. The same argument applies to the opposite interior. As the
> two numbers sum to four both are two. See `three_terminal`.
>
> **⟨1⟩3.** Retain each interior with all its attachments and add the
> three missing edges. Every degree is now four. The checker verifies
> primitiveness of both smaller graphs independently. Identifying their
> three marked vertices and dropping both triangle edge sets recovers
> the original graph exactly.
>
> **⟨1⟩4.** By [Schnetz, Theorem 2.10](https://arxiv.org/pdf/0801.2856#page=14),
> $P(G)=P(G_1)P(G_2)$. In position space fixing the three terminals at
> $0,1,\infty$ separates the integration variables and the finite
> triangle propagator has unit length. The orders satisfy
> $n_1+n_2=n+3$, so $L_1+L_2=L+1$. QED.

This explains the first product. Two copies of $K_5$ give a five-loop
graph with $P=P(K_5)^2$. The three common vertices form an independent
set joined to all four others, and the latter form two disjoint edges.

## Twists, including edge transfers

**Given** a four-separation with terminals $a,b,c,d$. The two interiors
need not be connected separately. Keep every terminal-terminal edge on
the fixed side of the separation. Swap $a,b$ and $c,d$ on the other side.
Let $A,B,C,D$ be the resulting degrees at these terminals.

**Claim.** There is at most one possible net repair, and each accepted
twist preserves the period.

> **⟨1⟩1.** All interior degrees are unchanged and $A+B=C+D=8$.
> A transfer of $s$ edges from $ac$ to $bd$ and $t$ edges from $ad$ to
> $bc$ changes the degrees by $(-s-t,s+t,-s+t,s-t)$. Thus quarticity
> is equivalent to $2s=A+C-8$, $2t=A-C$. See `twist_balance`.
>
> **⟨1⟩2.** At these orders a completed primitive graph is simple.
> For a pair of opposite edges the difference between old and new
> multiplicities lies in $\{-1,0,1\}$. Test the doubled quantities
> directly. Reject an absent donor or a repeated recipient in the
> result. The pairs are disjoint as sets of edges.
>
> **⟨1⟩3.** The accepted operation is exactly the double transposition
> with permitted opposite-edge corrections in
> [Schnetz, Theorem 2.11](https://arxiv.org/pdf/0801.2856#page=15)
> and [Hu, Schnetz, Shaw and Yeats, Theorem 2.4](https://ems.press/content/serial-article-files/39444#page=17).
> The integral identity applies. Repeating the transposition reverses
> the required transfers by uniqueness.
>
> **⟨1⟩4.** Assigning a terminal-terminal edge to the moving side can
> only leave it fixed or place it on its opposite in one of these pairs.
> This is absorbed by the same net repair. Twisting the other side
> gives an isomorphic answer by a global double transposition. There
> are three pairings. A singleton interior is attached to all four
> terminals, so its twist fixes the graph. The producer skips it. QED.

**Independent twist replay.** The [Lean checker](../../lean/Canon/PrimitiveTwist.lean)
takes both graphs, the four terminals, the left interior mask and the
vertex map. It requires the map to be a permutation, checks primitiveness
of both endpoints, and verifies the separation on the source.

> **⟨1⟩1.** Perform just the double transposition and pushforward.
> Give $ac,bd$ a common key in the new numbering and likewise $ad,bc$
> with a different key. Each other unordered edge keeps a unique key.
>
> **⟨1⟩2.** Equality of key multisets is equivalent to pairing every
> transformed occurrence with a target occurrence of the same key.
> Forwards, choose a mate for the first occurrence by membership,
> permute it to the front, cancel it and induct on the tail. Backwards,
> add each matched pair and permute the target. This is `repairs_iff`.
>
> **⟨1⟩3.** By `allowed`, each changed occurrence makes one permitted
> exchange. Quarticity forces the same net transfers as the degree
> calculation. The complete statement on raw lists is `verify_iff`.
> This path does not trust the Rust repair calculation. QED.

## A sphere witness and two uses of planar duality

The [face checker](../../src/primitive/moves/dual.rs) is independent of
the method used to find the embedding. Vertices of a dual are indices
in the list of face cycles.

**Claim.** Accepted cycles describe a cellular embedding in the sphere.

> **⟨1⟩1.** Require the underlying simple graph to be connected. Each
> cyclic list is simple, of length at least three, and follows edges
> of that graph. Glue one polygon per cycle, identifying each pair
> of sides with the same unordered endpoints. Each edge occurs exactly
> twice, so edge interiors have disk neighbourhoods.
>
> **⟨1⟩2.** The link of a vertex has one vertex per incident edge
> and one link edge per incident polygon corner. Counting the two
> occurrences of every edge makes this a degree-two multigraph.
> Connectivity is tested by reachability among the neighbours in
> this link. Thus it is a single circle, including the two-edge
> case. No pinched vertices can remain.
>
> **⟨1⟩3.** We have a connected closed surface with Euler characteristic
> $V-E+F=2$. By the classification of closed surfaces this is a sphere.
> Joining the two incident faces once per edge constructs its dual. QED.

**Full Fourier.** Delete the specified vertex. The dual must have $n-1$
vertices. Restore a fresh vertex attached to exactly the trivalent dual
vertices and require quarticity. This verifies
[Schnetz, Theorem 2.13](https://arxiv.org/pdf/0801.2856#page=17).

**Fourier split.** Choose one separator vertex as infinity, leaving
terminals $0,1,z$. Require each piece to be connected after deletion,
including all three terminals, and to have had an attachment to infinity.
Try both interiors and every distribution of the finite terminal edges.
The ordinary search omits a singleton on the side to be dualised.

> **⟨1⟩1.** For the moving piece check $E-2t=2$, with $t$ interior
> vertices. Count its assigned terminal edges. Only now add a triangle
> on the three terminals. Requiring that triangle as a face exhibits an
> externally planar embedding. Euler gives $t+4$ faces including the
> outer face, as in `split_order`.
>
> **⟨1⟩2.** If the triangle duplicates an assigned edge, work with the
> simplified map. The added copy can be drawn right beside its mate
> in the triangle face. This inserts one digon and leaves the outer
> triangle as a face. Its dual attaches the digon vertex to the previous
> interior face. The checker performs exactly this expansion.
>
> **⟨1⟩3.** Remove the dual star of the outer triangle. The face across
> the edge opposite terminal $i$ receives label $i$, using the digon
> when present. Require distinct labels. The remaining $t$ faces take
> the available interior labels. Glue along equal terminal labels with
> the unchanged piece, retaining its terminal edges.
>
> **⟨1⟩4.** These are the hypotheses and labelled gluing of
> [Hu et al., Definition 2.6 and Theorems 2.7–2.8](https://ems.press/content/serial-article-files/39444#page=18).
> Under the graphical-function identity the moving side has the same
> three-point function. Inserting that function into the original
> integral preserves the period. QED.

**Finding faces.** The producer looks for triangles and induced
quadrilaterals whose removal leaves a connected graph. In a simple
3-connected plane graph these are the short facial cycles, by the
peripheral-cycle characterisation of faces. A terminal triangle plus
a split side is the construction discussed in Hu et al., Remark 2.10.
A single further face can be reconstructed by taking the symmetric
difference of the short face boundaries. Every edge occurs twice in
the full list. The checker always tests the resulting map. This search
makes no promise to find arbitrary embeddings of graphs of lower
connectivity or all identities with weighted intermediates.

## Chains going outside quartic graphs

**Claim.** Iterating either duality with the single-exception inversion
preserves the period whenever a chain returns to a primitive completion.

> **⟨1⟩1.** Suppose a transformed decompletion has $n-1$ vertices,
> $2(n-2)$ edges, one vertex $w$ of degree $d>4$ and all others of
> degree three or four. Degree summation gives exactly $d$ trivalent
> vertices (`inversion_count`). Add a new vertex on them and delete
> $w$. Reusing its label changes no incidence. This replaces $d$ edges
> by $d$ edges. Require a simple finite edge list throughout.
>
> **⟨1⟩2.** The position-space inversion in
> [Schnetz, Remark 2.14](https://arxiv.org/pdf/0801.2856#page=18)
> exchanges $w$ and infinity. Equivalently, each vertex of finite
> degree $k$ has weight $4-k$ to infinity. The exceptional negative
> weight lies between the two exchanged vertices and never becomes
> a finite edge. All finite weights therefore remain positive after
> this change of variables.
>
> **⟨1⟩3.** On another split use the support of those nonzero infinity
> weights to test the separation. All finite edges are still unit
> edges. Apply the same $E-2t=2$ and external planarity checks. The
> three-point integral converges for almost all fixed external positions
> by positivity and convergence of the surrounding period. Thus the
> graphical-function theorem applies at this stage too. See also
> Hu et al., Remark 2.10(4), and
> [Balduf, §3.1](https://arxiv.org/pdf/2305.13506#page=21).
>
> **⟨1⟩4.** Induction over the supplied sequence of sphere witnesses
> proves the conditional identity. The final unweighted completion must
> pass the primitive test, directly or via an explicit permutation onto a
> previously checked completion. QED.

The search separates full-dual chains from split chains. It stops a
full-dual branch on repetition or after 64 maps. A split search keeps
at most 1,000 distinct inverted finite graphs per original input using
the sparse labelling, with infinity isolated. Isomorphic open graphs
give the same possibilities up to transport because the weights to
infinity are recovered from degrees. The bounds restrict discovery.
Replay checks the actual sequence without relying on search order,
cache keys or these resource bounds.

## What equality in the output means

**Given** a list of primitive completions with no duplicate isomorphism
classes. Check every local witness. A transport is a permutation of all
vertices and must carry every resulting edge occurrence onto the target
multiset. The producer uses the sparse solver for lookup, rejects a
missing target, and keeps one witness per operation kind and ordered pair.

**Claim.** With these hypotheses the returned irreducible representatives
are exactly the classes under the supplied links. Every product word
represents the associated period as a formal commutative product.

> **⟨1⟩1.** Scan input rows in order. From each unvisited row, traverse
> all links in either direction, assigning that root and recording a
> parent link to the discovering row. A discovered row has a path to
> the root. When the worklist is empty, the discovered set is closed
> under every adjacent link. It therefore contains every reachable row.
>
> **⟨1⟩2.** Verification requires that each representative be at most
> its row number and each link have equal representatives at its ends.
> A root represents itself. For every other row, a supplied incident
> link goes to a row of smaller natural depth. Induction on depth
> gives a path to the common representative. Conversely, induction
> on the generated equivalence proves a constant representative along
> every path. These are `to_rep`, `same_rep`, `forest_exact` and
> `least_rep`. The least representative is forced by the inequalities
> on all members, independently of traversal order.
>
> **⟨1⟩3.** Substitute product equations in increasing graph order.
> Both factors have smaller order. Concatenate their words and sort,
> retaining multiplicities. Every alternative cut is checked for the
> same resulting word. A discrepancy fails the computation. A link from
> an irreducible to a product would also fail. By induction the words
> are invariant under all supplied equations. Each row reduces to its
> word, so equality of words is also sufficient for equality in the
> commutative presentation generated by these equations. QED.

[The product proof](../../lean/Canon/PrimitiveProducts.lean) formalises
step 3. Its `Equal` relation permits permutation, an individual link,
factorisation, multiplication of equations, symmetry and transitivity.
Every rule must preserve the proposed multiset after substituting words
for the generators. Induction on `Equal` therefore proves invariance,
including arbitrary uses of equations backwards. Conversely a designated
rule per reducible row must decrease rank in both children. Induction on
rank proves that each row reduces to its claimed factors, using the
forest at the base. This gives both directions of `exact_words`, with
no assumption of confluence.

The forest theorem verifies the equivalence relation of the supplied
pairs. It cannot certify which analytic moves generated them, or detect
an omitted move from those pairs alone. The Rust witness checks, the
independent census comparisons, and the published analytic identities
each have a separate role. Different words do not imply different
numerical values.
