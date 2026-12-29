# Census of completed primitive graphs

[Guide, tables and commands](../primitive-census.md) ·
[Rust entry point](../../src/primitive/census.rs)

**Assume** a finite multigraph $G$ on the vertices $V=\{0,\dots,n-1\}$, $n\ge3$,
without loops, in which every vertex has degree four. For $S\subseteq V$ let
$e(S)$ be the number of edges inside $S$ and $\partial S$ the number of edges
with one end in $S$, both with multiplicity. Call $S$ *thin* if

$$
|S|\ge2,\qquad |V\setminus S|\ge2,\qquad \partial S\le4 .
$$

$G$ is *completed primitive* if it has no thin set. An automorphism is a
permutation of $V$ that preserves the multiplicity of every pair.

**Prove**

* **A** For $n=3$ the only completed primitive graph is the double triangle. There is
  none for $n=4$. For $n\ge5$ they are simple and connected.
* **B** `cut` returns a thin set or, if there is none, `None`.
* **C** `label` returns a numbering with the greatest upper triangle. This
  matrix is the same for isomorphic graphs. The number of such numberings is
  $|\mathrm{Aut}\,G|$, and the search finds the vertex orbits.
* **D** The generator visits every connected simple quartic graph once up to
  isomorphism, in this numbering and with the correct group order. The parts of
  the search tree are a partition of the graphs.
* **E** `triple` returns three separating vertices if and only if there are any.
* **M** Zero-dimensional field theory determines the number of completed primitive
  graphs on $n$ labelled vertices.

| Part | Status |
|---|---|
| A to E | Paper proof here, with tests of the implementation |
| M | Paper proof here, with exact rational arithmetic in a separate Python program |
| Correspondence of the Rust code with A to E | Tests only |
| Published tables and data sets | Comparisons for the stated sizes, not proofs |

No claim in this file is a Lean theorem. The definition of completed primitive
graphs and the identity in ⟨1⟩1 also occur in
[Canon.Primitive](../../lean/Canon/Primitive.lean).

## A. Shape

**⟨1⟩1.** $\partial S=4|S|-2e(S)$. In particular $\partial S$ is even.

> Sum the degrees in $S$. An edge inside $S$ counts twice. QED.

**⟨1⟩2.** For $n\ge4$ a completed primitive graph is simple.

> If $u,v$ are joined twice, then ⟨1⟩1 gives $\partial\{u,v\}\le8-4$. The set
> $\{u,v\}$ is thin because $n\ge4$. QED.

**⟨1⟩3.** A is true.

> **⟨2⟩1.** A vertex of a simple quartic graph has four neighbours, so $n\ge5$. By
> ⟨1⟩2 there is no completed primitive graph with $n=4$.
>
> **⟨2⟩2.** For $n=3$ let $a,b,c$ be the multiplicities. From $a+b=b+c=c+a=4$ all
> of them are 2. No set satisfies both $|S|\ge2$ and $|V\setminus S|\ge2$.
>
> **⟨2⟩3.** For $n\ge5$ let $S$ be a component. It contains a vertex and its four
> neighbours. If $S\ne V$, the same holds for $V\setminus S$, and $\partial S=0$
> makes $S$ thin. QED.

## B. Small cuts

From here on $G$ is simple and connected and $n\ge5$. `small_cut` treats the
other cases by A. Let $b\in\{2,4\}$ and call $S$ *$b$-thin* if it is thin and
$\partial S\le b$. The program works with $b/2$ units of flow.

**⟨1⟩4.** A thin set has at least four vertices.

> By ⟨1⟩1, $2|S|-2\le e(S)\le|S|(|S|-1)/2$, hence $(|S|-1)(|S|-4)\ge0$. QED.

**⟨1⟩5. Absorption.** Let $T$ be $b$-thin and $X\cap T=\varnothing$. If $t\in T$
has two neighbours in $X$, then $T\setminus\{t\}$ is $b$-thin.

> Let $k$ be the number of neighbours of $t$ in $T$. Then $k\le2$, and
>
> $$
> \partial(T\setminus\{t\})=\partial T-(4-k)+k\le\partial T .
> $$
>
> By ⟨1⟩4 at least three vertices remain. The other side only grows. QED.

**⟨1⟩6. Orientation.** `orient` directs every edge such that two arcs enter and two
leave each vertex. Then exactly $\partial S/2$ arcs enter every set $S$.

> **⟨2⟩1.** Each trail starts at a vertex with unused edges and continues until no
> unused edge is available. All degrees of unused edges are even at its start, so it
> can stop only where it started. The rest again has even degrees.
>
> **⟨2⟩2.** A closed trail enters each vertex as often as it leaves it. The total
> degree is four. The difference of arcs entering and leaving $S$ is the sum of the
> differences at its vertices, which is zero. QED.

**⟨1⟩7. Flow.** Let $|X|\ge2$ and $t\notin X$. `separate` returns a $b$-thin set
that contains $t$ and avoids $X$, or `None` if there is none.

> **⟨2⟩1.** Send units from $X$ to $t$ along residual paths, with one unit per
> arc. Let $R$ be the set that is reachable from $X$ in the residual graph when
> $t$ is out of reach. By the theorem of Ford and Fulkerson, the number $f$ of units
> equals the number of arcs that enter $V\setminus R$. No set that contains $t$ and
> avoids $X$ is entered by fewer. If one is entered by $f$ arcs, no residual path
> enters it, so it lies in $V\setminus R$.
>
> **⟨2⟩2.** Let $b=4$. If only $f\le1$ units arrive, $V\setminus R\ne\{t\}$ because
> two arcs enter $t$. If two units arrive, both arcs into $t$ are used and $t$ is out
> of reach. By ⟨2⟩1 and ⟨1⟩6, the sets sought are the sets entered by at most two
> arcs, apart from $\{t\}$. There is one if and only if $V\setminus R\ne\{t\}$, and
> then $V\setminus R$ is one.
>
> **⟨2⟩3.** Let $b=2$. One unit always arrives since $G$ is connected and no set is
> entered by zero arcs unless $\partial=0$. If a second unit arrives, no set is
> entered by at most one arc. Otherwise $V\setminus R$ is such a set, and it is not
> $\{t\}$. QED.

**⟨1⟩8. Growth.** Suppose $|X|\ge2$. `avoiding` returns a $b$-thin set, or `None` only
if no $b$-thin set avoids $X$.

> **⟨2⟩1. Invariant.** If a $b$-thin set avoids the original $X$, then one avoids the
> present set. Adding a vertex with two neighbours preserves this by ⟨1⟩5. If a flow to
> $t$ finds nothing, then no $b$-thin set that avoids $X$ contains $t$ by ⟨1⟩7, so
> adding $t$ preserves it too.
>
> **⟨2⟩2.** The masks `one` and `two` contain the vertices with at least one and two
> neighbours among the vertices already processed. Each vertex of $X$ is processed
> before the next flow. The target exists by connectedness.
>
> **⟨2⟩3.** $X$ grows at each step. When at most three vertices are left, none of the
> sets that avoid $X$ is thin by ⟨1⟩4. Every returned set comes from a flow and is
> $b$-thin by ⟨1⟩7. QED.

**⟨1⟩9.** B is true.

> **⟨2⟩1.** Let $S$ be $b$-thin. So is $V\setminus S$. If $a,b',c$ are joined to
> each other, one of the two sides contains two of them, say $a$ and $b'$. The other side
> avoids $\{a,b'\}$, and $c$ has two neighbours there. By ⟨1⟩5 a $b$-thin set avoids the
> triangle. One call of `avoiding` decides.
>
> **⟨2⟩2.** Without triangles, let $S$ be the side that contains the vertex $0$. If $S$
> contained no neighbour of $0$, then $\partial(S\setminus\{0\})=\partial S-4\le0$, and
> $G$ would be disconnected. So $V\setminus S$ avoids $\{0,v\}$ for one of the four
> neighbours $v$. The program tries all four.
>
> **⟨2⟩3.** Every set returned is $b$-thin by ⟨1⟩8. QED.

Absorption needs a constant number of word operations per vertex. Each flow uses at
most three searches. Altogether the filter needs $O(n^2)$ word operations, and
$O(n)$ if the growth never stops.

For the `Tally` columns, a graph without 2-thin sets has no cut by two edges. A cut
vertex $v$ divides the others into two sets without edges between them. Each of them
receives an even number of edges from $v$ by ⟨1⟩1, hence two. So only graphs with a cut
by two edges need the direct test for cut vertices.

## C. Numberings

A numbering $p$ lists the vertices as $p_0,\dots,p_{n-1}$. Its *row* $i$ is the word
of adjacencies of $p_i$ with $p_{i+1},\dots,p_{n-1}$. Compare the upper triangles row
by row and lexicographically, where an edge precedes a gap, and take the greatest.
This is the order of [the multigraph atlas](quartic.md) on simple graphs.

A node of the search consists of a prefix $q=(p_0,\dots,p_{d-1})$ and an ordered
partition of the other vertices. For $d=0$ there is a single cell. To place $v$ from
the first cell, remove it and divide each cell into the neighbours of $v$, followed by
the others. Drop empty cells. The *counts* are the numbers of neighbours of $v$ in the
cells before the division, in order.

**⟨1⟩10. Cells.** Suppose each $p_i$ with $i<d$ came from the first cell at that time.
Among the numberings that begin with $q$, those with the greatest rows $0,\dots,d-1$
are exactly those that list the cells in order.

> Induct on $d$. By hypothesis the numberings with the greatest first $d-1$ rows list the
> cells of the previous node in order, with $p_{d-1}$ in the first. Inside each cell the
> order is free. Row $d-1$ is greatest exactly if the neighbours of $p_{d-1}$ precede
> the others in each cell. QED.

**⟨1⟩11. Counts.** Let two nodes of depth $d$, perhaps in different graphs, have the same
greatest rows so far. Then their cells have the same sizes in the same order. The
greatest rows $d$ compare like the lexicographic order of the counts.

> The sizes at depth $d+1$ follow from those at depth $d$ and the counts. The counts
> can be read off the row. At the first cell with different counts the two rows have
> the same prefix. In the positions of this cell a row has as many leading edges as the
> count says. The greater count is first to have an edge where the other has a gap. QED.

**⟨1⟩12. A greatest numbering has $p_d$ in the first cell for every $d$.**

> By ⟨1⟩10 it lists the cells in order at every depth. QED.

**⟨1⟩13.** `search` finds the greatest matrix and all numberings that attain it.

> **⟨2⟩1.** It visits the tree in which each child places one vertex of the first cell. It
> keeps the first `known` rows of the best numbering. A child with a smaller row cannot
> contain a greatest numbering by ⟨1⟩11. A greater row replaces the old one, forgets all
> later rows and the earlier leaves. The rows beyond `known` are taken from the first
> node that reaches them.
>
> **⟨2⟩2.** At every time the kept rows are those of a visited node, and no visited node has
> greater ones. At the end every branch was followed or excluded, so ⟨1⟩12 gives the
> claim. The counted leaves are those since the last replacement. QED.

**⟨1⟩14.** C is true.

> **⟨2⟩1.** An isomorphism carries the numberings of one graph to those of the other and
> preserves their matrices. So the greatest matrix depends only on the class.
>
> **⟨2⟩2.** For two numberings $p,q$ with the same matrix, $p_i\mapsto q_i$ is an
> automorphism, and an automorphism that fixes $p$ is trivial. Hence there are
> $|\mathrm{Aut}\,G|$ greatest numberings.
>
> **⟨2⟩3.** `leaf` joins $p_i$ with $q_i$, where $p$ is the first greatest numbering. By
> ⟨2⟩2 these pairs run over all automorphisms, so the joined sets are the orbits. A
> replacement clears all links. QED.

Deleting a vertex and keeping its four edges as legs gives a decompletion. An
isomorphism of decompletions with unlabelled legs extends to the completions. Thus
decompletions correspond to orbits of vertices. The separate treatment of $n=3$ returns
one orbit and order $3!$.

## D. Orderly generation

The generator chooses the rows of the identity numbering in order. After row $k$ all
edges with an end in $\{0,\dots,k\}$ are fixed. Call these vertices *complete*. A
*competitor* of depth $d$ is a node $q=(q_0,\dots,q_{d-1})$ of the tree in C that
differs from $(0,\dots,d-1)$ and has the same rows. Its next vertex $v$ is any
member of its first cell.

**⟨1⟩15. The chosen rows.** `choose` proposes every row $k$ that can occur in a greatest
numbering exactly once.

> The set of new neighbours is chosen in ascending order, so no set occurs twice. By
> ⟨1⟩10 the neighbours in each cell must be its first vertices. This is the condition that
> each new neighbour is the first vertex of its cell or follows another new neighbour.
> Vertices of one cell have the same earlier neighbours, hence the same number of
> missing edges, so the test for free ends does not interfere. QED.

**⟨1⟩16. Rejections before completion.** No rejected prefix extends to the greatest
numbering of a connected simple quartic graph.

> **⟨2⟩1.** `row` rejects if $k>0$ has no neighbour among the earlier vertices. A cell of
> vertices that see an earlier vertex precedes all cells that see none. Then no vertex
> from $k$ on sees any earlier one, and the graph is disconnected.
>
> **⟨2⟩2.** `realisable` rejects if at most eight vertices are open and their missing
> degrees do not belong to a simple graph, by the theorem of Erdős and Gallai. Its index
> $\sum_{v>k}16^{r_v-1}$, over the missing degrees $r_v\ge1$, is updated by integer
> arithmetic. It has the four counts as digits whenever they are at most eight.
>
> **⟨2⟩3.** `crowded` rejects if some edge $uv$ lies in more triangles than the edge from 0
> to 1. More edges cannot remove a triangle. A numbering that begins with $u,v$ has the same
> row 0 and a greater row 1, since the first count of row 1 is the number of these
> triangles.
>
> **⟨2⟩4.** A competitor whose vertices are complete has a greater row than row $d\le k$.
> Both rows are final. The identity is not greatest in any extension. QED.

**⟨1⟩17. Sleepers.** Suppose no rejection occurs through row $k\ge1$. Consider all nodes of
depth at least two whose vertices are complete and whose rows agree with the identity, together
with an incomplete vertex $v$ of their first cell. Except for the identity prefix with $v=k+1$,
the lists `waiting[v]` contain each such pair exactly once.

> **⟨2⟩1.** Follow a competitor from depth two on. Its first two rows equal those of the
> identity exactly if $q_0q_1$ is an edge in as many triangles as the edge from 0 to 1,
> because the counts of row 1 are this number $t$ and $3-t$. All vertices tie in row 0. `start` makes such a node when
> the later of the two vertices becomes complete. Both directions are included. The pair
> $(0,1)$ is the identity.
>
> **⟨2⟩2.** `siblings` adds the nodes that agree with the identity up to some depth $\ge2$
> and then differ. At the end of row $k$ this concerns the first cell at depth $k+1$, from
> which $k+1$ is removed.
>
> **⟨2⟩3.** `follow` compares every complete choice and puts every incomplete one to sleep.
> When $v$ becomes complete, `wake` resumes the nodes that wait for it. Each node has one
> parent, and the last of its vertices to become complete is determined. So each pair is
> added once and compared once.
>
> **⟨2⟩4.** On backtracking, the list heads are restored and the store is truncated to its
> length before row $k$. Sleepers of a subtree are never changed, only appended. QED.

**⟨1⟩18. The last vertices.** Let the last $m\le5$ vertices be open. `finish` tries every
graph on them with the missing degrees once. `greatest` accepts exactly those whose identity
numbering is greatest and whose graph is connected.

> **⟨2⟩1.** `Tail` contains all $2^{m(m-1)/2}$ graphs, sorted by degrees.
>
> **⟨2⟩2.** A vertex without an earlier neighbour is rejected. Any connected graph passes in
> its greatest numbering by ⟨1⟩16⟨2⟩1, and a graph that passes is connected by induction on the
> vertices. The triangle test is the one in ⟨1⟩16⟨2⟩3. `settle` tests whether each row is the
> greatest for its vertex: the new cells must be increasing intervals, which is the condition
> in ⟨1⟩15.
>
> **⟨2⟩3.** All vertices are now complete. By ⟨1⟩17 the lists, the new tight edges and the
> siblings of the identity cover every competitor. No comparison sleeps. If none has a
> greater row, then no numbering is greater by ⟨1⟩12.
>
> **⟨2⟩4.** `ties` counts the competitors of depth $n$. With the identity there are
> $|\mathrm{Aut}\,G|$ by ⟨1⟩14. QED.

**⟨1⟩19.** D is true.

> **⟨2⟩1. Existence.** Take a connected simple quartic graph in its greatest numbering. By
> ⟨1⟩15 its rows are proposed, by ⟨1⟩16 not rejected, and by ⟨1⟩18 it is accepted.
>
> **⟨2⟩2. Uniqueness.** Accepted matrices are greatest, so isomorphic ones are equal by
> ⟨1⟩14. Each matrix has one path in the search tree.
>
> **⟨2⟩3. Parts.** The order of the search is deterministic and does not depend on the part
> above the row at which the nodes are numbered. A part takes the numbers with a given
> remainder. Below this row the parts share nothing.
>
> **⟨2⟩4. Termination.** There are finitely many rows and each search deepens. QED.

With B, `visit` calls back once for each completed primitive graph on $n\ge5$ vertices,
and by A once for $n=3$ and never for $n=4$. The program needs $O(n)$ memory for the
graph and stores the sleeping nodes of one path of the search. There is no table of
earlier graphs.

## E. Separation by three vertices

**⟨1⟩20.** If `joined` returns true for a connected simple quartic graph, no three vertices
separate it.

> Suppose that $C$ separates $A$ from $B$, with $|C|=3$ and $A,B$ nonempty. Both sets have at
> least two vertices, since a vertex of $A$ has four neighbours in $A\cup C$.
>
> **⟨2⟩1.** `fan(v, ends, blocked)` returns true only if it has found paths from $v$ to
> different vertices of `ends`, one through each neighbour of $v$ that is not blocked. They
> are disjoint except in $v$ and avoid the blocked vertices.
>
> **⟨2⟩2.** Let $0\in A$. Then `near` never meets $B$. At first it consists of the neighbours
> of 0. To add $v\in B$ there must be four paths from $v$ to `near`, disjoint except in $v$.
> Each of them meets $C$ in a vertex of its own. But $|C|=3$. The loop ends only when `near`
> contains all vertices except 0. This contradicts $B\ne\varnothing$.
>
> **⟨2⟩3.** Let $0\in C$ and suppose at most one neighbour of 0 lies in $A$. Then `near` never
> gains a vertex of $A$. The four paths from $v\in A$ to `near` avoid 0. At most two of them
> meet $C$, and the others end in different members of `near` in $A$, of which there is at
> most one. Again the loop cannot end, because $|A|\ge2$. The same holds for $B$.
>
> **⟨2⟩4.** Otherwise 0 has two neighbours in $A$ and two in $B$. Among its first three
> neighbours $a,b,c$, the vertex $a$ is separated from $b$ or $c$, say $b$. They are not
> adjacent. The neighbours of $a$ lie in $A\cup C$. So any path from $b$ to one of them that
> avoids 0 meets $C\setminus\{0\}$, which has two vertices. The three neighbours of $b$ other than
> 0 cannot start three disjoint paths, and one of the first calls of `fan` returns false. QED.

**⟨1⟩21.** E is true.

> If `joined` returns false, the program tries all triples, which is the definition.
> Otherwise use ⟨1⟩20. QED.

A completed primitive graph with such a triple is a product of two smaller ones on
triangles. This is Theorem 2.10 of Schnetz,
[Quantum periods](https://arxiv.org/abs/0801.2856). The census only decides whether such a
triple exists.

## M. Sum of symmetry factors

For each of the *diagrams* below give a graph with labelled external ends the weight
$1/|\mathrm{Aut}|$, where automorphisms permute vertices and half-edges and fix the external
ends. All series are formal in $g$, which counts quartic vertices.

**⟨1⟩22. Moments.** The diagrams with $k$ external ends sum to

$$
M_k=\sum_{m\ge0}\frac{(4m+k-1)!!}{24^m\,m!}\,g^m .
$$

> Count the matchings of $4m+k$ half-edges by orbits of the group of order $24^mm!$. QED.

Dividing by $M_0$ removes components without external ends. Let $D=M_2/M_0$ and
$C=M_4/M_0-3D^2$. The latter sums over connected diagrams with four ends.

Joining the four ends to a new vertex $r$ gives a connected quartic multigraph with labelled
edges at $r$. By ⟨1⟩1 all its cuts are even.

For two sets $S,T$ that avoid $r$, recall that

$$
\partial(S\cap T)+\partial(S\cup T)\le\partial S+\partial T,\qquad
\partial(S\setminus T)+\partial(T\setminus S)\le\partial S+\partial T-2\,e(S\cap T,\,V\setminus(S\cup T)),
$$

where $e(\cdot,\cdot)$ counts the edges between two sets. Both follow by counting each kind of
edge.

**⟨1⟩23. Lines.** Let $h(x)$ be the sum over such graphs without a cut by two edges, where $x$
counts the vertices other than $r$. Then $C/D^2=h(gD^2)$.

> **⟨2⟩1.** Consider the maximal sets $T\not\ni r$ with $\partial T=2$. Two of them that
> intersect would have a union with boundary at most 2, by the first inequality and because
> the intersection has boundary at least 2. If two disjoint ones were joined by an edge, their
> union would have boundary at most $2+2-2$. Both contradict maximality. So these sets are
> disjoint and have no edges between them.
>
> **⟨2⟩2.** Replace each such set and its two edges by a single edge. The diagram is
> connected without $r$, so the two edges do not both end at $r$. If both ended at another
> vertex $v$, then $T\cup\{v\}$ would have boundary 2. So no loop arises. A cut by two edges in
> the result would give a set with boundary 2 that contains a vertex outside all the maximal
> sets. So there is none.
>
> **⟨2⟩3.** Each set with its two edges is a connected diagram with two ends. Conversely,
> insert such a diagram, or the bare line, into every edge of a graph without a cut by two
> edges. The original sets are then the maximal ones. The decomposition is canonical, so the
> weights multiply. With $m$ vertices other than $r$ there are $2m+2$ edges. Thus
> $C=\sum_m h_m\,g^mD^{2m+2}$. QED.

Let $x=gD^2$ and $u=h(x)$. In the program these are `bare` and `dressed`.

**⟨1⟩24. Vertices.** Let $P(u)=\sum_Q\frac{24n}{|\mathrm{Aut}\,Q|}\,u^{n-1}$ with $Q$ running
over the completed primitive graphs on $n\ge5$ vertices. Then

$$
u=x+3\,\frac{u^2/2}{1+u/2}+P(u).
$$

> Let $G$ be a graph counted in $h$ and $W=V\setminus\{r\}$. Every nonempty set that avoids
> $r$ has boundary at least 4. Let $\mathcal T$ consist of the nonempty $T\subsetneq W$ with
> $\partial T=4$. It contains the single vertices if $|W|\ge2$, as loops would give
> boundary 2.
>
> **⟨2⟩1. Chains.** Call $G$ a chain if $W=S\sqcup S'$ with $S,S'\in\mathcal T$. Since
> $\partial W=4$, two edges join $S$ and $S'$, and each has two of the four edges at $r$. The
> *channel* is this division of the labelled ends into pairs.
>
> **⟨2⟩2.** If $G$ is not a chain, the maximal members of $\mathcal T$ are disjoint and at least
> three in number, or $|W|=1$. Let two of them, $T$ and $T'$, intersect. By the first
> inequality $\partial(T\cup T')=4$, so $T\cup T'=W$ by maximality. By the second one
> $T'\setminus T=W\setminus T$ has boundary 4, and $G$ is a chain. If they are disjoint with
> union $W$, it is one by definition.
>
> **⟨2⟩3. The channel is unique.** Let $S$ and $S'$ belong to two channels. The sets
> $S\cap S'$, $S\setminus S'$, $S'\setminus S$ and $W\setminus(S\cup S')$ each receive one edge
> from $r$. So each has at least three edges to the other three, and at least six edges run
> between them. But each of these leaves $S$ or $S'$ inside $W$, and only two edges leave either.
>
> **⟨2⟩4. Sum of the chains.** Fix a channel. Let $S,S'$ be two members of $\mathcal T$ with the
> same two edges at $r$ and nonempty differences. The second inequality gives
> $\partial(S\setminus S')+\partial(S'\setminus S)\le8-4$, a contradiction. So the members with
> this pair of ends are nested, $S_1\subset\dots\subset S_{k-1}$. Put $S_0=\varnothing$ and
> $S_k=W$. The second inequality for $S_{i-1}\subset S_i$, or a direct count, gives
> $\partial(S_i\setminus S_{i-1})\le4$. Equality holds, so the two other edges of $S_{i-1}$ end
> in $S_i\setminus S_{i-1}$. A chain is thus a sequence of $k\ge2$ links joined by pairs of
> edges. The links are the graphs that are not chains in this channel. The two edges of a joint
> can be exchanged. Let $I$ be the sum of the links. Then
> $u=\sum_{k\ge1}I^k/2^{k-1}=I/(1-I/2)$, so $I=u/(1+u/2)$, and the chains contribute
> $u-I=\frac{u^2/2}{1+u/2}$. There are three channels, disjoint by ⟨2⟩3.
>
> **⟨2⟩5. Contraction.** Suppose that $G$ is not a chain. If $|W|=1$, four edges join two
> vertices, with labelled ends and weight 1. This is the term $x$. Otherwise contract the maximal
> members of $\mathcal T$ to single vertices, by ⟨2⟩2. The quotient $Q$ is quartic, without
> loops, on at least four vertices. A thin set of $Q$ or its complement avoids $r$. It would
> give a member of $\mathcal T$ that is larger than a maximal one. So $Q$ is completed primitive.
> By A it is simple with $n\ge5$.
>
> **⟨2⟩6. Insertion.** Conversely replace each vertex of $Q$ except $r$ by a graph counted in
> $u$, without its root. Call the inserted sets $T_i$. Let $Z\ne\varnothing$ avoid $r$ and
> suppose that it contains a part of $T_i$ but not all. Then $\partial(Z\cap T_i)\ge4$ and
> therefore $\partial(Z\cup T_i)\le\partial Z$.
>
> > **⟨3⟩1.** If $\partial Z\le2$, this replaces $Z$ by a union of sets $T_i$ with boundary at
> > most 2. There is none in $Q$. So the result is counted in $h$.
> >
> > **⟨3⟩2.** Let $Z\in\mathcal T$ not lie in a single $T_i$. Add sets $T_i$ until at most one,
> > $T_j$, is divided. If none is, $Q$ has a thin set. Otherwise consider $Z'\supseteq Z$ with
> > $\partial Z'\le4$. If $Z'\cup T_j\ne W$, then $Q$ has a thin set. If $Z'\cup T_j=W$, then
> > $W\setminus T_j$ consists of $n-2$ of the inserted sets and has boundary at least 6. The second
> > inequality gives $\partial(T_j\setminus Z')\le2$, a contradiction.
> >
> > **⟨3⟩3.** So the maximal members of $\mathcal T$ are the sets $T_i$. Two of them do not cover
> > $W$, and the result is not a chain.
>
> **⟨2⟩7.** Contraction and insertion are inverse to each other, and the weights multiply. The sum
> over $r$ and the $4!$ labellings of its edges is $24n/|\mathrm{Aut}\,Q|$, by counting orbits. $Q$
> is simple, so its automorphisms are determined by the vertices. This gives $P(u)$. QED.

**⟨1⟩25.** M is true: for $n\ge5$, the number of completed primitive graphs on $n$ labelled
vertices is $\frac{n!}{24n}\,[u^{n-1}]P(u)$.

> A class contains $n!/|\mathrm{Aut}\,Q|$ labelled graphs. The series $u=x+O(x^2)$ is
> invertible, so ⟨1⟩24 determines $P$. All steps are rational arithmetic with truncated
> series. QED.

## Trust boundaries

* The correspondence between the Rust program and A to E is tested, not proved. The tests
  compare it with all labelled graphs through nine vertices, with the multigraph atlas
  through twelve, and with random cuts and triples from the definition.
* M is independent of the generator, the labels and the filter. It detects a missing or
  repeated graph and a wrong group order unless errors cancel in the sum. It does not
  identify the graph concerned.
* Equality of a count with a published table compares two programs. Balduf generated the
  graphs with `geng` from nauty. The programs share no code. The comparison with the
  published data sets is stronger, since each graph, group order and orbit count agrees.
* All integers have fixed width. Counts are 64-bit, sums of labelled graphs 128-bit. The
  package enables overflow checks in release builds.
* The digests of the downloaded files identify the data used. They say nothing about
  the authors' claim of completeness, which the comparison confirms.
