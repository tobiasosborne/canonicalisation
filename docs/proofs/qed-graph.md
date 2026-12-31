# Canonical QED diagrams

[Rust](../../src/qed/graph.rs) · [Tests](../../tests/qed_graph.rs) ·
Lean [data](../../lean/Canon/QEDGraph.lean) ·
[canonical form](../../lean/Canon/QEDGraphCanonical.lean) ·
[sign](../../lean/Canon/QEDGraphSign.lean) ·
[bridges](../../lean/Canon/QEDGraphBridge.lean)

Label the vertices of a QED diagram by $0,\ldots,n-1$ in any order. The
other $n!-1$ labellings show the same diagram. For a word under a
general symmetry group we would have to search. Here the three legs of a
vertex are all different, so one vertex decides everything. This
gives the canonical form in at most $n$ traversals, together with the exact
symmetry factor.

## Setting

**Given** three tables. There are $f$ incoming lines, `incoming[i]` is the
first vertex of line $i$. The fermion leaving vertex $v$ goes to
$s(v)=$ `next[v]`, and the photon at $v$ goes to $m(v)=$ `photon[v]`.
Values below $n$ are vertices. The value $n+j$ is the external label $j$ of
the species in question. A *diagram* satisfies

- **P1.** The $f+n$ values of `incoming` followed by `next` are the numbers
  $0,\ldots,n+f-1$, each once, and `incoming` has only vertices.
- **P2.** If $m(v)<n$ then $m(v)\ne v$ and $m(m(v))=v$. The other values of
  $m$ are $n,\ldots,n+p-1$, each once.
- **P3.** $n>0$, and the internal propagators connect all vertices.

A propagator that meets no vertex is excluded by P1, and the empty diagram by
P3. Tadpoles $s(v)=v$ and parallel propagators are allowed.

A permutation $\sigma$ of the vertices acts on the tables. Extend it by the
identity to external labels. An isomorphism $\sigma:g\to h$ satisfies
`h.incoming[i]` $=\sigma($`g.incoming[i]`$)$, $s_h(\sigma v)=\sigma(s_g v)$ and
$m_h(\sigma v)=\sigma(m_g v)$. $\mathrm{Aut}(g)$ consists of the isomorphisms $g\to g$.

**Claim.** `canonicalise` returns `graph`, `image`, `order`, `orbit` and
`class` such that

- **C1.** `image` is an isomorphism from the input to `graph`.
- **C2.** Two diagrams have equal `graph` iff they are isomorphic.
- **C3.** `order` $=|\mathrm{Aut}(g)|$. It is one if there is an external leg.
- **C4.** `orbit` lists the images of vertex zero under
  $\mathrm{Aut}($`graph`$)$, each belonging to one automorphism.
- **C5.** Among the vertices that automorphisms of the input exchange with
  the chosen root, the root has the least number. It receives number zero.
- **C6.** `class` has the correct open lines, closed loops, loop number, sign and
  irreducibility. It depends only on the isomorphism class.

## A. One vertex decides an isomorphism

**⟨1⟩1. The maps $s$ and $m$ are injective.** For $s$ this is part of P1.
If $m(v)=m(w)$ is a vertex, apply $m$ and use P2. If it is an external
label, P2 lists it once. QED by `Valid.succ_inj`, `Valid.mate_inj`.

**⟨1⟩2. Rigidity.** Let $\sigma,\tau:g\to h$ be isomorphisms with $\sigma(v)=\tau(v)$ for one
vertex $v$. Then $\sigma=\tau$.

> **⟨2⟩1.** Let $S$ be the set where they agree. If $x\in S$ and $s(x)$ is a
> vertex then $\sigma(s_gx)=s_h(\sigma x)=s_h(\tau x)=\tau(s_gx)$, so $s(x)\in S$. Conversely
> $s(x)\in S$ gives $s_h(\sigma x)=s_h(\tau x)$, and $x\in S$ by ⟨1⟩1. The same holds for $m$.
>
> **⟨2⟩2.** So no internal propagator leaves $S$. Since $v\in S$, P3 gives all
> vertices. QED by `Iso.rigid`.

**⟨1⟩3. Two ports reach everything.** Let $S$ be a nonempty set of vertices
that contains every `incoming[i]`, and contains $s(x)$ and $m(x)$ for $x\in S$
whenever these are vertices. Then $S$ contains all vertices.

> **⟨2⟩1.** The $f$ incoming lines and the $|S|$ fermions leaving $S$ have
> $f+|S|$ distinct targets by P1. All lie in $S$ or among the $f$ outgoing
> labels. That is a set of the same size, so every vertex of $S$ is such a target.
>
> **⟨2⟩2.** Let $s(x)\in S$. By ⟨2⟩1 this value is attained by an
> incoming line or some $y\in S$. By P1 it is attained only once, so $x=y\in S$.
>
> **⟨2⟩3.** If $m(x)\in S$ then $x=m(m(x))\in S$. With ⟨2⟩2 no internal propagator
> leaves $S$. Use P3. QED by `full`.

## B. The traversal

`lay(v)` numbers $v,s(v),s^2(v),\ldots$ until it meets a numbered vertex or an
external label. `run(r)` lays all incoming lines in the order of their
labels, then the line through $r$. For $i=0,1,\ldots$ it lays the line through
the photon partner of the vertex numbered $i$.

**⟨1⟩4. Coverage.** For every vertex $r$, `run(r)` numbers each vertex once.

> **⟨2⟩1.** `lay` skips numbered vertices, so no vertex occurs twice, and at
> most $n$ steps append one.
>
> **⟨2⟩2.** After `lay(v)` the numbered set is closed under $s$ if it was
> before. Each new vertex is followed by its successor, or the walk stopped
> because the successor was numbered or external.
>
> **⟨2⟩3.** The loop over $i$ continues to the last number given. Afterwards
> the set is closed under $m$, contains all `incoming[i]` and contains $r$.
> Use ⟨1⟩3. QED by `trace_perm`.

**⟨1⟩5. Naturality.** Let $\sigma:g\to h$ be an isomorphism. If `run(r)` on $g$ gives
the vertices $v_0,v_1,\ldots$ in order, then $\mathrm{run}(\sigma r)$ on $h$ gives $\sigma v_0,\sigma v_1,\ldots$.
The renumbered tables $\mathrm{code}_g(r)$ and $\mathrm{code}_h(\sigma r)$ are equal.

> **⟨2⟩1.** Every test in the traversal asks whether a value is a vertex and
> whether it was numbered. $\sigma$ is injective and fixes external labels, so the
> answers agree at each step. Induct on the steps (`trace_map`).
>
> **⟨2⟩2.** Numbering $g$ by $v_i\mapsto i$ is an isomorphism from $g$ to
> $\mathrm{code}_g(r)$. Numbering $h$ by $\sigma v_i\mapsto i$ and composing with $\sigma$
> gives the same permutation of the vertices of $g$. An isomorphism and its source
> determine its target. QED by `code_iso`, `rooted_map`.

## C. The least code and its ties

The permitted roots are `incoming[0]` if $f>0$, else the vertex at
external photon zero if $p>0$, else all vertices. Among their codes the
algorithm keeps the least in the lexicographic order of the three tables.
A later code replaces it only if strictly smaller. `ties` lists the roots
that attain it, in ascending order.

**⟨1⟩6.** An isomorphism $\sigma:g\to h$ maps permitted roots onto permitted roots.
The first two cases follow since $\sigma$ respects external labels, and
the last since it permutes all vertices (`mem_roots`).

**⟨1⟩7. C1 and C2.**

> **⟨2⟩1.** C1 is ⟨2⟩2 of ⟨1⟩5 for the chosen root.
>
> **⟨2⟩2.** Isomorphic diagrams have the same set of codes by ⟨1⟩5 and
> ⟨1⟩6. The order is total, so the least elements agree.
>
> **⟨2⟩3.** If the results agree, compose the first `image` with the inverse
> of the second. This is what `transporter` returns. QED by `complete`.

**⟨1⟩8. C3 and C5.** Let $r_0$ be the chosen root. The map $\sigma\mapsto \sigma(r_0)$ is
a bijection from $\mathrm{Aut}(g)$ to `ties`.

> **⟨2⟩1.** $\sigma(r_0)$ is permitted by ⟨1⟩6 and has the same code by ⟨1⟩5. So
> it is a tie.
>
> **⟨2⟩2.** The map is injective by ⟨1⟩2.
>
> **⟨2⟩3.** For a tie $r$, the numbering from $r_0$ followed by the inverse
> of the numbering from $r$ is an automorphism. It takes $r_0$ to $r$, since
> every permitted root is numbered zero (`trace_root`).
>
> **⟨2⟩4.** So `order`, the number of ties, equals $|\mathrm{Aut}(g)|$. With an
> external leg there is one permitted root and hence one tie.
>
> **⟨2⟩5.** The first tie is the least and was never replaced. QED by
> `order_exact`, `boundary_order`, `boundary_trivial`, `least_root`.

**⟨1⟩9. C4.** Conjugating with `image` turns ⟨1⟩8 into the same statement for
`graph`, where the root is vertex zero. The images of the ties are `orbit`.
QED by `orbit_exact`.

A generator of vacuum diagrams may start its construction at vertex zero.
Then `image[0] == 0` holds iff $\mathrm{code}(0)$ is the least code (`zero_iff`).

## D. The sign

Let $\pi$ be the permutation of the $f$ external lines and $n$ vertices that sends each to
the point where its outgoing propagator ends. An outgoing label $j$ is identified with
line $j$. Let $\rho$ be the permutation `outgoing` and $\ell$ the number of
closed fermion loops.

**⟨1⟩10. Wick's theorem gives the sign $(-1)^n\,\mathrm{sgn}(\pi)$**, relative
to the product of the pairs $\psi_j\bar{\psi}_j$ of external fields.

> **⟨2⟩1.** Each vertex contributes $\bar{\psi}_v\psi_v$, which reorders to
> $-\psi_v\bar{\psi}_v$. The photon field and the matrices $\gamma^{\mu}$ do not change this
> sign. We obtain $(-1)^n$ and one pair $\psi_x\bar{\psi}_x$ for each of the $f+n$ points.
>
> **⟨2⟩2.** A propagator from $x$ to $\pi(x)$ contracts $\psi_{\pi(x)}\bar{\psi}_x$. Pairs
> commute with each other. Bringing the fields $\psi$ from the order $x$ to the
> order $\pi(x)$, with the $\bar{\psi}_x$ fixed, gives $\mathrm{sgn}(\pi)$. QED.

**⟨1⟩11. $(-1)^n\,\mathrm{sgn}(\pi)=(-1)^{\ell}\,\mathrm{sgn}(\rho)$.**

> **⟨2⟩1.** Remove the last vertex $w$. Define $\pi'$ on the other points by
> $\pi'(x)=\pi(w)$ if $\pi(x)=w$, and $\pi'(x)=\pi(x)$ otherwise.
>
> **⟨2⟩2.** If $\pi(w)=w$ then $\mathrm{sgn}(\pi')=\mathrm{sgn}(\pi)$. Otherwise $\pi'$,
> extended by a fixed point $w$, is $\pi$ followed by the transposition of $w$
> and $\pi(w)$. The sign changes, as in the induction step of `reduce`.
>
> **⟨2⟩3.** In the first case one closed loop disappears. In the second case
> every orbit keeps its other points and its first return to the external
> lines. So $(-1)^n\,\mathrm{sgn}(\pi)\,(-1)^{\ell}$ is unchanged in both cases.
>
> **⟨2⟩4.** After $n$ steps $\pi'$ is the first return to the
> external lines, which is $\rho$. There are no loops and no vertices. QED by
> `reduce`, `negative_eq_contraction`.

**⟨1⟩12. The walk.** Following $s$ from `incoming[i]` ends at an outgoing label after
at most $n$ vertices.

> **⟨2⟩1.** If it met more than $n$ vertices, one would repeat. By injectivity
> of $s$ the first vertex would also repeat. It is then a value of both
> `incoming` and $s$, against P1.
>
> **⟨2⟩2.** The remaining vertices lie on closed loops. The scan in ascending
> order meets each loop first at its least vertex and marks it completely.
> So every loop is counted once with its length. QED.

Lean finds a loop at the vertex from which the walk returns without passing
a smaller one (`loopAt_iff`). This gives the same lengths, and `cycles_perm`
shows that they do not depend on the labels.

## E. Bridges

An internal propagator is a *bridge* if cutting it disconnects the vertices.
The diagram is one-particle irreducible if it has none. External legs are
amputated. A diagram with one vertex is irreducible.

The search from vertex zero gives a spanning tree. Each $v\ne0$ has a parent,
a tree edge $e_v$ to it, and a rank larger than that of the parent. Every
propagator has its own number, so parallel propagators are distinct.
Write $v\preceq x$ if $v$ is on the tree path from $x$ to the root.

**⟨1⟩13.** An edge outside the tree is no bridge, since the tree remains
connected. $e_v$ is a bridge iff no edge $\{a,b\}$ outside the tree
satisfies exactly one of $v\preceq a$ and $v\preceq b$.

> **⟨2⟩1.** Let $B=\{x:v\preceq x\}$. The tree edges other than $e_v$ join two
> vertices of $B$ or two vertices outside. They connect $B$, and they connect
> its complement, by induction on the rank.
>
> **⟨2⟩2.** So after cutting $e_v$ the diagram is connected iff another edge
> joins $B$ to its complement. By ⟨2⟩1 this is an edge outside the tree. QED by
> `chord_connected`, `tree_edge_iff`.

**⟨1⟩14. Climbing.** For $a\neq b$ let the end of larger rank be $a$. Then
$a\not\preceq b$, since ranks decrease towards the root. Hence $v=a$ satisfies
exactly one of the two conditions. Replacing $a$ by its parent
changes the conditions only for $v=a$. Repeating until $a=b$ visits exactly the $v$
of ⟨1⟩13, that is the tree path between the ends. QED by `climb_iff`,
`irreducible_iff`.

**⟨1⟩15. Path compression.** The implementation keeps a pointer `up[v]`. It is
$v$ itself iff $e_v$ is uncovered or $v=0$. Otherwise it is a vertex above $v$ such
that all tree edges between them are covered. `top` follows the pointers.

> **⟨2⟩1.** Halving a path replaces `up[v]` by `up[up[v]]` and preserves
> the invariant.
>
> **⟨2⟩2.** Let $D(a,b)$ be the set of $v$ with exactly one of $v\preceq a$,
> $v\preceq b$. Skipping from $a$ to `top(a)` changes membership only for $v$
> with $e_v$ covered. Covering $e_a$ and moving to its parent removes $a$.
>
> **⟨2⟩3.** So a newly covered $a$ was in $D$ for the original ends. At
> $a=b$ the set $D$ is empty, hence all of the original $D$ is covered.
> After all edges, the uncovered $v\ne0$ are those of ⟨1⟩13. QED.

**⟨1⟩16. C6.** A connected graph with $E$ edges has $E-n+1$
independent cycles. An isomorphism permutes the internal propagators
(`edges_perm`), respects the lines and permutes the closed loops. So
`class` can be computed on `graph`. QED by `classify_eq`,
`classify_canonical`.

## F. Checking a result

**⟨1⟩17.** `Canonical::verify` compares a result with an input. It accepts exactly the
result of `canonicalise` for that input.

> **⟨2⟩1.** `image` is a permutation and the renumbered input equals `graph`.
> This is C1.
>
> **⟨2⟩2.** The code of `graph` from its first permitted root is `graph`,
> and no permitted root gives a smaller one. By ⟨1⟩5 the input has the same
> codes, so `graph` is the least.
>
> **⟨2⟩3.** Without external legs a proposed image $r$ of vertex zero is
> propagated along $s$ and $m$. If this never conflicts it defines a
> map $\phi$ of the vertices with $\phi s=s\phi$ and $\phi m=m\phi$. Its image is
> closed under $s$ and $m$, so it is everything by ⟨1⟩3, and $\phi$ is an
> automorphism. A conflict shows that there is none. So `orbit` is
> tested in both directions (`endomorphism`, `Iso.rigid`).
> With an external leg only the identity is accepted, by C3.
>
> **⟨2⟩4.** By ⟨1⟩8–9 the preimage of `orbit` under the proposed
> `image` is exactly the set of old roots giving the least code. Check
> that the first such vertex maps to zero. This fixes the transport
> uniquely by rigidity. With a boundary the orbit is a singleton.
>
> **⟨2⟩5.** The lines are followed on the input as well. The sign
> is also computed from $\pi$ by ⟨1⟩11, and irreducibility by cutting
> every propagator in turn. QED.

Only ⟨2⟩2 of ⟨1⟩17 uses the traversal, which it repeats with the same code.
In ⟨2⟩5 the walk along the lines is also the same code, but the sign and the
irreducibility are found in a different way.

## Cost

One traversal takes $O(n)$ operations. There is one permitted root with
external legs and there are $n$ without, so a vacuum diagram takes $O(n^2)$.
The classification adds $O(n\log n)$ for sorting and for the pointers.
The memory is $O(n)$, and no function recurses along the
diagram. `verify` takes $O(n^2)$.

## What is proved in Lean and what is tested

The Lean definitions act on the same three tables. `canonicalise`
uses the same roots, traversal, order and tie rule as Rust, with lists instead of
marked arrays. All steps of A to C, ⟨1⟩11, ⟨1⟩13, ⟨1⟩14 and ⟨1⟩16 have Lean proofs,
as has the propagation step in F. The following rest on the arguments
above.

- ⟨1⟩10, which relates the parity to anticommuting fields.
- The search supplies a tree as in E. `Tree` is a hypothesis in Lean, and
  `Examples.path` is one instance. `onePI` cuts each propagator and needs no tree.
- ⟨1⟩15, the marking of loops in ⟨1⟩12, and the early exit when two codes are compared.
- The formula $E-n+1$ is the definition of `loops` in Lean.
- The Rust source and the Lean definitions agree.

The [tests](../../tests/qed_graph.rs) compare with an oracle that shares no code with the
library. For all tables with $n\le4$, $f\le2$ and any number of external
photons it applies all $n!$ permutations to a set of typed links. It compares
the classes, the group order, connectivity and irreducibility, and reorders the
anticommuting fields one by one. Three further checks use
global identities.

- The irreducible vertex diagrams without odd fermion loops number
  1, 7, 72 and 891 at one to four loops, the
  [counts for the electron magnetic moment](https://arxiv.org/abs/1704.06996).
- $\sum 1/|\mathrm{Aut}|$ over connected vacuum diagrams with $k$ photons is the
  coefficient of $x^k$ in $\log\sum_k(2k-1)!!\,x^k$, for $k\le4$.
- With signs this sum vanishes for $n\ge2$. All entries of the
  fermion determinant are then equal.
