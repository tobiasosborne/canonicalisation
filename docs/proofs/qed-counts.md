# Exact QED counts

[Guide](../qed.md) · [Generation of diagrams](qed.md) ·
[Lean entry point](../../lean/Canon/QEDCounts.lean) ·
[Rust engine](../../src/qed_counts.rs)

**Assume** one species of electron and a vertex with one incoming electron, one
outgoing electron and one photon. A *contraction* of $n$ labelled vertices with $f$
sources, $f$ sinks and $p$ external photons consists of

* a bijection from the outgoing ends of vertices and the sources to the incoming
  ends of vertices and the sinks, the *fermion edges*, and
* a perfect matching of the photon ends of vertices and the external photons, the
  *photon edges*, where no edge joins two external photons.

A *diagram* is a connected contraction up to renaming its vertices. Its external
legs keep their names, and at least one is present. A closed fermion loop is
directed. A diagram is *proper* if it is connected, has a vertex, and no edge
between two vertices is a bridge. The *rule* is either `All`, or `Furry`, which
demands that every closed fermion loop has an even number of vertices.

Let $C_{f,p}$ and $P_{f,p}$ be the numbers of diagrams and of proper diagrams that
obey the rule. A closed loop has weight $N$, so both are polynomials in $N$. The
power of $z$ counts photon edges between vertices. With $k$ of these and $L$ loops,

$$
n=p+2k,\qquad k=L+f-1 .
$$

**Prove**

* **C** Steps 1 to 5 of the engine compute $C_{f,p}$. Its free electron
  $C_{1,0}[z^0]=1$ is removed at the end.
* **P** Steps 6 to 9 compute $P_{f,p}$ from these series.
* **N** Two values of $N$ separate even from odd numbers of closed loops, and $L+1$
  values separate every number.
* **Z** The residues determine the integers.

| Part | Status |
|---|---|
| Steps 1, 2, 3 and 5, for every $n$, $f$, $p$, rule and number $N\ge1$ of flavours | Paper proof and Lean theorems about contractions |
| Step 4, and series form of steps 3 and 5 | Paper proof. Lean checks tables against the recurrence directly |
| Tables of $C_{f,p}$ for $f,p\le2$ through $n=7$ | Lean kernel evaluation, proved equal to the numbers of diagrams |
| Shape of the bridges in steps 6 and 7 | Paper proof and Lean theorems about single contractions |
| Reassembly of diagrams from branches, the equations for $P_{f,p}$, steps 8 and 9 | Paper proof here, with tests of the implementation |
| Weight $N^l$ of a diagram with $l$ closed loops | Paper proof and Lean theorem for $N\ge1$ |
| Continuation to $N\le0$, N and Z | Paper proof here, with tests of the implementation |
| Correspondence of the Rust code with these steps | Tests only |

The full general proper series calculation remains a paper proof.
[QEDCoverage](../../lean/Canon/QEDCoverage.lean) separately proves that
a replay covers the proper slice given a full connected replay and its
retained cardinality. The names below are in
`Canon.QEDCounts`. The step numbers are those in
[legs.rs](../../src/qed_counts/legs.rs).

## C. Connected diagrams

**⟨1⟩1. Names of vertices.** Every diagram with $n$ vertices comes from exactly $n!$
contractions of labelled vertices.

> **⟨2⟩1.** Let a permutation $g$ of the vertices fix a connected contraction and
> all legs. If an edge has one end fixed by $g$, then its other end is fixed, since
> each end of a vertex carries one edge and $g$ preserves the kind of an end. So no
> edge leaves the set of legs and fixed vertices.
>
> **⟨2⟩2.** This set contains a leg. By connectedness it contains every vertex, so
> $g=1$. The group of all $n!$ permutations acts freely, and its orbits are the
> diagrams. QED.

Lean: `Contraction` is the pair of a bijection and a matching from the assumptions.
`Contraction.Connected` says that every two-sided cut without a crossing edge is
constant. `rigid` is ⟨2⟩1 and ⟨2⟩2. `Diagram` is by definition the quotient by the
renamings, and `unlabelled` is the statement.

**⟨1⟩2. Fermion edges.** Let $A^{(a)}_n$ be the sum of $N^{\text{closed loops}}$
over the fermion edges of $n$ labelled vertices and $a$ sources and sinks that obey
the rule. Then $A^{(a)}_0=a!$ and

$$
\begin{aligned}
\texttt{All:}\quad &A^{(a)}_{n+1}=(N+a+n)\,A^{(a)}_n,\\
\texttt{Furry:}\quad &A^{(a)}_{n+1}=a\,A^{(a)}_n+n\,(N+a+n-1)\,A^{(a)}_{n-1}.
\end{aligned}
$$

> **⟨2⟩1.** Remove the last vertex and join its two edges. If it was a loop of one
> vertex, remove the loop. Conversely the vertex can be inserted into any of the
> $n+a$ edges, which changes no number of loops, or it can form a loop of weight
> $N$. This proves the first line.
>
> **⟨2⟩2.** For `Furry` look at the edge that enters the last vertex $v$. If it
> comes from a source, removing $v$ shortens an open line. This gives $a\,A_n$.
>
> **⟨2⟩3.** If it comes from another vertex $w$, there are $n$ choices of $w$.
> Remove $v$ and $w$ together. Conversely the pair $w\to v$ can be inserted into any
> of the $n-1+a$ edges, or it can form a loop of two vertices. The lengths of all
> other loops change by zero or two.
>
> **⟨2⟩4.** It cannot come from $v$, since a loop of one vertex is odd. QED.

Lean: a `Flow` also assigns one of $N$ flavours to each closed loop. `total_step`
says that the insertions in ⟨2⟩1 construct every flow once. `flows_all` and
`flows_furry` are the two lines, and `flow_card` identifies the number of flows with
the recursive function `fermions`. The rule is defined by two colours that alternate
along the fermion edges. `alternates_iff` proves that such colours exist if and only
if every closed loop has an even number of vertices.

**⟨1⟩3. Photon edges.** On $n=b+2k$ labelled vertices and $b$ external photons there
are $n!/(2^kk!)$ matchings. There are none for other $n$. So the sum of
$N^{\text{closed loops}}$ over all contractions, divided by $n!$, is

$$
T_{a,b}[z^k]=\frac{A^{(a)}_{b+2k}}{2^k\,k!}.
$$

> Choose distinct vertices for the external photons in $n!/(2k)!$ ways. The other
> $2k$ vertices have $(2k)!/(2^kk!)$ matchings. Fermion and photon edges are
> independent. QED.

Lean: `photon_card` and `photons_closed` for the matchings, `contraction_card` for
the product.

**⟨1⟩4. Components without legs.** Put $E_{a,b}=T_{a,b}/T_{0,0}$, so $E_{0,0}=1$. If
$T_{a,b}=\sum_i\lambda_iC_iT_i$ for some numbers $\lambda_i$ and series $C_i$, then
$E_{a,b}=\sum_i\lambda_iC_iE_i$ with the same $\lambda_i$ and $C_i$.

> $T_{0,0}$ has constant term one and is invertible. Divide. QED.

**⟨1⟩5. The component of the first leg.** Let $C_{1,0}$ include the free electron.
Then for $a\ge1$

$$
E_{a,b}=\sum_{c=1}^a\sum_{d=0}^b\binom{a-1}{c-1}\binom ac\binom bd\,C_{c,d}\,E_{a-c,b-d},
\qquad
E_{0,b}=\sum_{d=1}^b\binom{b-1}{d-1}C_{0,d}\,E_{0,b-d}\quad(b\ge1).
$$

These equations determine every $C_{a,b}$, in order of $a+b$.

> **⟨2⟩1.** Choose the first leg as the first source, or as the first photon if
> $a=0$. The component of this leg and the rest are contractions of complementary
> sets of vertices and legs. Any connected contraction of the first set and any
> contraction of the second can occur. No edge joins them.
>
> **⟨2⟩2.** The fermion edges of the component show that it has as many sources as
> sinks. If it has $c$ of them and $d$ photons, its other legs can be chosen in the
> stated number of ways.
>
> **⟨2⟩3.** Let the component have $m$ of the $n$ vertices. There are $\binom nm$
> choices. Dividing by $n!$ leaves $1/m!$ and $1/(n-m)!$. By ⟨1⟩1 the first factor
> turns connected contractions into diagrams, and the second is the normalisation of
> $T$. The numbers of photon edges and of closed loops add. Hence the equations hold
> for $T$ in place of $E$. Apply ⟨1⟩4.
>
> **⟨2⟩4.** The term with $(c,d)=(a,b)$ is $C_{a,b}E_{0,0}=C_{a,b}$. All other terms
> contain only $C_{c,d}$ with smaller $c+d$. QED.

Lean: `component_sum` is ⟨2⟩1 as an equality of sums over all cuts, from a bijection
between contractions without a crossing edge and pairs of contractions
(`Cut.split`). `source_recurrence` and `photon_recurrence` are ⟨2⟩2 and ⟨2⟩3 before
the division by $n!$. `solves_exact` proves the uniqueness in ⟨2⟩4: a table that
satisfies the recurrences through given bounds agrees with the numbers of connected
contractions there. Its hypothesis is decidable, and

```lean
theorem diagrams_exact {rows : List (List (List Nat))} {top lines legs : Nat}
    (h : Solves rule (k + 1) (labelled rows) top lines legs) {n f p : Nat} (hn : n ≤ top)
    (hf : f ≤ lines) (hp : p ≤ legs) (leg : 0 < f + p) :
    card (Diagram rule k n f f p) = ((rows[f]?.getD [])[p]?.getD [])[n]?.getD 0
```

turns such a table into numbers of diagrams with $N=k+1$ flavours. The kernel checks
`all_solves`, `furry_solves` and `flavoured_solves`.
[QEDReferences](../../lean/Canon/QEDReferences.lean) applies the theorem at higher
orders.

## P. Proper diagrams

Consider a connected diagram with a vertex. Take as points its vertices and its
external legs. Each external leg is a point with one edge. A set $S$ of points is
*single* if exactly one edge leaves it. This edge is then a bridge.

**Two facts are used throughout.**

**(U)** If $S$ and $S'$ are single, share a point and both avoid $r$, then
$S\cup S'$ is single, and its edge is that of $S$ or that of $S'$.

> **⟨2⟩1.** If both have the same edge, only this edge can leave the union, and one
> does by connectedness.
>
> **⟨2⟩2.** Let $e\ne e'$ be the two edges. An edge that leaves the union or the
> intersection leaves $S$ or $S'$, so it is $e$ or $e'$. Some edge leaves the
> intersection. If $e$ does, then $e$ has one end in $S\cap S'$ and the other
> outside $S$. As $e$ does not leave $S'$, the other end is in $S'$. So $e$ stays in
> the union. The same holds for $e'$. Hence only one of them leaves the union, and
> one does. QED.

**(Q)** If $S$ is single and contains no external leg, its edge is a photon. Under
`Furry` there is no such $S$.

> **⟨2⟩1.** Let $S$ have $m$ vertices. They have $m$ outgoing and $m$ incoming
> fermion ends. A fermion edge inside $S$ uses one of each. So as many fermion edges
> enter as leave, and the single edge is not among them.
>
> **⟨2⟩2.** Hence all fermion edges of these vertices stay in $S$ and form closed
> loops. Under `Furry` $m$ is even. But $m-1$ photon ends in $S$ are matched with
> each other, so $m$ is odd. QED.

Lean: `Contraction.net` is the graph with these points, and `connected_iff` says
that it has the same connectedness. (U) is `Net.uncross`, without the remark about
the edge. (Q) is `Contraction.photon_of_legless` and `Contraction.no_tadpole`.

**⟨1⟩6. Tadpoles.** A *tadpole* is a single set without external legs whose edge
joins two vertices. Let $C^\circ_{a,b}(\zeta)$ count the diagrams without tadpoles,
where $\zeta$ marks a photon edge. Put

$$
\beta(z)=1-z\,C_{0,1}(z)\ \text{ for }\texttt{All},\qquad \beta=1\ \text{ for }\texttt{Furry},
\qquad \zeta(z)=\frac z{\beta(z)^2}.
$$

Then $C^\circ_{a,b}(\zeta(z))=\beta(z)^{a+b}\,C_{a,b}(z)$ for $a+b\ge1$.

> **⟨2⟩1.** Under `Furry` there are no tadpoles by (Q). Let the rule be `All`, and
> let $D$ be a diagram. By (U) with $r$ an external leg, two maximal tadpoles are
> equal or disjoint, because a union of tadpoles that share a point is a tadpole.
>
> **⟨2⟩2.** By (Q) the edge of a maximal tadpole $S$ is a photon. Let $t$ be its end
> outside $S$. Then $t$ is not in another maximal tadpole $S'$. Otherwise the edge
> would stay in $S\cup S'$, only the edge of $S'$ could leave this set, and it would
> be a larger tadpole.
>
> **⟨2⟩3.** Remove all maximal tadpoles. Each vertex $t$ of ⟨2⟩2 keeps its two
> fermion edges. Join them and remove $t$. A closed loop that consists only of such
> vertices would be a component of $D$ together with its tadpoles, without a leg. So
> every closed loop outside the tadpoles keeps a vertex. The result is a connected
> diagram $D_0$ with the legs of $D$, possibly the free electron.
>
> **⟨2⟩4.** $D_0$ has no tadpole. Adding the removed parts on its fermion edges to a
> tadpole of $D_0$ would give a tadpole of $D$ with vertices outside the maximal
> ones.
>
> **⟨2⟩5.** Conversely take a diagram $D_0$ without tadpoles. On every fermion edge
> put a finite sequence of new vertices, and join the photon end of each to a
> diagram with one external photon and no other leg. Let $M$ be a tadpole of the
> result.
>
> * If the edge of $M$ is a photon edge of $D_0$, then $M$ restricts to a tadpole of
>   $D_0$, a contradiction.
> * If it joins a new vertex $t$ to its added diagram $R$, then $M=R$. Otherwise $M$
>   contains $t$, and no edge leaves $M\cup R$, a contradiction.
> * If it lies inside an added diagram $R$, then the connected remainder with all
>   legs is outside $M$, so $M\subset R$.
>
> Hence the maximal tadpoles are exactly the added diagrams, and the two
> constructions are inverse to each other. By ⟨1⟩1 all fermion edges of $D_0$ are
> distinguishable.
>
> **⟨2⟩6.** If $D_0$ has $k_0$ photon edges between vertices, it has $a+b+2k_0$
> fermion edges. A sequence on one edge has the series $\sum_m(zC_{0,1})^m=1/\beta$,
> where $z$ counts the photon that attaches a tadpole. The numbers of closed loops
> add. Therefore
>
> $$
> C_{a,b}(z)=\sum_{D_0}N^{\text{closed loops}}\,z^{k_0}\,\beta^{-(a+b+2k_0)}
> =\beta^{-(a+b)}\,C^\circ_{a,b}\bigl(z/\beta^2\bigr).\quad\text{QED.}
> $$

**⟨1⟩7. Branches.** Write $W(x,j)=\sum_{a+b\ge1}C^\circ_{a,b}\,x^aj^b/(a!^2\,b!)$
and

$$
e=\partial_xW,\qquad \ell=x\,e^2,\qquad h=j+\zeta\bigl(\partial_jW-\partial_jW|_{x=j=0}\bigr).
$$

Then, as series in $\zeta$,

$$
1-\frac1e=\sum_{a\ge1,\,b\ge0}\frac{P_{a,b}}{(a-1)!\,a!\,b!}\,\ell^{\,a-1}h^b,
\qquad
\partial_jW|_{x=0}=\sum_{b\ge1}\frac{P_{0,b}}{(b-1)!}\,h^{b-1}|_{x=0}.
$$

> **⟨2⟩1.** Let $D$ be a diagram with a vertex and without tadpoles. Let $r$ be the
> vertex at its first leg. For a point $m$ let the *branch* of $m$ be the union of
> all single sets that contain $m$ and avoid $r$, if there is one. By (U) a branch
> is single, and two branches are equal or disjoint. Let $K$ be the set of points
> without a branch. No single set separates two points of $K$. If it did, it or its
> complement would avoid $r$ and contain one of them.
>
> **⟨2⟩2.** An external leg is a single set on its own. So $K$ consists of vertices.
> As in ⟨1⟩6⟨2⟩2 the edge of a branch ends in $K$.
>
> **⟨2⟩3.** Replace every branch by an external leg. The result $B$ is proper. A cut
> of $B$ extends to $D$ by moving every branch with its end in $K$. So $B$ is
> connected as $D$ is. An edge between two vertices of $K$ that is a bridge of $B$
> would be a bridge of $D$ and separate two points of $K$, against ⟨2⟩1.
>
> **⟨2⟩4.** The branch of the first leg is this leg alone. A single set that
> contains it but not $r$ is left by the edge of the leg and by no other. Without
> the leg no edge leaves it, so the rest is empty.
>
> **⟨2⟩5.** Every branch contains an external leg. Otherwise its edge joins two
> vertices and it is a tadpole. A branch together with its edge is a connected
> diagram that has the end of this edge as an extra leg, or it is a leg of $D$
> alone. A tadpole of this diagram is one of $D$.
>
> **⟨2⟩6.** Conversely take a proper diagram $B$ with a first leg, and put on each
> other leg either a new external leg or, by an edge of the right kind and
> direction, a connected diagram without tadpoles that has at least one further leg.
> Let $S$ be a single set of the result $D$ that avoids $r$. If its edge lies in $B$
> between vertices, it is a bridge of $B$, a contradiction. Otherwise no edge
> between vertices of $B$ leaves $S$, and $S$ contains no vertex of $B$. So the
> vertices of $B$ are the set $K$ of $D$. Also $S$ meets only one added part, since
> an edge leaves it in every part that it meets. So the added parts are the branches
> of $D$.
>
> **⟨2⟩7.** $D$ has no tadpole. A tadpole $M$ does not contain $r$, or the edge of
> the first leg would leave it. So by ⟨2⟩6 it is contained in one added part $R$. It
> is not all of $R$, which has a leg. If it contained the end of the edge of $R$,
> this edge would be the only one to leave $M$, and $M=R$ since $R$ is connected. So
> $M$ would be a tadpole of the added diagram.
>
> **⟨2⟩8.** We now count. The legs of $B$ are distinguished by the legs in their
> branches, so the names of its legs other than the first contribute the factors
> $1/((a-1)!\,a!\,b!)$. Closed loops do not cross a bridge. So their numbers add,
> and so do the numbers of photon edges, with one more for each branch that is
> joined to $B$ by a photon between vertices.
>
> **⟨2⟩9.** Mark sources by $u$ and sinks by $v$, with $x=uv$. A branch at a source
> leg of $B$ is a diagram with an additional sink, or one external source, which is
> the free electron. Its series is $\partial_vW=u\,e$. At a sink leg it is
> $\partial_uW=v\,e$. At a photon leg it is an external photon or, with a factor
> $\zeta$, a diagram with an additional photon and at least one other leg. This is
> $h$.
>
> **⟨2⟩10.** Let the first leg be a source. All diagrams with a first source,
> including the free electron, have the series $v\,e$. Hence
>
> $$
> v\,e-v=\sum_{a,b}\frac{P_{a,b}}{(a-1)!\,a!\,b!}\,(u\,e)^{a-1}(v\,e)^a\,h^b
> =v\,e\sum_{a,b}\frac{P_{a,b}}{(a-1)!\,a!\,b!}\,\ell^{\,a-1}h^b .
> $$
>
> Divide by $v\,e$. If the first leg is a photon, the same argument gives
> $\partial_jW$ on the left and $(u\,e)^a(v\,e)^ah^{b-1}/(a!^2(b-1)!)$ on the right.
> At $x=0$ only $a=0$ remains. QED.

Lean: `Net.branch_single` and `Net.branch_eq` are the two claims about branches in
⟨2⟩1, for every finite graph, and `Net.block_iff` is the one about $K$.
`Contraction.proper_iff` says that a connected contraction is proper if and only if
no vertex has a branch with respect to a given vertex $r$. With (Q) these cover the
structure of a given diagram. The reassembly in ⟨1⟩6⟨2⟩5 and ⟨2⟩6, and the
equations, are not in Lean.

**⟨1⟩8. Solve for one coefficient.** Order the monomials $x^aj^b$ by total degree,
then by $a$. The equations of ⟨1⟩7 have the form $g(\ell,h)=R$ for a series
$g(X,J)=\sum g_{a,b}X^aJ^b$. They determine $g_{a,b}$ from the coefficients of $R$,
$\ell$ and $h$ up to $x^aj^b$, by subtracting the leading monomial repeatedly.

> **⟨2⟩1.** The order is compatible with products. The least monomial of $\ell$ is
> $x$ with coefficient $e(0,0)^2$. That of $h$ is $j$ with coefficient
> $1+\zeta\,C^\circ_{0,2}$. The monomial $x$ in $h$ has the same total degree but
> comes later. Both coefficients are series in $z$ with constant term one, because
> $C_{1,0}[z^0]=1$.
>
> **⟨2⟩2.** Hence $\ell^ah^b$ has the least monomial $x^aj^b$ with an invertible
> coefficient. After the terms of $g$ before $(a,b)$ are subtracted, the coefficient
> of $x^aj^b$ in the remainder is $g_{a,b}$ times this coefficient.
>
> **⟨2⟩3.** The wanted coefficient has $(a,b)=(f-1,p)$ for $f\ge1$, and $(0,p-1)$
> for $f=0$. Monomials with $a>\max(f-1,0)$ or $a+b>f+p-1$ do not divide it. They
> form an ideal and may be dropped everywhere. The remaining equations use $C_{a,b}$
> only for $a\le f$ and $a+b\le f+p$. QED.

The engine works with series in $z$. It inserts $\beta^{a+b}C_{a,b}(z)$ for
$C^\circ_{a,b}$ and $z/\beta^2$ for $\zeta$, by ⟨1⟩6. So ⟨1⟩8 gives
$P_{f,p}(\zeta(z))$ after multiplication by $(f-1)!\,f!\,p!$, or by $(p-1)!$ if
$f=0$.

**⟨1⟩9. Return to powers of $\zeta$.** For a series $F$ and $G(z)=F(\zeta(z))$,

$$
F[\zeta^k]=[z^k]\;G(z)\Bigl(1-\frac{2z\beta'(z)}{\beta(z)}\Bigr)\beta(z)^{2k}.
$$

> **⟨2⟩1.** $\zeta=z\,\beta^{-2}$ has linear coefficient one, so substitution
> preserves residues of formal Laurent series over the rationals. Thus
> $F[\zeta^k]=\operatorname{Res}F\,\zeta^{-k-1}\mathrm d\zeta =\operatorname{Res}G(z)\,\zeta(z)^{-k-1}\zeta'(z)\,\mathrm dz$.
>
> **⟨2⟩2.** Here $\zeta(z)^{-k}=z^{-k}\beta^{2k}$ and
> $\zeta'/\zeta=1/z-2\beta'/\beta$. Insert both. QED.

For $K$ coefficients let $s=\lceil\sqrt K\,\rceil$ and $k=i+sm$ with $0\le i<s$. The
engine stores the products with $\beta^{2i}$ and forms $\beta^{2sm}$ in turn. Each
coefficient is then one inner product.

**⟨1⟩10. Conclude C and P.** The series $C_{f,p}$ from ⟨1⟩5 and $P_{f,p}$ from ⟨1⟩8
and ⟨1⟩9 count diagrams with weight $N^{\text{closed loops}}$. The coefficient of
$z^k$ belongs to $L=k-f+1$ loops.

> A connected diagram with a vertex has $n+f$ fermion edges, of which $2f$ are
> external. With $k$ photon edges between vertices its cycle rank is
> $L=(n-f)+k-n+1$. Without a vertex there is only the free electron. QED.

## N. Closed fermion loops

**⟨1⟩11. Polynomials in $N$.** ⟨1⟩2 to ⟨1⟩9 hold with $N$ as an indeterminate. The
coefficient for $L$ loops is $\sum_{l=0}^Lc_lN^l$, where $c_l\ge0$ is the number of
diagrams with $l$ closed fermion loops.

> **⟨2⟩1.** All steps are identities between sums over diagrams with weight $N^l$.
> The only inverses are those of integers and of series with constant term one.
>
> **⟨2⟩2.** Closed fermion loops share no vertex. They are independent elements of
> the cycle space, which has dimension $L$. So $l\le L$. QED.

Lean uses $N=k+1$ flavours. `Fermion.flavours_card` proves that $l$ closed loops
have $(k+1)^l$ colourings by flavours, and `connections_loops` that the connected
contractions with $k+1$ flavours are those with one flavour, weighted by $(k+1)^l$.
An equation between polynomials that holds for every integer $N\ge1$ holds
identically. This extends the Lean recurrences to $N=0$ and $N=-1$.

**⟨1⟩12. Classes.** With $F(N)=\sum_lc_lN^l$, the numbers of diagrams with an even
and an odd number of closed loops are $\frac12(F(1)\pm F(-1))$. The values
$F(0),\dots,F(L)$ determine every $c_l$. For a prime $q>L$ this also holds modulo
$q$.

> The first claim is the definition of $F$. For the second, Newton's divided
> differences at $0,\dots,L$ divide only by $1,\dots,L$ and give the unique
> polynomial of degree at most $L$. QED.

## Z. Exact integers from residues

**⟨1⟩13. Bound.** Every number returned for at most $L$ loops is at most

$$
M=\frac{(p+2k+f)!}{2^k\,k!},\qquad k=\max(L+f-1,0).
$$

> By ⟨1⟩1 the number of diagrams with $n=p+2k$ vertices is at most the number of all
> contractions divided by $n!$. By ⟨1⟩2 with $N=1$ and rule `All` there are $(n+f)!$
> choices of fermion edges, and ⟨1⟩3 gives the claim for each $k$. The quotient of
> the bounds for $k+1$ and $k$ is $(n+f+1)(n+f+2)/(2k+2)\ge2k+1\ge1$. Classes and
> proper diagrams are parts of this set. QED.

**⟨1⟩14. Reduction is defined.** Let $q>2^{61}$ be prime. All steps can be carried
out modulo $q$, and give the residues of the counts.

> The denominators are products of $2k$ and $k$ for $k<L+f$, of factorials up to
> $(f+p)!$ and, for ⟨1⟩12, of $2,\dots,L$. All factors are far below $q$, since the
> engine accepts $L\le5000$ and $f+p\le24$. Other inverses are those of series with
> constant term one. So the calculation takes place in the rationals with
> denominator prime to $q$, and the results are integers. QED.

**⟨1⟩15. Reconstruction.** The engine takes $m$ distinct primes $q_i$ with
$2^{61}<q_i<2^{62}$ such that $2^{61m}>M$, and one more. The residues modulo
$q_1,\dots,q_{m+1}$ give the count, and the last mixed radix digit is zero.

> This is ⟨1⟩19 of [the quartic proof](quartic-counts.md) with the bound $M$ from
> ⟨1⟩13. The engine stops if the last digit is not zero. QED.

[field.rs](../../src/qed_counts/field.rs) contains the same Montgomery arithmetic
and primality test as the quartic engine. ⟨1⟩20 there proves that no intermediate
value overflows. It relies on the published bound of Sorenson and Webster for the
bases of the test.

## Tests of the implementation

The Rust code is not verified. [The tests](../../tests/qed_counts.rs) compare it
with other ways to obtain the same numbers.

* **Enumeration from the definition.** The test constructs every contraction, tests
  connectedness, cuts every edge and records the number of closed loops. All classes
  agree for both rules, $f\le3$ and $p\le5$, in every order with at most 80,000
  contractions, and with 700,000 in the ignored test.
* **Exact integers.** The electron propagator through 60 loops agrees with the
  recurrence of ⟨1⟩5 without residues.
* **Dyson's equation.** Through 40 loops the chains of proper diagrams give the
  connected electron and photon propagators under `Furry`.
* **Published sequences.** OEIS [A005411](https://oeis.org/A005411),
  [A005412](https://oeis.org/A005412) and [A005413](https://oeis.org/A005413) for
  the propagators, self-energies and vertex under `Furry`.
* **A signed sum.** For $f=1$, $p=2$ and rule `All`, the numbers of proper diagrams
  with an even and an odd number of closed loops differ by $L\binom{2L}L$ for
  $1\le L\le100$. [Part T](qed.md) derives this formula in another way.
* **Another external photon.** See ⟨1⟩16.

**⟨1⟩16. Insertion.** For rule `All`, let a diagram with $n-1\ge1$ vertices receive
one more external photon on a new vertex. Then

$$
C_{f,p+1}[n]=(n-1+f)\,C_{f,p}[n-1],\qquad P_{f,p+1}[n]=(n-1-f)\,P_{f,p}[n-1]
$$

for each number of closed loops, where $[n]$ stands for the number with $n$
vertices.

> **⟨2⟩1.** Remove the vertex of the new photon and join its fermion edges. It is
> not a loop of one vertex, which would be a component. Conversely the vertex can be
> inserted into each of the $n-1+f$ fermion edges. Both preserve connectedness and
> the closed loops.
>
> **⟨2⟩2.** If the edge is external, one of its halves becomes a bridge between two
> vertices. If it joins two vertices, its halves are bridges if and only if it was
> one, and other edges do not change this property. There are $n-1-f$ such edges.
> QED.

This identity does not hold for `Furry`, since insertion changes the parity of a
loop.

## Cost

**⟨1⟩17.** Fix the legs and the number of threads. For one prime and one value of
$N$ the steps through $L$ loops take $O(L^2)$ operations on residues under `Furry`
and $O(L^{5/2})$ under `All`. The number of primes is $O(L\log L)$.

> **⟨2⟩1.** One product or inverse of series with $K=L+f$ terms takes $O(K^2)$
> operations. ⟨1⟩5 to ⟨1⟩8 use a number of them that depends only on the legs. For
> $g$ monomials it is $O(g^3)$, from the $g$ products of polynomials in ⟨1⟩8. ⟨1⟩9
> uses $O(\sqrt K)$ further products under `All`.
>
> **⟨2⟩2.** By ⟨1⟩13 $\log_2M=O(L\log L)$. QED.

`counts` needs two values of $N$ for each prime. Reconstruction of one number is
quadratic in the number of primes. So the total is $O(L^{7/2}\log L)$ under `All`
and $O(L^3\log^2L)$ under `Furry`. `counts_by_closed_loops` needs $L+1$ values of
$N$ and returns $O(L^2)$ numbers, at a total of $O(L^{9/2}\log L)$ and
$O(L^4\log^2L)$. All these are operations on words of 64 bits.

## Relation to earlier work

The derivation above is self-contained apart from the primality bound cited in Z.
Counting diagrams by generating functions is not new. P. Cvitanović, B. Lautrup and
R. B. Pearson, *Number and weights of Feynman diagrams*,
[Phys. Rev. D 18 (1978) 1939](https://doi.org/10.1103/PhysRevD.18.1939), is the
source given by OEIS for the three sequences above.
