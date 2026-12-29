# Least words by a search over cosets

The Rust [solver](../../src/coset.rs) never lists an orbit. It walks down
a stabiliser chain, discards cosets whose words are all too large, and
merges cosets exchanged by a symmetry of the input. This proof covers the
algorithm. The answer for one input can also be checked without it, by
[replaying its certificate](coset-replay.md).

## Setting

**Given** a word $x$ with $n$ positions over $m$ labels and a list $S$ of
signed generators. Embed them on $n+m+2$ points as in
[group data](../groups.md#ask-for-the-group-data). Let $G=⟨S⟩$ act on the
right, with $p^{gh}=(p^g)^h$. A label at position $p$ moves with both, so

$$(x^g)_{p^g}=(x_p)^g .$$

A base order lists all points, the two sign points last. $G_k$ fixes the
first $k$ of them, and $O_k$ is the orbit of the next point $b_k$ under
$G_k$. The implementation stores generators $T_k⊆G_k$ with
$T_{k+1}⊆T_k$, and for each point of $b_k^{⟨T_k⟩}$ a representative
in $⟨T_k⟩$ taking $b_k$ to it.

**Claim.** If the node budget suffices, `canonicalise` returns

- **C1.** the lexicographically least word $c$ in $x^G$,
- **C2.** some $t∈G$ with $x^t=c$, and generators of $G_x$,
- **C3.** the orders of $G$ and $G_x$,
- **C4.** sign zero iff $G_x$ has an odd element, else the sign of $t$.

`certify` returns the same data. A budget that is too small gives an
error, never an answer.

C4 follows from C2. The sign is a homomorphism, so $G_x$ has an odd
element iff a generator is odd. If none is, all $t$ with $x^t=c$ agree.

## Complete chains

**⟨1⟩1. Let $V_j≥|O_j|$ for $j≥k$. If $|b_j^{⟨T_j⟩}|=V_j$ for all $j≥k$,
then $⟨T_j⟩=G_j$ for all $j≥k$.**

> **⟨2⟩1.** $⟨T_j⟩⊆G_j$ gives $b_j^{⟨T_j⟩}⊆O_j$. The lengths force
> equality.
>
> **⟨2⟩2.** Take $g∈G_j$. By ⟨2⟩1 some representative $r∈⟨T_j⟩$ has
> $b_j^r=b_j^g$, so $gr^{-1}∈G_{j+1}$. Repeat at the following levels.
> The last quotient fixes every point and is the identity. Hence $g$ is
> a product of elements of $⟨T_i⟩⊆⟨T_j⟩$ with $i≥j$. QED.

**⟨1⟩2. Construction.** Examine Schreier relations from the deepest level
upwards, and insert every nontrivial residue. With no bounds this is the
[proved closure](build-chain.md). A relation at level $k-1$ lies in $G_k$.
Once the hypothesis of ⟨1⟩1 holds for level $k$, it is a product of
stored representatives and has no residue. The implementation then skips
all relations of that level (`Chain::saturate`). QED.

**⟨1⟩3. Bounds from pairs** ([`ceilings`](../../src/coset/ceiling.rs)).
Write $(p,q)∼(p',q')$ if some element of $G$ takes the first pair to the
second. Then

$$|O_k|≤\#\{y\mid (y,y)∼(b_k,b_k),\ (b_j,y)∼(b_j,b_k)\text{ for }j<k\}.$$

If $y=b_k^g$ with $g∈G_k$ then $g$ takes $(b_k,b_k)$ to $(y,y)$ and
$(b_j,b_k)$ to $(b_j,y)$. QED. The orbits of pairs are the components of
the graph with an edge from each pair to its image under each generator.
Inverses are not needed since $G$ is finite. The code keeps the classes
of this comparison as cells and splits them once per base point. A point
outside every cell is alone in its class.

**⟨1⟩4. Bounds for signs.** Suppose the sign bit of every generator is
the sum modulo two of the parities of its permutations of
$\mathcal C_1,…,\mathcal C_l$, where each $\mathcal C_i$ is a $G$-invariant
set of disjoint blocks of ordinary points. Then no element flips the sign
and fixes all ordinary points.

> **⟨2⟩1.** Each parity is a homomorphism on $G$. So is the sign bit.
> They agree with the sum on generators, hence on $G$. An element fixing
> all ordinary points fixes every block and has bit zero.
>
> **⟨2⟩2. The sets used are invariant.** Take an orbit of pairs as the
> edges of a graph. Every $g∈G$ is an automorphism of the graph and
> permutes its components, the blocks. All blocks in one orbit meet the
> same orbits of points. The least of these names a set of blocks that
> $G$ preserves. The least *point* of a block would not do, since it can
> belong to different orbits for two exchangeable blocks.
>
> **⟨2⟩3.** Elimination over $\mathbb F_2$ decides whether the vector of
> signs lies in the span of the parity vectors. If so, use the bound 1 at
> the first sign point. Otherwise use 2, the number of sign points. QED.

Only 64 block systems are tried. Missing one costs time, not correctness,
because the closure then runs to its end.

## Changing the base

The search chooses its base as it goes. `promote` moves $p=b_f$ in front
of $b_a$ for some $a<f$. Assume the chain is complete.

**⟨1⟩5. If $G_a$ fixes $p$,** all pointwise stabilisers stay the same,
and level $f$ was trivial. Only the numbering changes.

**⟨1⟩6. The tables also stay valid under three conditions**
(`Chain::commutes`), where $D$ is the set of stored generators that
first move $b_f$.

- **(i)** Every stored generator that first moves one of
  $b_a,…,b_{f-1}$ fixes $p$.
- **(ii)** Every element of $D$ fixes $O_a∪⋯∪O_{f-1}$ pointwise.
- **(iii)** Every representative at levels $a,…,f-1$ fixes $p$.

The new groups are $G_a$ for $p$, then $(G_j)_p$ for $b_j$ with
$a≤j<f$. Later ones are unchanged.

> **⟨2⟩1. Representatives.** Each $g∈G_j$ is $hr_{f-1}⋯r_j$ with
> $h∈G_f$ and representatives $r_i$. By (iii) $g$ fixes $p$ iff $h$ does,
> so $|(G_j)_p|=|G_{f+1}|\prod_{i=j}^{f-1}|O_i|$. The orbit–stabiliser
> law gives $|p^{G_j}|=|O_f|$. As $p^{G_f}⊆p^{G_j}$ the two are equal,
> and the table of level $f$ serves for $p$ under $G_a$. The
> representatives at level $j$ lie in $(G_j)_p$ by (iii) and reach $O_j$.
> The orbit of $b_j$ under $(G_j)_p⊆G_j$ cannot be larger.
>
> **⟨2⟩2. Generators.** Set $T'_j=T_j∖D$. This is the new list for $b_j$.
> It lies in $(G_j)_p$ by (i). Show $⟨T'_j⟩=(G_j)_p$ by downward induction
> from $T'_f=T_{f+1}$. By (ii) removing $D$ does not alter the orbit of
> $b_j$, which is still $O_j$. Given $g∈(G_j)_p$ choose $h∈⟨T'_j⟩$ with
> $b_j^h=b_j^g$. Then $gh^{-1}∈(G_{j+1})_p=⟨T'_{j+1}⟩⊆⟨T'_j⟩$. For $p$
> itself all of $T_a$ remains in use. QED.

**⟨1⟩7. Otherwise the levels from $a$ on are rebuilt.** Sift the old
generators and then products of independent uniform representatives of the
old levels. All lie in $G_a$. Stop when the product of the new orbit
lengths is $|G_a|$, the product of the old ones. No new orbit exceeds its
final length, so equality of the products gives equality of all lengths,
and ⟨1⟩1 applies. The comparison is exact. After 128 samples in a row
without a residue, run the closure of ⟨1⟩2 instead. Each residue
lengthens an orbit, so the loop terminates for every random sequence.
Randomness affects the time and the choice of representatives only. QED.

## Bounds on a coset

A node at depth $d$ stands for the coset $tJ$, where $J$ fixes the base
points of the first $d$ nontrivial levels. Write $w=x^t$. Its words are
$w^h$ with $h∈J$. Let $T(v)$ be the least point in $v^J$, and

$$ℓ_p=\min\{T(w_q)\mid q∈p^J\}.$$

**⟨1⟩8.** $ℓ_p≤(w^h)_p$ for all $h∈J$ and all $p$. The label at $p$ is
$(w_q)^h$ with $q=p^{h^{-1}}$. It is at least $T(w_q)$. If $ℓ$ exceeds
$c$ at the first difference, every word of the coset exceeds $c$, since
its first difference from $c$ comes no later and is an increase. QED.

**⟨1⟩9. Order of the base.** The base points follow the current
incumbent word $c$. After position $0$ comes the least label that $J$ can
put there, then position $1$, and so on. Points that $J$ fixes need no
level. Let $J$ fix positions $0,…,e-1$ and the labels $c_0,…,c_{e-2}$.
If $ℓ$ agrees with $c$ before some $p<e$ and $ℓ_p<c_p$, the coset has a
word below $c$.

For $i<p$ position $i$ is fixed, so $ℓ_i=T(w_i)=c_i$. As $J$ fixes $c_i$
it follows that $w_i=c_i$ and these labels never change. At $p$ some
$h∈J$ gives the label $T(w_p)=ℓ_p<c_p$. QED.

## The search

A child of the node $(d,t)$ belongs to a point $P=b^r$ in the orbit of
the next base point $b$, with representative $r$. It is the coset
$tr^{-1}J'$ of all $th$ with $h∈J$ and $P^h=b$. The children partition
the node.

**⟨1⟩10. Children can be merged by symmetries of the input.** Let $k∈G_x$
and suppose $z=t^{-1}kt$ fixes the earlier base points. Then the children
at $P$ and $P^z$ have the same words. For $P^h=b$ we have
$(P^z)^{z^{-1}h}=b$, and $tz^{-1}h=k^{-1}th$ gives the same word as $th$.
QED. This also holds along chains of such symmetries.

**⟨1⟩11. Excluding a node that is off the path.** `probe` returns
*worse* only if all words of the node exceed $c$.

> **⟨2⟩1.** A repeated word $w$ at the same depth has the same coset of
> words $w^J$, already excluded.
>
> **⟨2⟩2.** If $J$ fixes $w$, that is the only word. It is compared.
>
> **⟨2⟩3.** Suppose the base point is a label. Then $J$ fixes the
> position $p$ before it, and the label is $c_p=T(w_p)$ since the node
> passed its bound. Only the child at $P=w_p$ puts $c_p$ there. Every
> other child has a larger label at $p$ and equal ones before. Examine
> the one child.
>
> **⟨2⟩4.** If the base point is a position, examine one child in each
> class of ⟨1⟩10. Bounds dispose of a child by ⟨1⟩8, recursion of the
> others by induction on the depth, which is at most the length of the
> base. QED.

It returns *equal* with $k=ts^{-1}∈G_x$ if $x^t=x^s$ for a node $(d,s)$
of the path or for the incumbent. It returns *better* with a node that
contains a smaller word, either a leaf or by ⟨1⟩9.

**⟨1⟩12. Settling the path.** The path is a sequence of nodes
$(d,t_d)$ from $(0,1)$ to a leaf with word $c$, each a child of the last.
Levels are settled from the leaf up. Let $K_d$ consist of the $k∈G_x$ for
which $t_d^{-1}kt_d$ fixes the first $d$ base points, and let $F$ be the
list of known symmetries. After level $d$ is settled,

- **(a)** $c$ is the least word of $(d,t_d)$,
- **(b)** $F∩K_d$ generates $K_d$,
- **(c)** the recorded length at $d$ is the orbit length of $K_d$ on the
  point $P$ of the path's child, transported by $t_d$.

> **⟨2⟩1. At the leaf** $J$ fixes $c$. Its generators, conjugated by
> $t^{-1}$, are added to $F$ and generate the group $K$ there.
>
> **⟨2⟩2. (a)** Each other child is excluded by ⟨1⟩8 or ⟨1⟩11, merged
> with an excluded child, or merged with the child on the path. A label
> level needs no work by ⟨1⟩11.⟨2⟩3. Apply (a) one level down.
>
> **⟨2⟩3. An equal word merges two classes.** Let the examined child at
> $P'$ contain $t'$ and the path's child at $P$ contain $s$, with
> $x^{t'}=x^s$ and $k=t's^{-1}$. Both $t_d^{-1}t'$ and $t_d^{-1}s$ fix the
> earlier base points, and they take $P'$ and $P$ to $b$. So
> $t_d^{-1}kt_d$ takes $P'$ to $P$, and the class of $P'$ joins the class
> on the path. One pass over the children is enough.
>
> **⟨2⟩4. (b), (c)** Take $k∈K_d$ and set $z=t_d^{-1}kt_d$. The child at
> $P^z$ contains $c$ by ⟨1⟩10, so it was not excluded. Hence it is in the
> class of $P$, and some $f∈⟨F∩K_d⟩$ has the same effect on $P$. Now
> $kf^{-1}∈K_{d+1}$, which $F∩K_{d+1}⊆F∩K_d$ generates. The class of $P$
> is therefore its whole orbit under $K_d$. QED.

**⟨1⟩13. Termination.** A better node replaces the end of the path, and
a greedy descent below it finishes at a leaf.

> **⟨2⟩1. The levels above the node still follow the new incumbent.**
> Each of them concerns a position or a label fixed below it. The parent
> passed its bound, so by the argument of ⟨1⟩9 the labels fixed there are
> those of $c$. The new word keeps them. In particular no level above
> concerns the label at the position $p$ of ⟨1⟩9, where the words differ.
>
> **⟨2⟩2. The new leaf has a smaller word.** This is clear if the node was
> a leaf. Otherwise $J$ fixes the positions up to $p$ and the labels
> before $p$. So the descent next comes to the label at $p$. If $J$ moves
> $w_p$, a level there chooses its least image $ℓ_p$. If not, $w_p=ℓ_p$.
> Later levels keep this label, and $ℓ_p<c_p$.
>
> **⟨2⟩3.** The incumbent decreases strictly in a finite orbit. $F⊆G_x$
> stays valid. Exclusions refer to the old $c$ and are forgotten. QED.

**⟨1⟩14. C1–C3.** At the root $J=G$, $t_0=1$ and $K_0=G_x$. Use (a) and
(b) for C1 and C2. The product of the lengths in (c), times the order of
the leaf's residual group, is $|G_x|$. The chain gives $|G|$. QED.

## Certificates

**⟨1⟩15.** `certify` fixes the final base order and rebuilds the chain
from $S$ with the known lengths, recording how each stored generator
arises. A second search uses these representatives and starts from the
known $t$ and $F$. By ⟨1⟩12 it meets no better word. On the base
$b_i^{t^{-1}}$ the group of level $i$ is $K_i$, so by ⟨1⟩12(b) the list
$F$ needs no further generators there. This gives the stabiliser chain.
A split lists the examined children and a spanning forest of the
symmetries in ⟨1⟩10. Children discarded by their bound are omitted, and
the reader compares the bounds. QED.

## Labels that cannot occur

**⟨1⟩16.** Leave out each label that no generator moves and $x$ does not
contain. $G$ preserves the set of the others, so no reachable word
contains a label left out. The increasing renumbering of the others
commutes with $G$ and preserves the order of words. The omitted points
are fixed, so the group is unchanged. Certificates restore the original
numbers. QED.

## Cost

A chain takes $4(n+m')\sum_k|O_k|$ bytes for its representatives, where
$m'$ counts the labels kept. That is cubic for a full symmetric group.
The table for ⟨1⟩3 has one entry per ordered pair of moved points. It is
built once the relations examined have cost about as much. The number of
nodes has no polynomial bound. It is small when the classes of ⟨1⟩10 are
large or the bounds are tight, and can be exponential for a large rigid
structure with weak local distinctions.
