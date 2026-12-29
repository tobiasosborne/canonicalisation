# How many labelled wirings does a shape represent?

[Lean proof](../../lean/Canon/WiringOrbit.lean) ·
[Counting code](../../src/paired.rs) ·
[Paired wirings](../paired.md)

**Assume** $n$ unordered pairs at each of two distinguished boundaries.
Let $B$ be the group preserving one pairing. Write $b=2^n n!$ for
its order. The group $B\times B$ acts on bijections of the $2n$ ports.
Let $p$ be a partition of $n$ and $m_k$ its multiplicities. Put

$$
 s(p)=\prod_k(2k)^{m_k}m_k!.
$$

**Claim** The number of labelled wirings of signature $p$ is
$b(b/s(p))$. In particular the inner division is exact. The sum over
all partitions is $(2n)!$.

**⟨1⟩1. Identify the fibres** (`cosetBij`, `orbitBij`).

> **⟨2⟩1.** Choose a wiring $w$ of signature $p$. Such a wiring exists
> by the [signature range theorem](wiring.md). Exactly the wirings with
> that signature are reachable.
>
> **⟨2⟩2.** Choose a move $t_v$ to each target $v$. A move $g$ reaches
> $v$ exactly when $g t_v^{-1}$ fixes $w$. Thus the moves split as
> pairs $(v,h)$ with $h$ in the stabiliser, via $g=h t_v$.
>
> **⟨2⟩3.** By the [cycle calculation](paired.md) the second factor has
> size $s(p)>0$. Counting the pairs yields $|\mathrm{Orb}(w)|s(p)=b^2$
> (`orbit_size`).

**⟨1⟩2. Divide before multiplying** (`stabiliser_dvd_boundary`).

> **⟨2⟩1.** Pull the right partner involution back along $w$. A left
> boundary permutation conjugates this involution to another matching.
> Its stabiliser consists precisely of the permutations preserving both
> named matchings.
>
> **⟨2⟩2.** A left permutation preserving the two matchings forces the
> right move by conjugation through $w$. Conversely this forced move
> preserves pairs. Thus the stabiliser in ⟨2⟩1 has the same size $s(p)$.
>
> **⟨2⟩3.** Apply the fibre argument of ⟨1⟩1 to this action of $B$.
> It gives $s(p)\mid b$. Consequently $b^2/s(p)=b(b/s(p))$
> (`orbitCount_mul_div`). Dividing $b$ by the factors of $s(p)$ one by
> one is exact in any order, since the unprocessed product divides the
> current quotient.

**⟨1⟩3. Sum the disjoint fibres.** Every labelled bijection has a unique
signature. Filtering the partition list by any predicate therefore
keeps exactly the corresponding labelled wirings, counted once each
(`filtered_raw_size`). The constantly true predicate keeps all $(2n)!$
bijections (`orbitCount_sum`). This includes $n=0$, with one empty wiring.
QED.

These counts concern unsigned labelled wirings. A negative stabiliser may
force a coefficient to vanish without removing a single labelled wiring.
