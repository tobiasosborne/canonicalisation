# Orbit certificates

**Module** [Canon.Orbit](../../lean/Canon/Orbit.lean) · **Checker** `Canon.checkOrbit`

**Assume** a state type with decidable equality, a root $r$, a finite list
$G$ of total state transformations, and a finite list $E$ of pairs of natural
numbers. Indices start at zero. An indexed equation requires the lookup to
succeed. Write $R$ for the least set containing $r$ and closed under every
$g \in G$ (`Reach.refl`, `Reach.step`).

**Define** $T(E,X)$ (`OrbitTree`) by the following four conditions.

1. $X[0]=r$.
2. The entries of $X$ are pairwise distinct.
3. $|X|=|E|+1$.
4. For every $E[i]=(p,k)$, we have $p<i+1$, $G[k]$ exists, and
   $X[i+1]=G[k](X[p])$.

Write $C(X)$ (`OrbitClosed`) for $\forall x\in X,\ \forall g\in G,\ g(x)\in X$.
The certificate supplies only $E$. The checker computes $X$.

**Prove**

- **O1** `checkOrbit G r E = some X` iff $T(E,X)\land C(X)$.
- **O2** On acceptance, $X$ lists each element of $R$ exactly once and has
  no other entries.

## Proof

**⟨1⟩1. Establish the replay invariant** (`replay_iff`, private).
For any list $S$ of $s$ distinct states and remaining edges $F$,
`replay G F S = some X` iff all the following hold.

- $S$ is a prefix of $X$, $X$ is distinct, and $|X|=s+|F|$.
- For each $F[j]=(p,k)$, $p<s+j$, $G[k]$ exists, and
  $X[s+j]=G[k](X[p])$.

**Proof** by induction on $F$, generalizing $S$.

> **⟨2⟩1. Prefix facts.** Lookups below $s$ agree in $S$ and every extension
> (`prefix_lookup`). Thus $S$ extended by $y$ is a prefix of $X$ iff $S$ is
> a prefix and $X[s]=y$ (`prefix_snoc`). In the reverse direction, split
> $X$ after $S$. The lookup forces the suffix to begin with $y$. The extended
> prefix is distinct iff $S$ is distinct and $y\notin S$ (`nodup_snoc`),
> since the only new pairs involve $y$.
>
> **⟨2⟩2. Empty list.** Replay returns $S$. The edge condition is vacuous.
> A prefix of the same length as $X$ equals $X$.
>
> **⟨2⟩3. Inductive step, forward.** Let $F$ begin with $(p,k)$ and have
> tail $D$. Success requires both lookups $x=S[p]$ and $g=G[k]$, so $p<s$.
> Replay checks $y=g(x)\notin S$ and recurses on $D$ with $S'$ formed by
> appending $y$. By ⟨2⟩1, $S'$ is distinct. The induction hypothesis gives
> a distinct $X$ extending $S'$ with length $(s+1)+|D|=s+|F|$.
> By ⟨2⟩1, $X[p]=x$ and $X[s]=y$, proving the first edge equation.
> Tail edge $j$ has destination $(s+1)+j=s+(j+1)$, as required.
>
> **⟨2⟩4. Inductive step, reverse.** Assume the invariant's right side.
> The first edge gives $p<s$, a valid $G[k]$, and $X[s]=G[k](X[p])$.
> By ⟨2⟩1 the replay lookups therefore produce $y=X[s]$. The extension
> $S'$ is a prefix of the distinct list $X$, hence distinct, so the freshness
> check succeeds. The length and tail equations transfer to $S',D$ by the
> same index identities as in ⟨2⟩3. The induction hypothesis gives successful
> replay of $D$ returning $X$.

**⟨1⟩2. Prove O1** (`checkOrbit_iff`, `checkOrbit_complete`).
Take $S=[r]$ and $F=E$ in ⟨1⟩1. The prefix condition becomes $X[0]=r$
and $s=1$, giving exactly $T(E,X)$. The final filter keeps $X$ iff its two
nested universal tests succeed. Decidable membership turns these tests into
$C(X)$ (`List.all_eq_true`, `decide_eq_true_eq`). This proves both
directions, including acceptance of every closed tree in its given order.

**⟨1⟩3. Every listed state is reachable** (`OrbitTree.reachable`).
Assume $T(E,X)$. Use strong induction on an index $q<|X|$.

> **⟨2⟩1.** At $q=0$, the state is $r\in R$ by `Reach.refl`.
>
> **⟨2⟩2.** At $q=i+1$, the length equation gives $i<|E|$. The corresponding
> edge supplies a parent $p<q$ and generator $g\in G$ with $X[q]=g(X[p])$.
> The induction hypothesis gives $X[p]\in R$. Apply `Reach.step`.

**⟨1⟩4. Every reachable state is listed.** Assume acceptance. By ⟨1⟩2,
$X$ contains $r$ and satisfies $C(X)$. Induct on the derivation of `Reach`.
The base case uses $X[0]=r$. In the step case the predecessor belongs to $X$
by induction, so closure puts its image in $X$.

**⟨1⟩5. QED for O2** (`checkOrbit_exact`). Use ⟨1⟩2 for distinctness and
the tree, ⟨1⟩3 for one inclusion and ⟨1⟩4 for the other.

## Cost and scope

Let $n=|E|+1$ and $m=|G|$. A successful run uses $n-1$ generator applications
in replay and $nm$ in closure. List lookups, freshness checks and appends take
$O(n^2+nm)$ time in replay. Closure uses at most $mn^2$ state comparisons.
With unit-cost indexing arithmetic, state equality and generator application,
the total time is $O((m+1)n^2)$. The checker retains $O(n)$ state references.
The certificate stores $n-1$ index pairs. No transition table is required.

For signed states, equality includes the sign. Any discovery order with earlier
parents is allowed. The theorem concerns forward reachability and requires no
inverse or finiteness assumption on the state space. By O2, if $R$ is infinite,
no certificate can be accepted. Rejection concerns the supplied certificate alone.
