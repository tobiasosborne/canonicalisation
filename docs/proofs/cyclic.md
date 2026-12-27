# One generator needs only a return test

**Module** [Canon.Cyclic](../../lean/Canon/Cyclic.lean). Names below are in
`Canon.Cyclic` unless qualified. `walk g r B` follows a single generator
from the root. It compares each successor with the root and never searches
the list of earlier states.

**Assume** a type with decidable equality, a total map $g$, a root $r$
and a natural budget $B$. Write $R(a)$ for `Reach [g] r a`. Assume
`InjectiveOnReach g r`, meaning that $R(a)$, $R(b)$ and $g(a)=g(b)$ imply
$a=b$. The forward orbit may be infinite.

**Prove**

- **C1** A successful result $X$ is a simple cycle in step order, beginning
  at $r$ and ending just before its first return. It lists exactly the
  reachable states and has length at most $B$.
- **C2** For $n=|X|$, `edges n` lists $(i,0)$ for $0\le i<n-1$ in increasing
  order. `checkOrbit [g] r (edges n)` reconstructs $X$ exactly.
- **C3** Failure occurs iff some list of more than $B$ distinct reachable
  states exists. For every budget the entire result equals `search [g] r B`,
  including discovery order.
- **C4** For a valid signed problem with one generator, failure is exactly
  `OverBudget`. On success the ordinary extractor produces a certificate
  accepted by `verify`.

For example, take one position, the label cycle $0\mapsto1\mapsto2\mapsto0$
and a negative sign. From input $[1]$ the states, abbreviated by signed
labels, are

$$
  1^+,\ 2^-,\ 0^+,\ 1^-,\ 2^+,\ 0^- .
$$

The fourth state has the original word and the opposite parity. The next
step after the sixth state returns to $1^+$. Budget five fails and six
succeeds. The least word $[0]$ has both signs, witnessed by two and five
applications of generator zero. The Lean examples check both budgets,
the exact list and the extracted cancellation claim.

## Proof

Write $P$ for the prefix before the current state $x$ and $S=P\mathbin{++}[x]$.
Let $g[P]$ denote the list obtained by applying $g$ to each entry of $P$,
preserving order. The `Path` invariant says

$$
  S=[r]\mathbin{++}g[P],\qquad S\text{ is duplicate-free},\qquad
  \forall a\in S,\ R(a).
$$

**⟨1⟩1. A successor different from the root is fresh** (`Path.fresh`).
Assume the invariant and $g(x)\ne r$. If $g(x)\in S$, the list equation
gives some $a\in P$ with $g(a)=g(x)$. Both predecessors are reachable.
Injectivity gives $a=x$, contradicting distinctness of $P\mathbin{++}[x]$.
This rules out a repeat even at the current state.

**⟨1⟩2. Establish the two possible transitions.**

> **⟨2⟩1. Extension** (`Path.extend`). If $g(x)\ne r$, take $P'=S$ and
> $x'=g(x)$. Appending $[g(x)]$ to the list equation gives
> $P'\mathbin{++}[x']=[r]\mathbin{++}g[P']$. Step ⟨1⟩1 gives distinctness
> and `Reach.step` gives $R(x')$.
>
> **⟨2⟩2. Return** (`Path.close`). If $g(x)=r$, put $Y=g[P]$. Then
> $S=[r]\mathbin{++}Y$ and $g[S]=Y\mathbin{++}[r]$. These equations and
> distinctness are `IsCycle g r S`. Thus each nonfinal state leads to its
> immediate successor and the final one leads back to the root. Distinctness
> excludes any earlier return.

**⟨1⟩3. Prove the loop contract** (`run_spec`, `walk_spec`, `walk_cycle`).
`run` stores $P$ in reverse order. Remaining fuel $f$ includes the current
state, so $|P|+f=B$. Induct on $f$ with the `Path` invariant. The two
outcomes of `Result` are a cycle of length at most $B$ or a witness to
exhaustion.

> **⟨2⟩1. Zero fuel.** Here $|P|=B$. The invariant supplies $S$ with
> exactly $B+1$ distinct reachable states. Return `none`. The witness
> exists in the proof alone.
>
> **⟨2⟩2. Positive fuel.** Compute $g(x)$. If it equals $r$, return $S$
> by reversing the accumulated list. `Path.close` from ⟨1⟩2 gives the cycle and
> $|P|+1\le B$ gives the bound. This test still runs when $f=1$, so
> closing a cycle at capacity succeeds without charging another state.
>
> **⟨2⟩3. Otherwise**, apply `Path.extend` from ⟨1⟩2, prepend $x$ to the
> reversed prefix and decrease $f$ by one. The count is unchanged. Apply
> the induction hypothesis. Every recursive call decreases fuel, proving
> termination.
>
> **⟨2⟩4. Initialise** with $P=[]$, $x=r$ and $f=B$. The list equation
> and distinctness are immediate and `Reach.refl` gives reachability.
> At $B=0$ the witness is $[r]$. If $g(r)=r$, any positive budget
> returns $[r]$ with no discovery edges.

**⟨1⟩4. Prove C1 and C2** (`IsCycle.checked`, `walk_checked`, `walk_exact`).
Let $X=[r]\mathbin{++}Y$ be the cycle from ⟨1⟩3.

> **⟨2⟩1. Tree.** There are $|Y|$ edges. At index $i<|Y|$, edge $(i,0)$
> has parent $i<i+1$. The rotation equation gives $g(X[i])=Y[i]=X[i+1]$.
> The root, distinctness and length from ⟨1⟩3 complete `OrbitTree`.
>
> **⟨2⟩2. Closure and coverage.** Every image belongs to
> $Y\mathbin{++}[r]$, hence to $X$. This is `OrbitClosed`, including the
> final transition omitted from the tree. Apply
> [`checkOrbit_complete` and `checkOrbit_exact`](orbit.md) for replay
> in the given order and membership equivalent to $R$.

**⟨1⟩5. Prove the failure criterion** (`walk_none_iff`). Step ⟨1⟩3 gives
a witness on failure. Conversely, if $W$ witnesses exhaustion and the walk
succeeds, ⟨1⟩4 puts every member of $W$ in $X$. Distinctness of $W$ gives
$|W|\le |X|\le B$ by `List.Nodup.length_le_of_subset`, a contradiction.

**⟨1⟩6. The chain is forced** (`edges_unique`). Consider any discovery tree
for $[g]$. Prove by strong induction on edge index $i$ that edge $i$ is
$(i,0)$. The generator index must be zero and the parent $p$ satisfies
$p\le i$. If $p<i$, the induction hypothesis gives edge $(p,0)$ at index
$p$. Then states $p+1$ and $i+1$ are both $g(X[p])$, contradicting tree
distinctness. Hence $p=i$. The tree length fixes the number of edges.
This argument uses only the tree conditions.

**⟨1⟩7. Finish C3** (`walk_eq_search`). Use the [FIFO theorems](search.md).

> **⟨2⟩1. Failure.** Step ⟨1⟩5 and `search_none_iff` give the same criterion.
>
> **⟨2⟩2. Success.** By ⟨1⟩4 and `search_of_checkOrbit`, search returns a
> permutation of $X$. Its length is therefore $|X|$. By `search_discovery`
> it has an accepted tree, which by ⟨1⟩6 uses exactly `edges X.length`.
> The same checker call returns both lists, so they agree at every index.

**⟨1⟩8. Prove C4** (`step_injective`, `step_none_iff`, `step_verified`).
Let the valid problem have generator list $[h]$ and root $(w,\mathrm{false})$.
Take $g$ to be `Generator.step h`. The [action](action.md) sends $(u,b)$ to
$(v,b\oplus h.\mathrm{negative})$, where $v[i]=q[u[p[i]]]$ for the
position permutation $p$ and label permutation $q$.

> **⟨2⟩1.** By `Problem.Valid.reachable` the word in each reachable
> predecessor is valid. `Generator.Valid.step_injective` cancels the full
> signed step. In particular, equality with the root tests both word
> and parity.
>
> **⟨2⟩2.** Apply ⟨1⟩5 with this injectivity to obtain `OverBudget` exactly
> on failure. On success ⟨1⟩4 and `checkOrbit_iff` supply the tree and
> closure for the problem's own steps. Apply
> [`Extract.extract_verified`](extract.md) to obtain the accepted certificate,
> including the lexicographic minimum and paths for its attained signs.

**⟨1⟩9. QED.** Steps ⟨1⟩3–4 give C1–C2, ⟨1⟩5–7 give C3 and ⟨1⟩8 gives C4.

## Checks and cost

Injectivity matters. The constant map $g(a)=1$ from root $0$ enters a
cycle at $1$. Budget two suffices for FIFO search, but the root never
returns. A Lean example checks this discrepancy. Other examples reject
a repeated parent in a three-cycle and a missing edge for a negative
identity on the empty word.

A successful walk of $n$ states takes $n$ applications and $n$ root tests,
including the closing step. Failure takes $B$ of each. With unit-cost
steps, equality and natural arithmetic, the walk takes $O(1+B)$ time.
The Lean model retains the reversed output prefix, using $O(B)$ state
references, and builds $n-1$ index pairs on success. A streaming producer
can update the [minimum](extract.md) on each discovery and keep only a
constant number of words alongside the edges. These are analytic counts.
The theorems cover the pure Lean definitions. Rust implementation
correspondence, allocation and independent verifier costs are outside them.
