# Bounded FIFO orbit search

[Canon.Search](../../lean/Canon/Search.lean) defines `Canon.search` and
`Canon.discoveryEdges`. Search counts distinct states, including the root.
Reaching capacity still permits a scan of every remaining edge to an already
discovered state. After success, a separate pass recovers a replayable tree
from the discovery list.

**Assume** a type with decidable equality, a root $r$, a finite ordered list
$G$ of total state transformations, and a natural budget $B$. Write
$R(x)$ for `Reach G r x` from [Canon.Orbit](../../lean/Canon/Orbit.lean).
The transformations may repeat or fail to be invertible. The orbit may be
infinite. In the signed application, two signs of the same word are distinct
states.

**Prove**

- **S1** If `search G r B = some X`, then $X[0]=r$, $X$ has no duplicates,
  $|X|\le B$, and $x\in X$ iff $R(x)$.
- **S2** `search G r B = none` iff there exists a list $W$ of pairwise
  distinct reachable states with $B<|W|$.
- **S3** If `checkOrbit G r E = some Y`, then search succeeds with a
  permutation of $Y$ iff $|Y|\le B$.
- **S4** If `search G r B = some X`, then there exists an edge list $E$ with
  `discoveryEdges G X = some E` and `checkOrbit G r E = some X`, including
  the order of every state in $X$.

For example, try $+1$ and then $-1$ modulo five from zero. The first
expansion queues $1,4$. Expanding $1$ puts $2$ behind $4$, so $4$ discovers
$3$ next. Budget five returns $[0,1,4,2,3]$. Budget four fails on the fresh
state $3$. The recovered edges are $[(0,0),(0,1),(1,0),(2,1)]$. In the
last pair, parent index $2$ selects state $4$, and generator index $1$
maps it to $3$. Lean examples check both search outcomes and the edge list.

## Proof

Write $D$ for the processed list, $Q$ for the pending queue, $S=D\mathbin{++}Q$
for the discovery list, and $f$ for the remaining fuel. Use zero-based
indices. Write $S_{<j}$ for the first $j$ entries of $S$. Define $P(S)$
(`Search.Parents`) to mean that for every $0<j<|S|$, some $x\in S_{<j}$
and $g\in G$ satisfy $g(x)=S[j]$. The following invariants hold on entry
to `Search.run`.

1. $S$ is duplicate-free, $|S|\le B$, $r\in S$, every member is reachable,
   and $P(S)$ holds (`Search.Valid`).
2. For every $x\in D$ and $g\in G$, $g(x)\in S$.
3. $|D|+f=B$.

`Search.Checked` pairs each computation with a success condition and the
same failure condition, the witness in S2. `Search.Checked.map` allows a
proof to change the success condition while passing any witness through.
The witness exists in the proof. The executable failure value is `none`.

**⟨1⟩1. Scan generators** (`Search.expand_spec`). Fix $x\in D$,
a list $S=D\mathbin{++}Q$ satisfying invariant 1, and remaining generators
$H$ drawn from $G$. On success the scan returns $Q'$ such that
$S'=D\mathbin{++}Q'$ extends $S$ as a prefix, satisfies invariant 1 and
contains $g(x)$ for every $g\in H$. On failure it proves the witness in S2.
Induct on $H$, allowing $Q$ to vary.

> **⟨2⟩1. Empty scan.** Return $Q$. The prefix is unchanged and the
> successor condition is vacuous.
>
> **⟨2⟩2. Repeated state.** Let $g$ be the head of $H$ and $y=g(x)$.
> If $y\in S$, apply the induction hypothesis to the tail with the same
> queue. On success the prefix property keeps $y$ in the result. This
> branch runs before the capacity test.
>
> **⟨2⟩3. New state.** If $y\notin S$, then $x\in D\subseteq S$ gives
> $R(x)$ and `Reach.step` gives $R(y)$. Appending $y$ preserves distinctness
> and reachability (`Search.Valid.fresh`).
>
> - If $|S|<B$, append $y$ at the back of $Q$. The new list still
>   contains $r$ and has length at most $B$. For $j<|S|$ both the state
>   at $j$ and its preceding prefix are unchanged. At $j=|S|$ the prefix
>   is $S$ itself, so $x$ and $g$ witness the new entry. This proves
>   $P(S\mathbin{++}[y])$ (`Search.Parents.snoc`). Apply the induction
>   hypothesis to the tail. Prefix transitivity keeps both $S$ and $y$.
> - Otherwise invariant 1 gives $|S|=B$. The list $S\mathbin{++}[y]$
>   witnesses $B+1$ distinct reachable states. Return `none` immediately.

**⟨1⟩2. Prove the loop contract** (`Search.run_spec`). Induct on $f$.
Given the three invariants, the loop either proves the witness in S2 or
returns a duplicate-free list $X$ extending $S$, of length at most $B$,
with $P(X)$ and membership exactly $R$.

> **⟨2⟩1. Empty queue.** Return $D=S$. Invariant 1 proves distinctness,
> the bound, $P(S)$ and reachability. For the other inclusion, induct on the
> derivation of $R(x)$. The base case uses $r\in S$. In a step the
> predecessor belongs to $D$ by induction, so invariant 2 supplies its
> image under the chosen generator.
>
> **⟨2⟩2. Nonempty queue with zero fuel.** Invariant 3 forces $|D|=B$,
> hence $|S|>B$, contradicting invariant 1. This defensive branch of
> `Search.run` is unreachable.
>
> **⟨2⟩3. Nonempty queue with positive fuel.** Move its head $x$ to
> the end of $D$. This leaves $S$ unchanged and puts $x$ in the new $D$.
> Apply ⟨1⟩1 to all of $G$. A failed scan supplies the required witness.
>
> **⟨2⟩4. Successful scan.** Invariant 1 follows from ⟨1⟩1. Old successors
> remain in the prefix and all successors of $x$ have been included,
> giving invariant 2. Increasing $|D|$ by one and decreasing $f$ by one
> preserves invariant 3. Apply the induction hypothesis. Prefix
> transitivity gives the original prefix in any successful result.

**⟨1⟩3. Initialise and prove S1** (`Search.search_spec`, `search_first`,
`search_exact`). At $B=0$, $[r]$ already witnesses failure by `Reach.refl`.
Otherwise $D=[]$, $Q=[r]$ and $f=B$ satisfy all three invariants.
In particular $P([r])$ is vacuous. Apply ⟨1⟩2. Every successful result
extends $[r]$, so it starts at the root, and retains $P(X)$.
The order follows from the two list operations. Step ⟨1⟩1 appends fresh
states in generator order behind all pending states. Step ⟨1⟩2 always
processes the oldest pending state. At the empty-queue exit, $D$ therefore
records FIFO discovery order.

**⟨1⟩4. Prove S2** (`search_none_iff`). All failures have witnesses by
⟨1⟩1–3. Conversely, suppose $W$ is a witness and search returns $X$.
S1 puts every member of $W$ in $X$. Since $W$ is duplicate-free,
`List.Nodup.length_le_of_subset` gives $|W|\le |X|\le B$, a contradiction.

**⟨1⟩5. Prove S3** (`search_of_checkOrbit`). By
[`checkOrbit_exact`](orbit.md), $Y$ lists every reachable state exactly once.

> **⟨2⟩1.** A permutation has the same length, so S1 gives the bound.
>
> **⟨2⟩2.** Suppose $|Y|\le B$. Any failure witness from S2 would be a
> duplicate-free subset of $Y$, contradicting its length. Search therefore
> returns some $X$. By S1 the two lists have the same members and no
> repetitions, hence are permutations (`List.perm_ext_iff_of_nodup`).

**⟨1⟩6. Recover a single edge** (`Search.findEdge`). For child $y$ at
position $j>0$, scan the indexed prefix $X_{<j}$ in order. At each pair
$(x,p)$, scan $G$ from the beginning for the first index $k$ with
$G[k](x)=y$. Return the first successful $(p,k)$, or `none` if all
parents fail. These finite scans compare states only.

> **⟨2⟩1. Existence** (`Search.findEdge_some`). Suppose $x\in X_{<j}$
> and $g\in G$ satisfy $g(x)=y$. Some index $p$ of the prefix contains
> $x$, so `zipIdx` includes $(x,p)$. At that parent the generator scan
> (`findIdx?`) succeeds because $g$ passes the test. The outer scan
> (`findSome?`) therefore succeeds at this parent or an earlier one.
>
> **⟨2⟩2. Soundness** (`Search.findEdge_spec`). If the result is $(p,k)$,
> the outer scan found $(x,p)$ in the indexed prefix. Thus $p<j$ and
> $X[p]=x$. The inner scan gives a valid index $k$ and $G[k](x)=y$.
> This argument allows repeated generators and multiple possible parents.

**⟨1⟩7. Prove S4** (`discoveryEdges`, `search_discovery`). Assume success.
By ⟨1⟩3 write $X=[r]\mathbin{++}Y$ with $P(X)$. The constructor rejects
an empty input. On this nonempty input it indexes $Y$ from zero, then
uses `mapM` to run ⟨1⟩6 for $(y,i)$ with $j=i+1$, stopping at any failure.

> **⟨2⟩1. Every call succeeds.** For $(y,i)$ in the indexed tail,
> $X[i+1]=Y[i]=y$. Apply $P(X)$ at $i+1$ and the existence result in ⟨1⟩6.
>
> **⟨2⟩2. Preserve positions** (`Search.mapM_success`). If a function
> succeeds on every member of a list, `mapM` returns a list of the same
> length whose entry at each index is the function result at that index.
> Induct on the input. The empty list returns the empty list. For a head
> and tail, success at the head gives entry zero. The induction hypothesis
> gives the tail results, shifted up by one on both sides, and the length
> increases by one. Thus the constructor returns some $E$ with $|E|=|Y|$.
> This includes $E=[]$ when $X=[r]$.
>
> **⟨2⟩3. Build the tree.** For $E[i]=(p,k)$, ⟨2⟩2 identifies the scan
> for $Y[i]$. Soundness in ⟨1⟩6 gives $p<i+1$ and $G[k](X[p])=X[i+1]$. Together
> with $|X|=|E|+1$, the root and distinctness from S1, this gives
> `OrbitTree G r E X`.
>
> **⟨2⟩4. Prove closure and replay.** For $x\in X$ and $g\in G$, S1
> gives $R(x)$, `Reach.step` gives $R(g(x))$, and S1 puts $g(x)$ in $X$.
> This is `OrbitClosed G X`. Apply [`checkOrbit_complete`](orbit.md) to
> the tree and closure to obtain `checkOrbit G r E = some X`.

**⟨1⟩8. QED.** S3 allows arbitrary accepted orders at the same budget
threshold. S4 constructs edges for the particular order returned by search.
For arbitrary input, `discoveryEdges` alone does not test distinctness
or closure. The independent checker performs both checks.

## Cost and scope

Each recursive call in `Search.expand` consumes one generator. Each round
of `Search.run` consumes one unit of fuel, so at most $B$ queue heads are
examined and at most $B|G|$ generator applications occur. On success with
$n$ states the counts are exactly $n$ and $n|G|$. A scan can stop early
on failure. Queue and processed-list appends, concatenation and membership
each cost at most linear time in $B$. With unit-cost state equality,
generator application and natural arithmetic, the list implementation takes
$O(1+(|G|+1)B^2)$ time. These are analytic bounds. The state budget limits
distinct discoveries and gives no bound on the size of an individual state.

For $n\ge 1$ states, `discoveryEdges` builds $n-1$ edges on success. At
position $j$ it takes and indexes a prefix of length $j$, then tries at
most $j|G|$ generator applications. Summing from $1$ to $n-1$ gives at
most $|G|n(n-1)/2$ applications and $O((|G|+1)n^2)$ time under the same
cost assumptions. This pass runs separately from search and consumes no
search fuel. [Replay and closure](orbit.md) have their own cost.

The Lean proofs cover the pure list algorithm. The Rust baseline uses a
queue and a hash table, and records discovery edges. The proofs do not
establish refinement of the Rust implementation, its resource usage, or
the encoding of those edges.
