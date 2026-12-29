# Streaming signatures without gaps

[Lean proof](../../lean/Canon/Successor.lean) ·
[Rust iterator](../../src/paired.rs) ·
[Independent enumeration](partitions.md)

**Assume** a partition is a nonincreasing list of positive integers with
sum $n$. Order these lists lexicographically. Starting with $[n]$ for
$n>0$ and the empty list for zero, emit the pending partition. Find the
last part $a>1$. If there is none, finish. Otherwise write the suffix as
$a,1,\ldots,1$ with $t$ ones. Replace $a$ by $b=a-1$ and fill $t+1$
using as many copies of $b$ as fit and then any positive remainder.

For example, the step after $[5,3,1,1,1]$ is $[5,2,2,2]$.

**Claim** Every partition is emitted exactly once in descending order.

**⟨1⟩1. Prove the greedy fill is greatest** (`fill_spec`).

> **⟨2⟩1.** For a positive bound $b$ and total $s$, the quotient and
> remainder give positive entries at most $b$ in descending order,
> summing to $s$. For $s=0$ this gives the empty list.
>
> **⟨2⟩2.** The first entry, when present, is $\min(b,s)$.
> Any competitor with a smaller first entry is smaller. A competitor
> with the same first entry leaves a strictly smaller total. Induction
> on the remaining total proves maximality.

**⟨1⟩2. Prove the next step is immediate** (`step_at_pivot`,
`step_spec`, `no_between`).

> **⟨2⟩1.** The replacement conserves the sum and keeps every new
> entry at most $b$. It is a valid partition strictly below the input.
>
> **⟨2⟩2.** A smaller partition cannot first differ after the pivot.
> There the remaining suffix consists of ones, already least for its
> total. If the first change comes earlier, the competitor is smaller
> than the step. At the pivot its largest possible changed entry is
> $b$. With that choice ⟨1⟩1 gives the greatest remaining suffix.
>
> **⟨2⟩3.** Without a pivot the entire list consists of ones. It is
> least, including the empty case (`step_none_iff_replicate`).

**⟨1⟩3. Prove exhaustion.** The number of strictly smaller partitions
is finite and decreases at each successful step. By induction on that
number, starting at $p$ emits exactly the partitions at most $p$
(`mem_run`). The initial state is greatest (`le_first`). Strict descent
gives no repetitions. Thus the output is a permutation of the independent
recursive enumeration (`signatures_nodup`, `signatures_perm`). QED.

The rank used in this termination argument is absent from the Rust loop.
The iterator holds one pending partition and spends linear time in the
current and following lengths per emitted list.
