# Counting partitions for twenty ports

**Module** [Canon.Partitions](../../lean/Canon/Partitions.lean). All local
names below are in `Canon.Partitions`.

**Assume** $n$ is a natural number. Write $P_n(p)$ for `IsPartition n p`.
The list $p$ sums to $n$, each earlier entry is at least each later entry,
and all entries are positive. Write $m_k(p)$ for the number of occurrences
of $k$ in $p$. Define

$$
B_n=2^n n!, \qquad D(p)=\prod_{k \in \operatorname{supp}(p)} (2k)^{m_k(p)}m_k(p)!.
$$

The support contains each distinct part once. The empty product is one.

**Prove**

- **P1** `partitions n` lists exactly the $p$ satisfying $P_n(p)$, once each.
- **P2** Doubling parts puts partitions of $n$ in bijection with all-even
  partitions of $2n$. At ten the four counts for all partitions, all-even
  partitions, singletons and all-even singletons are $42,7,1,1$.
- **P3** `stabilizerOrder` computes $D$. For every partition of ten,
  $D(p)$ divides $B_{10}^2$, and the sum of the 42 quotients is $20!$.

**Scope.** These are facts about lists and natural numbers. Interpreting
them as wiring counts in [gate 6](../plan.md#6-classify-twenty-port-wirings)
requires separate proofs that the component sizes classify the orbits,
that one component means connected, that the sign test is exactly evenness
of every part, and that the acting group and stabiliser have orders $B_n^2$
and $D(p)$. The sum in P3 checks the arithmetic independently of those
claims. It includes the partitions rejected by the sign test.

## Enumeration

**⟨1⟩1. Remove a head** (`isPartition_cons`, `IsPartition.le_total`).
For $p=k::t$, $P_n(p)$ holds iff $0<k\le n$, $P_{n-k}(t)$ holds and every
entry of $t$ is at most $k$. The sum gives $k+\sum t=n$. The order condition
splits into comparisons with the head and comparisons within the tail.
Positivity splits in the same way. In particular every entry is at most $n$.

**⟨1⟩2. Establish the bounded enumeration invariant** (`bounded`,
`mem_bounded`, private). Let $E(n,b)$ be the output with largest permitted
part $b$. Prove $p\in E(n,b)$ iff $P_n(p)$ and every part is at most $b$.

> **⟨2⟩1. Termination.** Induct on $n+b$, the measure checked for `bounded`.
> Including $b>0$ decreases $n$ by $b$. Excluding it decreases $b$ by one.
>
> **⟨2⟩2. Boundary cases.** At $n=0$, positivity forces the empty list,
> so the output is `[[]]`. At $n>0,b=0$ no positive head is possible. For
> $b>n>0$, ⟨1⟩1 bounds all parts by $b-1$, so return $E(n,b-1)$.
>
> **⟨2⟩3. Soundness for $1\le b\le n$.** Prepend $b$ to every member
> of $E(n-b,b)$ and append $E(n,b-1)$. By induction the first tails have
> sum $n-b$ and obey the bound $b$. Apply ⟨1⟩1. Every member of the second
> list already satisfies the goal by induction.
>
> **⟨2⟩4. Completeness.** A partition of positive $n$ has a head. If the
> head is $b$, ⟨1⟩1 and induction put its tail in $E(n-b,b)$. This permits
> another copy of $b$. Otherwise the head and everything after it are at
> most $b-1$, so induction puts the whole partition in the second list.

**⟨1⟩3. Exclude duplicates** (`nodup_map`, `bounded_nodup`, private).
Use the induction of ⟨1⟩2. The boundary cases are immediate. Prepending $b$
is injective, so distinct tails remain distinct. The second list is distinct
by induction and excludes the head $b$ by ⟨1⟩2. Thus `List.nodup_append`
applies.

**⟨1⟩4. Conclude P1** (`partitions_zero`, `mem_partitions`,
`partitions_nodup`). Set $b=n$. The bound is automatic by ⟨1⟩1. Apply
⟨1⟩2 and ⟨1⟩3.

**⟨1⟩5. Allow unordered input** (`unique_partition`). Assume a list of
positive sizes summing to $n$. Sort it in descending order. By
`List.mergeSort_perm` and `List.pairwise_mergeSort` the result preserves
the sum and entries and has the required order. Apply ⟨1⟩4. Two such
representatives are permutations of one another, so antisymmetry of $\ge$
and `List.Perm.eq_of_pairwise` force equality.

## The two filters

**⟨1⟩6. Characterise the tests** (`survives_iff`, `connected_iff`,
`mem_connected`). `List.all_eq_true` gives `survives p = true` iff every
part has remainder zero modulo two. `connected p = true` iff the length is
one. By ⟨1⟩4 and the sum and positivity conditions, the singleton filter
selects exactly $[n]$ when $n>0$ and selects nothing at zero.

**⟨1⟩7. Prove the bijection** (`surviving_partitions`, `count_surviving`).
Let $d$ and $h$ apply doubling and natural division by two entrywise.

> **⟨2⟩1.** By induction on the list, $\sum d(p)=2\sum p$
> (`sum_double`). Multiplication by two preserves and reflects order and
> positivity. Thus $P_{2n}(d(p))\iff P_n(p)$ (`isPartition_double_iff`).
> Each doubled entry is even (`survives_double`).
>
> **⟨2⟩2.** Exact division gives $h(d(p))=p$ (`halve_double`), hence $d$
> is injective. For a list passing ⟨1⟩6, $2\mid k$ at every entry, giving
> $d(h(p))=p$ (`double_halve`). By ⟨2⟩1 its half is a partition of $n$
> whenever $P_{2n}(p)$ holds.
>
> **⟨2⟩3.** By ⟨1⟩4 and the preceding two steps the filtered list and the
> list of doubled partitions have identical membership. Filtering preserves
> distinctness, as does mapping an injection by ⟨1⟩3. Apply
> `List.perm_ext_iff_of_nodup` and take lengths.

**⟨1⟩8. Evaluate P2.** Write $C(n,b)=|E(n,b)|$. By ⟨1⟩2 and the lengths of
map and append (`bounded_length`, private), for $n,b>0$ start with
$C(n,b-1)$ and add $C(n-b,b)$ exactly when $b\le n$. The initial conditions
are $C(0,b)=1$ and $C(n,0)=0$ for $n>0$. Kernel reduction checks the rows
below (`counts_by_bound`, private).

| $n$ | $C(n,b)$ for $b=0,\ldots,n$ | Total |
|---|---|---|
| 5 | 0, 1, 3, 5, 6, 7 | 7 (`count_partitions_five`) |
| 10 | 0, 1, 6, 14, 23, 30, 35, 38, 40, 41, 42 | 42 (`count_partitions_ten`) |

By ⟨1⟩7 the first total counts the all-even partitions of ten. Kernel
reduction also checks the filter directly (`count_surviving_ten`,
`survivors_ten`). Its output is

```text
[10]  [8,2]  [6,4]  [6,2,2]  [4,4,2]  [4,2,2,2]  [2,2,2,2,2]
```

By ⟨1⟩6 the sole singleton is $[10]$, which passes the parity test.
Both lengths are checked by `count_connected_ten` and
`count_connected_surviving_ten`.

## Orders and exact division

**⟨1⟩9. Establish the product formula.**

> **⟨2⟩1. Support.** `List.mem_eraseDups` preserves membership.
> `List.eraseDups_cons` keeps the head and removes its occurrences from
> the tail before recurring. The filtered tail is shorter than the input.
> Induction gives distinctness (`sizes_nodup`, private).
>
> **⟨2⟩2. Factors.** `stabilizerOrder` counts each multiplicity in the
> original list and multiplies once per size from ⟨2⟩1. Any other distinct
> listing of the support is a permutation, hence gives the same product
> by `List.Perm.prod_nat` (`stabilizerOrder_eq`). Since $0!=1$ and
> $(a+1)!=(a+1)a!$, induction gives `factorial_pos`. The same induction
> identifies any function satisfying those two equations with this
> factorial (`factorial_unique`). All sizes in a partition are positive,
> so induction on the support gives `stabilizerOrder_pos`.
>
> **⟨2⟩3. Missing sizes.** By ⟨1⟩1 all parts lie in $1,\ldots,n$.
> Filtering this range to present sizes gives exactly the support. A
> missing size contributes $(2k)^0 0!=1$. Induct over the range to remove
> the filter (`stabilizerOrder_ofFn`). The index $i$ in `Fin n` denotes
> size $i+1$.
>
> **⟨2⟩4. Invariance.** Permutations preserve multiplicities, membership,
> length and the universal parity test. By ⟨2⟩2 both filters and the product
> are unchanged by the ordering step of ⟨1⟩5 (`perm_invariant`).

**⟨1⟩10. Certify the divisions** (`stabilizerOrder_dvd_boundary_ten`,
`stabilizerOrder_dvd_ten`, `orbitCount_exact_ten`). The kernel evaluates
the test $B_{10}\bmod D(p)=0$ over the entire enumeration. By ⟨1⟩4,
`List.all_eq_true` and `Nat.dvd_iff_mod_eq_zero` this proves divisibility
of $B_{10}$ for every partition of ten. Multiplying by $B_{10}$ proves
divisibility of its square. Using ⟨1⟩9 and `Nat.div_mul_cancel`, the natural
quotient `orbitCount p` satisfies $Q(p)D(p)=B_{10}^2$ without rounding.

**⟨1⟩11. Conclude P3** (`orbitCount_sum_ten`, `order_values_ten`).
By ⟨1⟩4 and ⟨1⟩8 there are 42 terms, once each. The kernel adds the exact
quotients from ⟨1⟩10 and checks

$$
\sum_{p\in E(10,10)} \frac{(3\,715\,891\,200)^2}{D(p)}
= 2\,432\,902\,008\,176\,640\,000 = 20!.
$$

## Regression checks

`partition_examples` checks the full list at four, including $[2,2]$, and
rejects the zero part in $[4,0]$ and the reversed order in $[1,3]$.
`repeated_size_example` checks that $[5,5]$ fails the parity test despite
its even total, and that the order includes the exchange factor
$10^2\cdot 2!=200$. These checks use `decide +kernel`. This module has
no certificate input.

Run from the repository root with the pinned Lean toolchain.

```sh
cd lean
lake build Canon.Partitions
lake env leanchecker Canon.Partitions
```
