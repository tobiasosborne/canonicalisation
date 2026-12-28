# Constructing a stabiliser chain from generators

[`Canon.BuildChain.build A budget base S`](../../lean/Canon/BuildChain.lean#L350)
returns a chain ready for [sifting and counting](chain.md), or `none`.
It searches point orbits and computes a group element for each discovery.
A separate reduction bounds the number of generators passed to the next
search. The constructor never runs a closure search on group elements.

## Hypotheses and claims

**Given** a [group $G$ and right action $A$](composition.md) on points
$X$, with decidable equality on both types. Products act in written order,
$(x^g)^h=x^{gh}$. Equality on $G$ must compare the full element, even
when two elements act identically. The Lean point type is in `Type`,
as required by [bounded search](search.md).

**Given** a finite generator list $S$, candidate base
$B=[b_0,\ldots,b_{d-1}]$ and natural point budget $q$ per level.
Generators and points may repeat. The list may omit inverses. Put

$$
H_0=\langle S\rangle,\qquad
Y_i=\{b_i^g\mid g\in H_i\},\qquad
H_{i+1}=\{g\in H_i\mid b_i^g=b_i\}.
$$

[`Fits A q B H₀`](../../lean/Canon/BuildChain.lean#L195) means that
each $Y_i$ has a covering list of length at most $q$ and every element
of $H_d$ is the identity. A cover may contain extra points or duplicates.
No finiteness of $G$ or $X$ is assumed.

**Prove**

- **C1.** Construction succeeds iff `Fits` holds
  ([`build_isSome_iff`](../../lean/Canon/BuildChain.lean#L432)).
  In particular a list covering $X$ of length at most $q$ suffices if
  only the identity in $H_0$ fixes all of $B$
  ([`build_complete`](../../lean/Canon/BuildChain.lean#L451)).
- **C2.** On success the output $C$ satisfies
  [`Chain.Valid A (Generated K S) C`](../../lean/Canon/BuildChain.lean#L436).
  Its base is exactly $B$, in order, and each representative list has
  length at most $q$ ([`build_bounds`](../../lean/Canon/BuildChain.lean#L439)).
- **C3.** `Chain.sift A C g` accepts exactly $g\in H_0$, and
  `Chain.order C` gives $|H_0|$
  ([`build_exact`](../../lean/Canon/BuildChain.lean#L444)).
- **C4.** With $k$ points left, each recursive call receives at most
  $k\max(q-1,0)$ generators of the full current subgroup
  ([`compress_exact`](../../lean/Canon/BuildChain.lean#L337)).

## One level

Write $b$ for the current point, $S$ for the current list,
$H=\langle S\rangle$ and $H_b$ for its point stabiliser.

**⟨1⟩1. Search for $Y=b^H$ using the forward point maps of $S$.**

> **⟨2⟩1. Failure.** By [`search_none_iff`](search.md#proof) there are
> more than $q$ distinct forward-reachable points. Each belongs to $Y$.
> Induct on reachability, starting from $b=b^1$ and extending $b^g$ to
> $b^{gs}$ for $s\in S$. Thus all those distinct points must occur in
> any cover of $Y$. The subset length bound contradicts a cover of length
> at most $q$ ([`no_cover`](../../lean/Canon/BuildChain.lean#L362)).
>
> **⟨2⟩2. Success.** [`search_exact` and `search_discovery`](search.md)
> give a duplicate-free list $L$, $|L|\le q$, and an edge list $E$ that
> `discoveryEdges` returns and [`checkOrbit`](orbit.md) accepts with
> output $L$. This proves replay would succeed, so the constructor
> need not run replay a second time.
>
> **⟨2⟩3. QED.** On success [`Schreier.checked_orbit`](schreier.md#from-a-forward-discovery-tree)
> identifies membership in $L$ with membership in $Y$. In particular
> forward search covers inverses. Each generator acts injectively on
> the finite closed list, hence permutes it.

**⟨1⟩2. Construct the representatives**
([`representatives`](../../lean/Canon/BuildChain.lean#L30)).
Fold over $E$ once, starting with the array $R=[1]$.

> **⟨2⟩1. Invariant.** After $j$ edges, $|R|=j+1$, $R[0]=1$ and
> for every $i\le j$, $R[i]\in H$ and $b^{R[i]}=L[i]$
> ([`Table`](../../lean/Canon/BuildChain.lean#L34)).
> Initially $L[0]=b$ and $b^1=b$.
>
> **⟨2⟩2. Extend.** Let $E[j]=(p,a)$. The tree gives $p<j+1$,
> a valid index $a$ into the point maps and $L[j+1]=L[p]^{S[a]}$.
> Mapping the list preserves the original generator index. Both lookups
> in [`extend`](../../lean/Canon/BuildChain.lean#L26) therefore succeed.
> Append $R[p]S[a]$. It belongs to $H$ and sends $b$ to
> $(b^{R[p]})^{S[a]}=L[j+1]$. A push leaves all previous entries
> unchanged ([`Table.push`](../../lean/Canon/BuildChain.lean#L41)).
>
> **⟨2⟩3. Finish.** Induction on the unprocessed suffix of $E$ proves
> the invariant for all $|E|+1=|L|$ entries
> ([`table_of_tree`](../../lean/Canon/BuildChain.lean#L54)).
>
> **⟨2⟩4. QED.** [`lookup`](../../lean/Canon/BuildChain.lean#L94)
> sets $t(v)=R[\operatorname{idxOf}_L(v)]$ with default $1$.
> For $v\in Y$, ⟨1⟩1 puts $v$ in $L$, so the default is unreachable.
> Distinctness gives $\operatorname{idxOf}_L(L[i])=i$. Thus $t(b)=1$,
> $t(v)\in H$, $b^{t(v)}=v$ on $Y$, and $R$ as a list is exactly
> $L$ mapped by $t$
> ([`representatives_spec`](../../lean/Canon/BuildChain.lean#L98)).

**⟨1⟩3. Generate $H_b$**
([`nextGenerators`](../../lean/Canon/BuildChain.lean#L153)).
For each $v\in L$ and $s\in S$ process
$D(v,s)=t(v)s\,t(v^s)^{-1}$. This includes loops and all edges outside
the discovery tree. Both endpoints lie in $Y$.

> **⟨2⟩1. Stream.** [`keep`](../../lean/Canon/BuildChain.lean#L130)
> skips identities and previously retained elements. Induction on the
> remaining stream shows that a duplicate-free accumulator stays
> duplicate-free and gains exactly the nonidentity elements in the stream
> ([`keep_spec`](../../lean/Canon/BuildChain.lean#L133)).
>
> **⟨2⟩2. Identify the list.** By `List.foldl_flatMap` and
> `List.foldl_map` the nested folds compute the same result as scanning
> the complete [Schreier list](schreier.md#finite-enumeration-and-sifting)
> from an empty accumulator. Hence the output $U$ contains each nonidentity
> correction once, and $|U|\le |L||S|$
> ([`nextGenerators_spec` and `nextGenerators_length_le`](../../lean/Canon/BuildChain.lean#L160)).
>
> **⟨2⟩3. QED.** Every retained element is a correction. Every omitted
> correction is either the identity or has an equal retained copy.
> Apply `Closure.lift` in both directions. By ⟨1⟩1–2 and
> [`Schreier.generators_exact`](schreier.md#finite-enumeration-and-sifting),
> $\langle U\rangle=H_b$
> ([`nextGenerators_exact`](../../lean/Canon/BuildChain.lean#L175)).

## Bounding generator growth

Distinct corrections alone could multiply the generator count by the
orbit size at each step. [`compress`](../../lean/Canon/BuildChain.lean#L275)
reduces $U$ against the remaining base before recursing. Its rows need
only preserve the generated subgroup. They need no orbit coverage.

**⟨1⟩4. Prove the row invariant**
([`place` and `row_spec`](../../lean/Canon/BuildChain.lean#L221)).
At a remaining point $x$, scan a generator list from right to left.
Maintain a row $P$ of elements taking $x$ to distinct non-root images
and a list $T$ of residuals fixing $x$. For every subgroup $J$, all
processed elements belong to $J$ iff every entry of $P$ and $T$ belongs
to $J$. Initially both lists are empty.

> **⟨2⟩1. Fixed point.** If $x^g=x$, put $g$ in $T$.
>
> **⟨2⟩2. New image.** If $x^g\ne x$ and no entry of $P$ has this
> image, put $g$ in $P$. The images remain distinct. In both steps
> we retain $g$ unchanged, preserving the assertion for every $J$.
>
> **⟨2⟩3. Match.** Otherwise choose the first $r\in P$ with $x^r=x^g$.
> Put $u=gr^{-1}$ in $T$. Then $x^u=x$ by
> [relative transport](composition.md#consequences-for-transports).
> Since $r$ remains in $P$, when $P\subseteq J$ we have
> $g\in J\iff u\in J$ by closure and $ur=g$.
>
> **⟨2⟩4. QED.** The three cases exhaust the scan. The invariant
> follows by induction on the list.

**⟨1⟩5. Prove reduction preserves generation and obeys the bound**
([`compress_spec`](../../lean/Canon/BuildChain.lean#L281)).
Induct on the remaining base of length $k$, allowing any input list.

> **⟨2⟩1. Empty base.** Accept exactly when every input element is $1$.
> The empty output then generates the same subgroup and has length zero.
> If the input lies in a subgroup satisfying `Fits`, its terminal
> condition forces this test to pass.
>
> **⟨2⟩2. Successful step.** Require $|P|<q$, recursively reduce $T$
> on the tail, then prepend $P$ to the result. By ⟨1⟩4 and induction,
> exactly the same subgroups contain the input and the output.
> The row adds at most $q-1$ elements, so the total length is at most
> $k\max(q-1,0)$. Take $J$ in turn to be the subgroup generated by each
> list and apply `Closure.lift` for both inclusions
> ([`compress_exact`](../../lean/Canon/BuildChain.lean#L337)).
>
> **⟨2⟩3. No false rejection.** Suppose the input lies in a subgroup
> $J$ satisfying `Fits`. By ⟨1⟩4, $P,T\subseteq J$. The list
> $[x]$ followed by $[x^r\mid r\in P]$ is duplicate-free, and every
> entry lies in the cover of $x^J$. Hence $1+|P|\le q$. Also
> $T\subseteq J_x$ and the remaining `Fits` condition holds in $J_x$.
> Induction gives success there. Taking $J$ generated by the input gives
> [`compress_complete`](../../lean/Canon/BuildChain.lean#L333).
>
> **⟨2⟩4. QED for C4.** Apply ⟨2⟩2 to the result of ⟨1⟩3. The next
> list generates $H_b$ and satisfies the bound. A successful reduction
> alone cannot establish `Fits`, since products can reach further points.

## Induction on the candidate base

**⟨1⟩6. Prove C1 and C2 together**
([`build_spec`](../../lean/Canon/BuildChain.lean#L380)).
Generalise the generator list so induction applies to each new subgroup.

> **⟨2⟩1. Empty base.** Test every input generator for equality to $1$.
> If the test passes, induction on generated expressions gives $g=1$
> for every $g\in H$. Products and inverses of identities are identities.
> Conversely every input generator belongs to $H$, so triviality forces
> the test to pass ([`terminal_iff`](../../lean/Canon/BuildChain.lean#L201)).
> This is exactly `Fits` for the empty base. Return the empty chain,
> valid by `Chain.Valid.nil`.
>
> **⟨2⟩2. Failure before recursion.** Search failure contradicts the
> current cover by ⟨1⟩1. On success parent recovery succeeds as well.
> If reduction fails, ⟨1⟩3 and ⟨1⟩5.⟨2⟩3 exclude `Fits` for the suffix
> in $H_b$. Either failure returns `none`.
>
> **⟨2⟩3. Recursion.** On successful reduction the current cover is
> witnessed by $L$, and ⟨1⟩5 identifies the next generated subgroup with
> $H_b$. By induction the recursive call succeeds exactly when the
> remaining `Fits` condition holds. Together with ⟨2⟩1–2 this gives C1.
>
> **⟨2⟩4. Prepend the level.** For a successful suffix, induction gives
> validity for the full stabiliser $H_b$. By ⟨1⟩1–2 the distinct orbit
> list $L$ and rooted transports give a level $(b,R)$ satisfying
> [`Chain.Transversal.of_orbit`](chain.md#what-a-certificate-checker-can-reuse).
> Apply `Chain.Valid.cons`. The new base is $b$ followed by exactly the
> supplied tail, and $|R|=|L|\le q$. Induction bounds all later levels.
> This proves C2.
>
> **⟨2⟩5. Finite point space.** A list covering $X$ of length at most
> $q$ covers each required orbit. An element in $H_b$ fixing the tail
> fixes the whole base. Induction therefore propagates the base
> hypothesis to the empty suffix, where it is precisely the terminal
> condition. Apply C1.

**⟨1⟩7. QED for C3.** Identity, multiplication and inversion are constructors
of `Generated`, giving [`generated_subgroup`](../../lean/Canon/BuildChain.lean#L216).
Combine this and C2 with [`Chain.chain_exact`](chain.md). Sifting strips
representatives on the right, and the product of the orbit sizes is the
exact order. The listing that witnesses `HasOrder` occurs only in a proof.

## Cost and scope

**⟨1⟩8. Bound the work.** Both `compress` and `build` recurse on a
strictly shorter base. All scans are finite and each search has bounded
fuel. For the following analytic estimate count group operations, point
actions, equality tests and index arithmetic at unit cost. At a level
let $m$ be the incoming generator count, $n$ the successful orbit size,
$u$ the number of retained corrections and $k$ the remaining base length.

> **⟨2⟩1. Search and table.** [Search and edge recovery](search.md#cost-and-scope)
> cost $O(1+(m+1)q^2)$. There are exactly $n-1$ table extensions,
> each using one group multiplication. Converting the generators to an
> array costs $O(m)$. Even charging linear time per array push fits
> within $O(m+n^2)$.
>
> **⟨2⟩2. Corrections.** Process $nm$ edges using two products and
> one inverse each. There are at most $n+nm$ point lookups, each using
> a linear index search. Deduplication scans at most $u\le nm$ retained
> entries per edge. The nested folds need no intermediate list of all
> corrections. This costs $O(n^2(m+1)+nm(u+1))$.
>
> **⟨2⟩3. Reduction.** Each scanned element contributes either one
> retained entry or one residual, so no later row processes more than
> $u$ elements. Each match search inspects at most $u$ entries, even
> in a row that fails the budget check after the scan. Thus reduction
> costs $O((k+1)(u+1)^2)$ including the terminal test.
>
> **⟨2⟩4. QED.** For original input length $s$ put
> $M=\max(s,d\max(q-1,0))$. By C4, $m\le M$ at every call and
> $u\le qM$. There are at most $d$ searches and one final identity
> test. Substitution gives a polynomial bound in $s,d,q$ under the
> stated assumptions. By C2 the returned chain has exactly $d$ levels
> and at most $dq$ representatives.

The budget counts distinct point discoveries per search, including the
root. It imposes no byte limit or wall-clock limit. An orbit may itself
have size $|H|$, as in a regular action. The bounds on list lengths and
the functional results concern typed Lean data. No theorem here relates
them to Rust, validates an external encoding, proves a complexity bound
for a specific group representation or constructs a canonical image.

## Regression checks

Run `lake build Canon.BuildChain` from the `lean` directory. The kernel
checks the following finite computations.

- [`noncommuting`](../../lean/Canon/BuildChain.lean#L487) uses the square
  action $v^{(i,f)}=(-1)^f v+i\pmod 4$. Rotating by one then reflecting
  reaches $3$ from $0$. Reversing the product reaches $1$. The chain for
  base $[0,1]$ has order $4\cdot2=8$. Base $[0]$ leaves a reflection
  and budget three cannot hold the first orbit.
- [`subgroup`](../../lean/Canon/BuildChain.lean#L497) checks all eight
  inputs against each of two order-four subgroups. The even translations
  with either reflection bit reject odd translations by a missing image.
  The rotations reach every point and reject reflections by the residue.
- [`reduction`](../../lean/Canon/BuildChain.lean#L507) includes duplicates
  and two generators with the same image of $0$. Stripping one from the
  other leaves the reflection $(0,1)$. Two rows each fit budget two,
  yet the generated first orbit has four points. The test also rejects
  an overfull row and a nonidentity residue.
- [`kernel` and `boundaries`](../../lean/Canon/BuildChain.lean#L519) use
  addition modulo four acting on a bit by parity. The correction $2$
  survives pruning even though it fixes both points. Construction
  rejects that kernel. Other checks cover zero budget, an empty base,
  identity-only input, no generators and repeated base points.
