# Existence of an accepted certificate

**Theorem** [`Canon.verify_exists`](../../lean/Canon/Existence.lean).
For every problem $P$,

$$
P.\mathrm{Valid}\Longrightarrow
\exists c : \mathrm{Certificate},\quad \mathrm{verify}(P,c)=\mathrm{true}.
$$

**Assume** $P$ is valid with word length $n$ and alphabet size $m$.
Let $r=(P.\mathrm{input},\mathrm{false})$, $G=P.\mathrm{steps}$ and
$R=\{t\mid \mathrm{Reach}(G,r,t)\}$. Write $T(E,X)$ for an indexed discovery
tree and $C(X)$ for closure under $G$, as in the
[orbit proof](orbit.md). Indices start at zero. Helper results below belong
to `Canon.Existence`.

**⟨1⟩1. Construct a list $Y$ of length $2m^n$ covering $R$**
(`reach_cover`).

> **⟨2⟩1. Enumerate words.** Let $W_0$ contain just the empty word.
> Form $W_{j+1}$ by concatenating, for each $0\le a<m$, the
> list obtained by prefixing $a$ to every word in $W_j$ (`words`).
> There are $m$ blocks of length $|W_j|$. Induction from $|W_0|=1$
> gives $|W_j|=m^j$ (`words_length`).
>
> **⟨2⟩2. Show coverage of valid words** (`mem_words`).
> The empty word occurs in $W_0$. For a nonempty valid word, its head
> $a$ is below $m$ and its tail is valid at length one less. By induction
> the tail occurs in the preceding list, so the word occurs in block $a$.
>
> **⟨2⟩3. Show validity along every path.** Induct on `Reach`. The root
> word is valid by hypothesis. Every step in $G$ is `Generator.step` for
> a generator in $P$. It preserves word validity by
> [`Generator.Valid.step_valid`](action.md), since $P$ validates that generator.
>
> **⟨2⟩4. QED.** Concatenate a copy of $W_n$ paired with `false` and a
> copy paired with `true`. By ⟨2⟩1 the length is $2m^n$. By ⟨2⟩2 and
> ⟨2⟩3 each reachable state belongs to the copy for its sign.
> The base case includes $n=m=0$.

**⟨1⟩2. Obtain $E,X$ with $T(E,X)$ and $C(X)$** (`closed_tree`).
This step works for any state type with decidable equality and any finite
list $Y$ covering reachability. Repetitions and unreachable entries in $Y$
are allowed.

> **⟨2⟩1. Start a tree.** The empty edge list and $[r]$ satisfy $T$.
>
> **⟨2⟩2. Extend a tree missing a successor** (`extend`).
> Suppose $T(E,X)$ holds with some $x\in X$, $g\in G$ and $g(x)\notin X$.
> Membership gives indices $p,k$ with $X[p]=x$ and $G[k]=g$.
> Append $(p,k)$ to $E$ and $g(x)$ to $X$, obtaining $E',X'$.
>
> > **⟨3⟩1.** Freshness preserves distinctness. Both lengths increase by
> > one, preserving $|X'|=|E'|+1$.
> >
> > **⟨3⟩2.** Appending preserves every successful earlier lookup
> > (`lookup_append`). Thus the root and all old edge equations persist.
> >
> > **⟨3⟩3.** The sole new edge has index $|E|$ and destination
> > $|E|+1=|X|$. Its parent satisfies $p<|X|$ and its child is
> > $X'[|X|]=g(x)=G[k](X'[p])$. Hence $T(E',X')$.
>
> **⟨2⟩3. Prove progress by induction on $|Y|-|X|$** (`close`).
> If there is no missing successor, $C(X)$ holds and the tree suffices.
> Otherwise apply ⟨2⟩2. By `OrbitTree.reachable` every member of $X'$
> belongs to $R$ and hence to $Y$. Since $X'$ has distinct entries,
> `List.Nodup.length_le_of_subset` gives
> $|X|+1=|X'|\le |Y|$. Thus the natural number $|Y|-|X'|$ is strictly
> smaller, and the induction hypothesis supplies a closed tree.
>
> **⟨2⟩4. QED.** Apply ⟨2⟩3 to ⟨2⟩1 using the cover from ⟨1⟩1.

**⟨1⟩3. Prove $t\in X\iff t\in R$ for every $t$.**
By `checkOrbit_complete` the closed tree from ⟨1⟩2 is accepted with output
$X$. Apply `checkOrbit_exact`.

**⟨1⟩4. Obtain a least word $w$ and its exact sign $s$**
(`canonical_of_exact`).

> **⟨2⟩1. Attainment.** Since $r\in R$, ⟨1⟩3 puts $r$ in $X$.
> Projecting $X$ onto words gives a nonempty list. Its lexicographic
> minimum $w$ belongs to that list by `List.min_mem`. Therefore $(w,b)\in X$
> for some Boolean $b$.
>
> **⟨2⟩2. Minimality.** For any $(v,c)\in R$, ⟨1⟩3 puts $v$ in the
> projection. By `List.min_le_of_mem`, $w\le v$.
>
> **⟨2⟩3. Determine the sign** (`sign_of_mem`). If both $(w,\mathrm{false})$
> and $(w,\mathrm{true})$ occur, take `zero`. If only the former occurs,
> take `positive`. Otherwise ⟨2⟩1 forces the latter to occur, so take
> `negative`. In each case `s.allows c` is true exactly when $(w,c)\in X$.
>
> **⟨2⟩4. QED.** Transfer the equivalence in ⟨2⟩3 to $R$ by ⟨1⟩3.
> Together with ⟨2⟩2 this is `Canonical G r w s`.

**⟨1⟩5. Supply the indexed witnesses** (`claim_of_canonical`).

> **⟨2⟩1. Append one step** (`follows_snoc`). If indices $I$ lead to $x$
> and $G[k]=g$, then $I$ followed by $k$ leads to $g(x)$. Induct on
> `Follows`. For an empty path use the single step $k$. For a nonempty
> path keep the first lookup and apply induction to the tail.
>
> **⟨2⟩2. Convert reachability to a path** (`follows_of_reach`).
> Induct on `Reach`. Use the empty path at the root. For a step by
> $g\in G$, choose any index with $G[k]=g$ and apply ⟨2⟩1 to the path
> given by induction.
>
> **⟨2⟩3. Form the claim.** The primary path must end at $(w,b)$ where
> $b$ is true exactly for `negative`. This sign is allowed in all three
> cases, so ⟨1⟩4 and ⟨2⟩2 give the path. For `zero` the primary path is
> positive and the negative state is also reachable. Apply ⟨2⟩2 again
> and store that path in `opposite`. For either single sign use `none`.
> The claim has image $w$, sign $s$ and satisfies `Witnesses`.

**⟨1⟩6. QED** (`Canon.verify_exists`). Pair $E$ from ⟨1⟩2 with the claim
from ⟨1⟩5. Input validity, the tree and exact coverage from ⟨1⟩2–3,
the witnesses from ⟨1⟩5 and canonicality from ⟨1⟩4 supply all four fields
of `Verified`. Apply [`verify_iff`](../../lean/Canon/Verify.lean) in the
acceptance direction.

The theorem assumes only input validity. It gives no running time guarantee
and makes no claim about which certificate an implementation produces.
