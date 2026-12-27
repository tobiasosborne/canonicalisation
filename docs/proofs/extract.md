# Extracting a certificate from a closed discovery tree

**Theorem** [`Canon.Extract.extract_verified`](../../lean/Canon/Extract.lean).

**Assume**

1. $P$ is a valid problem. Write $G=P.\mathrm{steps}$ and $r=P.\mathrm{root}$.
2. `OrbitTree G r E X` holds for the discovery edges $E$ and signed states
   $X$. Indices start at zero. State $0$ is $r$ and edge $i$ discovers
   state $i+1$ from a parent of strictly smaller index.
3. `OrbitClosed G X` holds. Each generator in $G$ maps each state of $X$
   into $X$.

**Prove** there is a certificate $c$ such that
$\mathrm{extract}(E,X)=\mathrm{some}(c)$ and
$\mathrm{verify}(P,c)=\mathrm{true}$.

Write $w(t)$ for the word of state $t$. Word order is lexicographic.
Parity `false` denotes positive and `true` denotes negative. A path is a
list of generator indices in application order, with the semantics of
[`Follows`](../../lean/Canon/Answer.lean). Local lemma names below are
relative to `Canon.Extract`.

**⟨1⟩1. Reconstruct a path to any listed state** (`pathTo_spec`).
Only hypothesis 2 is needed. The argument works for arbitrary state types.

> **⟨2⟩1. Strengthen the induction statement** (`chase_spec`). Suppose
> $X[j]=x$, $j\le f$, and a suffix $S$ follows $G$ from $x$ to $y$.
> Prove that `chase E f j S` returns a path following $G$ from $r$ to $y$.
> Induct on the remaining fuel $f$, allowing $j,x,S$ to vary.
>
> **⟨2⟩2. Root.** If $j=0$, then $x=r$ by `OrbitTree.first`.
> Returning $S$ suffices. This covers all cases with $f=0$.
>
> **⟨2⟩3. Child.** Let $j=i+1$ and $f=d+1$.
>
> > **⟨3⟩1.** The lookup of $X[j]$ and $|X|=|E|+1$ imply $i<|E|$.
> > Read $E[i]=(p,k)$. By `OrbitTree.edge`, $p<j$, $X[p]=z$ and
> > $G[k]=g$ for some $z,g$ with $g(z)=x$.
> >
> > **⟨3⟩2.** By `Follows.cons`, prepending $k$ to $S$ gives a path
> > from $z$ to $y$. Since $p<j\le d+1$, we have $p\le d$.
> > Apply induction to the recursive call with fuel $d$, index $p$
> > and suffix $k::S$.
>
> **⟨2⟩4. QED.** For $X[j]=x$, start with $f=j$, $y=x$ and the empty
> suffix (`Follows.nil`). Each step prepends a generator while moving
> towards the root, so the returned path runs forwards.

**⟨1⟩2. Maintain the minimum after each discovery** (`Best.Valid.update`).
For a nonempty prefix $D$ of the stream, the accumulator stores a word
$u$ and two optional indices $I_b$. The invariant `Best.Valid` is

- $u\le w(t)$ for every $t\in D$.
- $(u,b)\in D$ for some $b$.
- For each $b$, if $I_b=\mathrm{some}(i)$ then $D[i]=(u,b)$.
  If $I_b=\mathrm{none}$ then $(u,b)\notin D$ (`Best.Slot`).

> **⟨2⟩1. Appending a different state preserves a slot** (`Best.Slot.append`).
> A successful lookup stays within the old prefix. An absent state stays
> absent when the appended state differs from it.
>
> **⟨2⟩2. Initialise or replace the minimum** (`Best.start_valid`).
> Let the new state be $x=(v,a)$ at index $|D|$. Suppose $v<w(t)$ for
> every $t\in D$, including the vacuous case $D=[]$. Set $u=v$, clear
> both indices, and record $|D|$ for $a$. The new word is least and is
> attained by $x$. Its other parity is absent since no earlier word
> equals $v$. The new lookup succeeds at the appended index.
>
> **⟨2⟩3. Compare $v$ with the previous minimum $u$** (`Best.update`).
> Assume the invariant on $D$.
>
> > **⟨3⟩1. $v<u$.** For every old state $t$, $v<u\le w(t)$. Apply ⟨2⟩2.
> >
> > **⟨3⟩2. $v=u$.** Minimality and attainment persist. Recording $|D|$
> > changes only $I_a$ (`Best.word_record`, `Best.index_record`).
> > The appended index witnesses $(u,a)$. Apply ⟨2⟩1 for the other parity.
> >
> > **⟨3⟩3. $u<v$.** Keep the accumulator. The old minimum remains
> > attained and least. Apply ⟨2⟩1 for both parities.

**⟨1⟩3. Obtain a valid accumulator for $X$** (`minimum_spec`).

> **⟨2⟩1.** By hypothesis 2, $X[0]=r$, so the empty-input branch is
> impossible. Initialise with the first state at index zero by ⟨1⟩2.
>
> **⟨2⟩2.** Given a valid accumulator for $D$, `Best.scan` starts the
> remaining list $Y$ at index $|D|$. Prove validity for $D\mathbin{++}Y$
> by induction on $Y$ (`Best.Valid.scan`). For $Y=[]$ return the
> accumulator. Otherwise apply ⟨1⟩2 to the head, increment the index to
> $|D|+1$, and apply induction to the tail. This processes each state once.

**⟨1⟩4. Transfer membership to reachability.** By hypotheses 2 and 3,
[`checkOrbit_complete` and `checkOrbit_exact`](orbit.md) give
$t\in X\iff\mathrm{Reach}(G,r,t)$ for every $t$.

**⟨1⟩5. Construct a witnessed canonical claim** (`Best.Valid.claim_spec`).

> **⟨2⟩1.** By ⟨1⟩3 and ⟨1⟩4, $u$ is least among reachable words,
> and a slot is present exactly when its signed state is reachable.
> Both slots cannot be absent since $u$ is attained.
>
> **⟨2⟩2.** With one present slot, take its parity as the sign, use
> ⟨1⟩1 at its index for the primary path, and leave `opposite` empty.
>
> **⟨2⟩3.** With both slots present, choose `zero`. Apply ⟨1⟩1 at
> both indices. Use the positive path as primary and the negative path
> as `opposite`, regardless of their discovery order.
>
> **⟨2⟩4. QED.** These cases give exactly the paths required by
> `Witnesses`. In each case `Sign.allows` holds precisely for the present
> slots. Together with ⟨2⟩1 this proves `Canonical`.

**⟨1⟩6. QED.** The computations in ⟨1⟩3 and ⟨1⟩5 succeed, so `extract`
returns the claim paired with the original $E$. Hypotheses 1 and 2,
exact coverage from ⟨1⟩4 and the two conclusions of ⟨1⟩5 give `Verified`.
Apply [`verify_iff`](../../lean/Canon/Verify.lean).

The proof covers the Lean producer for any closed discovery order.
The chase uses at most $j$ parent lookups for destination $j$.
Lean list lookup can take linear time. The theorem makes no claim about
shortest paths or the Rust implementation and its data structures.
