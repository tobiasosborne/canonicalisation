# What an accepted certificate proves

**Modules** [Canon.Answer](../../lean/Canon/Answer.lean) and [Canon.Verify](../../lean/Canon/Verify.lean).

**Assume** a problem $P$ with initial signed state $r=(x,0)$ and ordered list
$G$ of signed steps. Write $R(t)$ for `Reach G r t`. A certificate $C$
contains discovery edges $E$, a word $w$, a sign $s$, a primary path and
an optional second path. Let
$B(+) = \{0\}$, $B(-) = \{1\}$, $B(0) = \{0,1\}$.
The sign symbol $0$ means cancellation. A parity bit of zero means positive.

**Define** `Canonical` by the conjunction

$$
\begin{aligned}
&\forall (v,b),\ R(v,b)\Rightarrow w\le_{\rm lex}v,\\
&\forall b,\ R(w,b)\iff b\in B(s).
\end{aligned}
$$

The second condition implies attainment because every $B(s)$ is nonempty.
`Witnesses` additionally requires the actual paths in the certificate to
realise the specified parities, positive first in a cancellation.

**Prove** `verify P C` accepts exactly when $P$ is valid, $E$ describes a
discovery tree listing the exact orbit, `Witnesses` holds and the answer is
`Canonical`. All accepted certificates for $P$ agree on $w$, $s$ and orbit size.

## Proof

**⟨1⟩1. A path is checked exactly** (`walk_iff`). For any start $u$, list of
indices $I$ and destination $v$, `walk G u I = some v` iff `Follows G u I v`.

> **⟨2⟩1.** If $I$ is empty, both sides require $u=v$ by `Follows.nil`.
>
> **⟨2⟩2.** Let $I=i::J$. The lookup of $G[i]$ must succeed on both sides.
> If it gives $g$, apply induction to $J$ from $g(u)$ and use `Follows.cons`.
> Each recursion consumes one index.
>
> **⟨2⟩3.** Every such path witnesses reachability (`Follows.reachable`).
> Given any path ending at its start, extend it one step per index using
> `Reach.step`. Use `Reach.refl` for the empty prefix.

**⟨1⟩2. The path fields have precisely the required shape** (`checkPaths_iff`).
Apply ⟨1⟩1 to the primary path. Its endpoint must be $(w,1)$ for $-$
and $(w,0)$ otherwise. For sign $0$ the second path must exist and end at
$(w,1)$. For the other two signs it must be absent. These are all cases.

**⟨1⟩3. Assume a list $X$ contains exactly the reachable states. Then
`checkAnswer` accepts iff `Witnesses` and `Canonical`** (`checkAnswer_iff`).

> **⟨2⟩1.** The path check is exact by ⟨1⟩2.
>
> **⟨2⟩2.** The universal comparison over $X$ is precisely the first
> canonical condition by the assumed membership equivalence.
>
> **⟨2⟩3.** Membership of $(w,b)$ in $X$ is compared with `Sign.allows`
> for each of the two Booleans. This is the second condition. In particular
> a path of one parity alone cannot rule out the other.

**⟨1⟩4. Prove the acceptance equivalence** (`verify_iff`).

> **⟨2⟩1.** In the forward direction, [validation](action.md) gives
> `Problem.Valid`. Successful [replay](orbit.md) gives a tree and an exact
> list by `checkOrbit_iff` and `checkOrbit_exact`. Apply ⟨1⟩3.
>
> **⟨2⟩2.** Conversely, the exact list is closed. Every listed state is
> reachable, so every successor is reachable by `Reach.step` and therefore
> listed. Apply `checkOrbit_complete` to the given tree and closure.
> Validation and ⟨1⟩3 now give acceptance.

**⟨1⟩5. Prove agreement** (`Canonical.attained`, `Canonical.unique`, `verify_agree`).

> **⟨2⟩1.** Each accepted image occurs with at least one sign. Apply
> each lower bound to the other image and use lexicographic antisymmetry.
>
> **⟨2⟩2.** At that common image the set of reachable parities is fixed.
> Its three possible nonempty values uniquely determine the sign.
>
> **⟨2⟩3.** Both lists are duplicate-free and contain exactly the same
> states. Mutual inclusion bounds their lengths in both directions. Each
> list has one more entry than its edge count by `OrbitTree.length`.

**⟨1⟩6. QED.** The result is independent of discovery order and the
particular witness paths. Acceptance certifies the parsed problem and
certificate. Text decoding and file transport are separate interfaces.
