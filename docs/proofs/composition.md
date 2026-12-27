# Canonicalisation by successive stabilisers

**Module** [Canon.Composition](../../lean/Canon/Composition.lean)

To canonicalise a pair, first minimise its first coordinate. Apply the
same transport to the second coordinate. The stabiliser of the first
minimum then gives exactly the freedom left to minimise the second.

## Hypotheses and claims

**Assume** a [group](../../lean/Canon/Composition.lean#L15) $G$ with
[right actions](../../lean/Canon/Composition.lean#L27) on $X$ and $Y$.
Write $x^1=x$ and $(x^g)^h=x^{gh}$, and likewise on $Y$. Products act
in written order. Define $H_c=\{r\in G:c^r=c\}$ and
$K_d=\{r\in G:d^r=d\}$ using [`RightAction.Fixes`](../../lean/Canon/Composition.lean#L32).
The [diagonal action](../../lean/Canon/Composition.lean#L35) is
$(x,y)^g=(x^g,y^g)$. Both action laws hold coordinatewise.

**Define** [`Minimum`](../../lean/Canon/Composition.lean#L96) for a comparison
$\le$, a permitted set $P$, an input $x$, a proposed image $c$ and a
witness $t$ by $t\in P$, $x^t=c$ and $\forall g\in P,\ c\le x^g$.
The default is $P=G$. For comparisons on $X$ and $Y$ define
[`LexLE`](../../lean/Canon/Composition.lean#L106) by

$$
(a,b)\le_{\rm lex}(a',b')
\iff a\le_X a' \ \land\ (a=a'\Rightarrow b\le_Y b').
$$

**Given** $x\in X$, $y\in Y$ and two witnessed minima,

- **H1** $x^t=c$ and $c\le_X x^g$ for every $g\in G$.
- **H2** $s\in H_c$, $(y^t)^s=d$ and $d\le_Y (y^t)^r$ for every $r\in H_c$.

**Prove**

- **C1** $ts$ attains the global lexicographic minimum $(c,d)$.
- **C2** If both comparisons are antisymmetric, every choice satisfying
  H1 and H2 gives the same pair.
- **C3** The residual stabiliser is $H_c\cap K_d$. The full set of
  transports from $(x,y)$ to $(c,d)$ is $(ts)(H_c\cap K_d)$.

## Proof

**⟨1⟩1. Identify every transport of the first coordinate**
([`transport_iff`](../../lean/Canon/Composition.lean#L45)).
Using only $x^t=c$, prove $x^g=c\iff g\in tH_c$.

> **⟨2⟩1.** Suppose $x^g=c$. Take $r=t^{-1}g$. Associativity, inverse
> and identity give $tr=g$. Thus $c^r=(x^t)^r=x^{tr}=x^g=c$.
>
> **⟨2⟩2.** Conversely, let $g=tr$ with $r\in H_c$. Then
> $x^g=(x^t)^r=c^r=c$.

**⟨1⟩2. Prove C1** ([`compose`](../../lean/Canon/Composition.lean#L111)).

> **⟨2⟩1. Attainment.** By H2 and ⟨1⟩1, $x^{ts}=c$. The action law
> and H2 give $y^{ts}=(y^t)^s=d$.
>
> **⟨2⟩2. First comparison.** Fix any $g\in G$. H1 gives $c\le_X x^g$.
>
> **⟨2⟩3. Tied first coordinate.** Assume $c=x^g$. By ⟨1⟩1, write
> $g=tr$ with $r\in H_c$. By H2, $d\le_Y (y^t)^r=y^g$.
>
> **⟨2⟩4. QED.** Steps ⟨2⟩2 and ⟨2⟩3 give both clauses of
> $(c,d)\le_{\rm lex}(x,y)^g$ for arbitrary $g$. Apply ⟨2⟩1.

**⟨1⟩3. Prove C2** ([`tie_independent`](../../lean/Canon/Composition.lean#L140)).
Assume antisymmetry on both coordinates. Let $t',s',c',d'$ also satisfy
H1 and H2, with second input $y^{t'}$ and permitted set $H_{c'}$.

> **⟨2⟩1.** [Lexicographic comparison is antisymmetric](../../lean/Canon/Composition.lean#L134).
> Comparisons in both directions force equality of the first coordinates.
> Both implications in `LexLE` now apply, giving equality of the second
> coordinates by antisymmetry on $Y$.
>
> **⟨2⟩2.** For any antisymmetric comparison, two witnessed minima of
> the same input over the same set agree. Compare each minimum against the
> other's permitted witness and use both attainment equations
> ([`Minimum.unique`](../../lean/Canon/Composition.lean#L125)).
>
> **⟨2⟩3. QED.** By ⟨1⟩2, both composite witnesses give minima over
> $G$ for the original pair. Apply ⟨2⟩1 and ⟨2⟩2 to get
> $(c,d)=(c',d')$. The witnesses themselves may differ.

**⟨1⟩4. Prove C3.**

> **⟨2⟩1.** The equation $(c,d)^r=(c,d)$ holds iff $c^r=c$ and $d^r=d$,
> exactly $r\in H_c\cap K_d$
> ([`fixes_diagonal_iff`](../../lean/Canon/Composition.lean#L83)).
>
> **⟨2⟩2. QED.** Apply ⟨1⟩1 to the diagonal action using the attainment
> equation from ⟨1⟩2. Substitution of ⟨2⟩1 gives
> $(x,y)^g=(c,d)\iff \exists r\in H_c\cap K_d,\ g=(ts)r$
> ([`pair_transport_iff`](../../lean/Canon/Composition.lean#L89)).

In Lean, for proofs `ht` of H1 and `hs` of H2, use
`pair_transport_iff (compose ht hs).reaches g`. To minimise a third
coordinate, use `compose ht hs` as the first minimum and the pair's
stabiliser from ⟨1⟩4 as the permitted set.

## Consequences for transports

**⟨1⟩5. Compare two inputs** ([`relative_transport`](../../lean/Canon/Composition.lean#L61)).
For any $z\in X$ and $u\in G$, $x^t=z^u$ iff $x^{tu^{-1}}=z$.
Act on the first equality by $u^{-1}$ for the forward implication.
Act on the second by $u$ for the reverse. Both use the action, inverse
and identity laws. This applies to pairs by taking the diagonal action.

**⟨1⟩6. Determine when the sign is independent of the witness**
([`sign_independent_iff`](../../lean/Canon/Composition.lean#L70)).
Assume $x^t=c$ and a Boolean character $\epsilon$ satisfying
$\epsilon(gh)=\epsilon(g)\oplus\epsilon(h)$, with true denoting negative.
Prove all transports to $c$ have sign $\epsilon(t)$ iff $\epsilon$ is
false throughout $H_c$.

> **⟨2⟩1.** For each $r\in H_c$, step ⟨1⟩1 makes $tr$ a transport.
> If all signs agree, then $\epsilon(t)\oplus\epsilon(r)=\epsilon(t)$.
> Cancelling the common XOR term yields $\epsilon(r)=\mathrm{false}$.
>
> **⟨2⟩2.** Conversely, write any transport as $tr$ by ⟨1⟩1.
> If $\epsilon(r)=\mathrm{false}$, the character law gives
> $\epsilon(tr)=\epsilon(t)$.

For the pair in C1, ⟨1⟩4 and ⟨1⟩6 give the sign test on $H_c\cap K_d$.
A negative element there reverses the sign while preserving both coordinates.

## Scope

Composition requires witnesses of the two minima. No finiteness, totality or
decidable comparison is needed. Antisymmetry enters only in uniqueness.
The module supplies no group implementation or search procedure. A future
algorithm must establish the group and action laws and discharge H1 and H2.
The results make no claim about the concrete orbit checker or running time.
