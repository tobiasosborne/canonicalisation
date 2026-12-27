# Schreier generators for a right action

**Module** [Canon.Schreier](../../lean/Canon/Schreier.lean)

A discovery tree supplies one path to each point. To generate the
stabiliser, take **every** forward edge, including loops and edges omitted
from the tree. Follow the tree to the source, traverse the edge, then
undo the tree path to its target. Multiply these paths in the original
group. Two paths with the same effect on points can carry different
group elements.

## Hypotheses and claims

**H1.** Assume a group $G$ and a right action on $X$ as in
[Composition](composition.md). Thus $x^1=x$ and $(x^g)^h=x^{gh}$.
Fix $x\in X$ and a list $S$ of elements of $G$. Set
$H=\langle S\rangle$, $V=\{x^g:g\in H\}$ and
$H_x=\{g\in H:x^g=x\}$. In Lean, [`Closure`](../../lean/Canon/Schreier.lean#L22)
builds finite expressions from the identity, elements satisfying a
predicate, multiplication and inversion. `Generated K S` takes list
membership as that predicate. [`InOrbit`](../../lean/Canon/Schreier.lean#L38)
means membership in $V$.

**H2.** Assume a [`Transversal`](../../lean/Canon/Schreier.lean#L42)
$t:X\to G$ with $t_x=1$ and, for $v\in V$, $t_v\in H$ and $x^{t_v}=v$.
Values elsewhere are arbitrary. Define
[`correction` and `IsSchreier`](../../lean/Canon/Schreier.lean#L47) by

$$
D(v,g)=t_v g t_{v^g}^{-1},\qquad
R=\{D(v,s):v\in V,\ s\in S\}.
$$

**Prove**

- **C1.** $R\subseteq H_x$ and $\langle R\rangle=H_x$. This needs
  neither finiteness nor faithfulness. The list $S$ may omit inverses.
- **C2.** Given a finite list $L$ with $v\in L\iff v\in V$, compute
  a generating list $T$ of length $|L||S|$ for $H_x$. A single sift
  tests $g\in H$ by testing $x^g\in L$ and $g t_{x^g}^{-1}\in\langle T\rangle$.
- **C3.** Given H1 and decidable equality of points, recover $L$ and H2
  from an accepted [orbit tree](orbit.md) for the original generators.
  [`fromTree`](../../lean/Canon/Schreier.lean#L331) returns a generating
  list for $H_x$ on success and fails exactly when the orbit check fails.
- **C4.** Given H1, H2 and $L$ as in C2, a proposed shorter list $U$
  generates $H_x$ iff its entries belong to $H_x$ and every forward
  correction belongs to $\langle U\rangle$.

## Group words and stabiliser generation

**⟨1⟩1. Relate subgroup membership to indexed words**
([`generated_iff_word`](../../lean/Canon/Schreier.lean#L202)).
For the word witness only, form $S^\pm$ by appending the inverses of
the entries of $S$ in the same order. Then $g\in H$ iff some list of
zero-based indices into $S^\pm$ evaluates to $g$.

> **⟨2⟩1. Evaluation.** [`evalWord`](../../lean/Canon/Schreier.lean#L174)
> returns $1$ on the empty word. At a head index it looks up the letter
> and multiplies it by the result on the shorter tail, propagating a
> failed lookup. Induction on the first word and associativity give
> $\operatorname{eval}(uv)=\operatorname{eval}(u)\operatorname{eval}(v)$
> for valid words ([`evalWord_append`](../../lean/Canon/Schreier.lean#L190)).
>
> **⟨2⟩2. Soundness.** Induction on a successful evaluation gives a
> product of listed elements, hence membership in their subgroup
> ([`evalWord_generated`](../../lean/Canon/Schreier.lean#L181)).
> Every letter of $S^\pm$ is in $H$. Induction on `Closure` replaces
> each leaf by its membership proof in $H$, preserving the identity,
> products and inverses ([`Closure.lift`](../../lean/Canon/Schreier.lean#L30)).
>
> **⟨2⟩3. Completeness.** Induct on the expression for $g\in H$,
> constructing words for both $g$ and $g^{-1}$.
>
> > **⟨3⟩1.** For $1$ take two empty words. For $s\in S$ use the two
> > singleton indices in the respective halves of $S^\pm$.
> >
> > **⟨3⟩2.** For $ab$ concatenate the words for $a,b$ and those for
> > $b^{-1},a^{-1}$, respectively. Apply ⟨2⟩1 and
> > $(b^{-1}a^{-1})(ab)=1$. Here and below $pq=1$ implies $p=q^{-1}$
> > by multiplying on the right by $q^{-1}$
> > ([`eq_inv`](../../lean/Canon/Schreier.lean#L82)).
> >
> > **⟨3⟩3.** For inversion swap the two words since $(a^{-1})^{-1}=a$.
>
> **⟨2⟩4. QED.** The first word from ⟨2⟩3 gives the missing implication
> of ⟨2⟩2. This also applies to words in any output list $T$.

**⟨1⟩2. Every forward correction belongs to $H_x$**
([`correction_spec`](../../lean/Canon/Schreier.lean#L63)).
In fact let $v\in V$ and $g\in H$.

> **⟨2⟩1.** The identity witnesses $x\in V$. If $v=x^a$ with $a\in H$,
> then $v^g=x^{ag}\in V$ by H1
> ([`InOrbit.root` and `InOrbit.act`](../../lean/Canon/Schreier.lean#L55)).
>
> **⟨2⟩2.** By H2 both representatives belong to $H$, so $D(v,g)\in H$.
> Also $x^{t_v g}=v^g=x^{t_{v^g}}$. Apply
> [`Composition.relative_transport`](../../lean/Canon/Composition.lean#L61)
> to get $x^{D(v,g)}=x$. Take $g=s\in S$ for the claim.

**⟨1⟩3. Telescope along arbitrary expressions**
([`telescope`](../../lean/Canon/Schreier.lean#L94)).
Prove $D(v,g)\in\langle R\rangle$ for every $v\in V$ by induction
on the expression for $g\in H$. Keep the starting vertex arbitrary.

> **⟨2⟩1. Identity and letters.** $D(v,1)=t_v t_v^{-1}=1$
> ([`correction_one`](../../lean/Canon/Schreier.lean#L71)).
> For $s\in S$, $D(v,s)\in R$ by definition.
>
> **⟨2⟩2. Product.** Apply the induction hypotheses at $v$ and $v^a$,
> the latter in $V$ by ⟨1⟩2. Cancel the two middle representatives to get
> ([`correction_mul`](../../lean/Canon/Schreier.lean#L76))
>
> $$
> D(v,a)D(v^a,b)=t_v a t_{v^a}^{-1}t_{v^a} b t_{(v^a)^b}^{-1}=D(v,ab).
> $$
>
> **⟨2⟩3. Inverse.** Set $u=v^{a^{-1}}\in V$ by ⟨1⟩2. By ⟨2⟩2
> and ⟨2⟩1, $D(v,a^{-1})D(u,a)=D(v,1)=1$. Thus
> $D(v,a^{-1})=D(u,a)^{-1}$
> ([`correction_inv`](../../lean/Canon/Schreier.lean#L88)).
> Apply the induction hypothesis at $u$ and closure under inversion.
> This is why only forward edges are needed.

**⟨1⟩4. Prove C1** ([`schreier_generates`](../../lean/Canon/Schreier.lean#L107)).

> **⟨2⟩1.** By ⟨1⟩2 every generator lies in $H$ and fixes $x$.
> The identity fixes $x$. Two fixers $a,b$ satisfy $x^{ab}=(x^a)^b=x$,
> and $x^{a^{-1}}=(x^a)^{a^{-1}}=x$. Induction on `Closure` therefore
> gives $\langle R\rangle\subseteq H_x$.
>
> **⟨2⟩2.** If $g\in H_x$, then by ⟨1⟩3 and H2,
> $g=t_x g t_x^{-1}=D(x,g)\in\langle R\rangle$.
>
> **⟨2⟩3. QED.** Both inclusions hold in $G$. In particular every
> element of $H$ acting trivially on all points belongs to $\langle R\rangle$.

## Finite enumeration and sifting

**⟨1⟩5. Prove C2.** Assume H1, H2 and the stated coverage of $L$.

> **⟨2⟩1. Enumerate.** [`generators`](../../lean/Canon/Schreier.lean#L134)
> maps $s\mapsto D(v,s)$ over $S$ for each $v$ in $L$, concatenating
> the rows in list order. Both loops traverse finite lists. Each row has
> length $|S|$, giving $|L||S|$ entries including identities and repeats
> ([`generators_length`](../../lean/Canon/Schreier.lean#L137)).
>
> **⟨2⟩2. Exactness.** Membership in the concatenation means precisely
> that some row and column produce the element. Substitute the coverage
> of $L$ to obtain membership in $R$
> ([`mem_generators`](../../lean/Canon/Schreier.lean#L144)).
> Apply `Closure.lift` in each direction and ⟨1⟩4 to get
> $\langle T\rangle=H_x$ ([`generators_exact`](../../lean/Canon/Schreier.lean#L148)).
>
> **⟨2⟩3. Sift** ([`sift_iff`](../../lean/Canon/Schreier.lean#L156)).
> If $g\in H$, then $v=x^g\in L$. By H2 and ⟨1⟩2,
> $g t_v^{-1}=D(x,g)\in H_x=\langle T\rangle$.
> Conversely, $v\in L$ ensures $t_v\in H$ by H2. If the residue lies
> in $\langle T\rangle$, multiply it on the right by $t_v$ to recover
> $g\in H$. This discharges both tests for one chain level.

## From a forward discovery tree

**⟨1⟩6. A finite, duplicate-free list closed under $S$ is closed under $H$**
([`closed_act`](../../lean/Canon/Schreier.lean#L263)).
Induct on $g\in H$. Identity, generator and product cases follow from
H1, forward closure and successive application of the induction hypotheses.
For the inverse case assume $v\mapsto v^a$ maps the list into itself.

> **⟨2⟩1.** Acting by $a^{-1}$ recovers each source by H1. Thus the
> image list has distinct entries and the same length as the input.
>
> **⟨2⟩2.** A missing vertex could be prepended to the image list.
> That would give a longer duplicate-free subcollection of the input,
> contradicting `List.Nodup.length_le_of_subset`.
>
> **⟨2⟩3.** Each listed $v$ thus equals $u^a$ for a listed $u$,
> so $v^{a^{-1}}=u$ is listed. Only the point list needs to be finite.

**⟨1⟩7. Recover the orbit and transversal.** Assume
`checkOrbit (steps A S) x edges = some L`. By
[`checkOrbit_iff`](../../lean/Canon/Orbit.lean#L122), this supplies a
duplicate-free tree rooted at $x$ and closure under the forward moves.

> **⟨2⟩1. Lift paths** ([`follows_eval`](../../lean/Canon/Schreier.lean#L251)).
> [`steps`](../../lean/Canon/Schreier.lean#L241) maps each original
> generator to its point action without changing its index. Induct on
> a path from $y$ to $z$. The empty path lifts to $1$. For a head index
> selecting $s$ and a tail lifting to $a$ with $(y^s)^a=z$, ⟨1⟩1 and
> H1 give the lift $sa\in H$ with $y^{sa}=z$.
>
> **⟨2⟩2. Coverage** ([`checked_orbit`](../../lean/Canon/Schreier.lean#L298)).
> Each listed point has a path from $x$ by
> [`Extract.pathTo_spec`](../../lean/Canon/Extract.lean#L53), so ⟨2⟩1
> puts it in $V$. Conversely $x$ is listed and ⟨1⟩6 includes all of $V$.
>
> **⟨2⟩3. Representatives** ([`treeTransversal`](../../lean/Canon/Schreier.lean#L316)).
> [`treeTransport`](../../lean/Canon/Schreier.lean#L312) finds the point
> index, reconstructs the path and evaluates it on $S$. The root index
> is zero and its path empty. For any $v\in V$, ⟨2⟩2 supplies a valid
> index. Path recovery and ⟨2⟩1 give $t_v\in H$ and $x^{t_v}=v$.
> The default identity for a failed lookup is unreachable on $V$.

**⟨1⟩8. Prove C3.**

> **⟨2⟩1. Acceptance.** `fromTree` maps the enumeration over the result
> of `checkOrbit`. Hence it returns `none` exactly on a failed orbit
> check ([`fromTree_none_iff`](../../lean/Canon/Schreier.lean#L336)).
> A malformed parent, an invalid generator index, a repeated discovery
> or a missing successor fails that check.
>
> **⟨2⟩2. Termination.** Replay consumes the finite edge list. Parent
> recovery uses the destination index as fuel, sufficient because each
> parent is earlier. Lookup scans finite lists, evaluation shortens the
> path and enumeration terminates by ⟨1⟩5. There is no group traversal.
>
> **⟨2⟩3. QED.** On success substitute the coverage and representatives
> from ⟨1⟩7 into ⟨1⟩5. For every $g$,
> `Generated K out g ↔ Generated K S g ∧ A.Fixes x g`
> ([`fromTree_exact`](../../lean/Canon/Schreier.lean#L340)).

**⟨1⟩9. Prove C4** ([`stabiliser_iff`](../../lean/Canon/Schreier.lean#L351)).

> **⟨2⟩1. Necessity.** If $\langle U\rangle=H_x$, each entry of $U$
> belongs to $H_x$ and every forward correction lies in $\langle U\rangle$
> by ⟨1⟩2 and coverage of $L$.
>
> **⟨2⟩2. Sufficiency.** Assume the two checks pass. By ⟨1⟩4, each
> entry of $U$ is in $\langle R\rangle$, so `Closure.lift` gives
> $\langle U\rangle\subseteq\langle R\rangle$. Coverage ensures that
> every member of $R$ was tested against $\langle U\rangle$. Applying
> `Closure.lift` again gives the opposite inclusion.
>
> **⟨2⟩3. QED.** Use ⟨1⟩4 to identify $\langle R\rangle$ with $H_x$.
> A checker with an exact membership test for the next group can now
> test the edge corrections one at a time.

## Using the result

Given an orbit check proof `h`, apply
`sift_iff (treeTransversal h) (checked_orbit h) g` to strip one
representative. A caller with cached representatives can instead supply
its own H2 and coverage proof to `generators_exact` and `sift_iff`.
The tree implementation recomputes paths on lookup. It has no resource
budget and proves no running-time bound or correspondence with Rust.
A complete chain also needs a proof that its final subgroup is trivial.

**Regression checks.** [`Examples.hidden_kernel`](../../lean/Canon/Schreier.lean#L390)
uses addition in $\mathbb Z/4$ acting on a bit by parity. With $S=[1]$
and the single discovery edge $(0,0)$, the representatives are $0,1$.
The two corrections are $0+1-1=0$ and $1+1-0=2$. Filtering all four
elements independently for fixers also gives $[0,2]$.
[`Examples.distinct_lifts` and `boundary_cases`](../../lean/Canon/Schreier.lean#L396)
check two indices with the same point action, an empty generator list,
a singleton orbit, omitted closure, an invalid index, a duplicate discovery
and a forward parent.
[`Examples.noncommuting`](../../lean/Canon/Schreier.lean#L429) rotates
then reflects a triangle. Reversing the letters changes the endpoint.
All examples use kernel reduction and run with `lake build Canon.Schreier`
from the `lean` directory.
