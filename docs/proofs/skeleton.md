# Changing coordinates without losing symmetries

[Lean definitions and theorems](../../lean/Canon/Skeleton.lean) ·
[Rust transporter queries](../../src/transport.rs) ·
[Exhaustive small tests](../../tests/transport.rs)

**Assume** a group $G$, a subgroup $H$, a right action on $X$ and an
antisymmetric comparison $\leq$ on objects. Write $g:x\to y$ for
$g\in H$ with $x^g=y$. Distinct labels give distinct arrows even if they
act identically on every object. Products act in written order.
For the two inputs we have witnessed minima $t:x\to c$ and $u:y\to d$
under $H$. A minimum is attainable and at most every attainable image.

**Claim** The minima decide equivalence. If they agree, the witness
$w=tu^{-1}$ and either endpoint stabiliser describe every arrow from
$x$ to $y$, including all signs. Normalising arrows preserves composition.
A readout on representatives extends uniquely to an invariant readout on
all inputs exactly when it respects their stabilisers.

## The action groupoid

**⟨1⟩1. Prove the orbit criterion** (`same_iff`).

> **⟨2⟩1.** The identity fixes its input. If $g:x\to y$ and $h:y\to z$,
> the action law gives $gh:x\to z$. Acting by $g^{-1}$ gives
> $g^{-1}:y\to x$. All three group labels belong to $H$ by subgroup
> closure (`Arrow.id`, `Arrow.then`, `Arrow.inv`).
>
> **⟨2⟩2.** If $c=d$, compose $t$ with $u^{-1}$ by ⟨2⟩1.
> Conversely, given $g:x\to y$, the arrows $gu$ and $g^{-1}t$ reach
> $d$ from $x$ and $c$ from $y$. Leastness gives $c\leq d$ and
> $d\leq c$, hence equality. QED.

**⟨1⟩2. Keep the morphisms** (`normalise_iff`, `normalise_id`,
`normalise_mul`, `change_coordinates`).

> **⟨2⟩1.** The map $g\mapsto t^{-1}gu$ takes arrows $x\to y$ to
> arrows $c\to d$ by ⟨1⟩1. Its inverse is $k\mapsto tku^{-1}$.
> In particular the entire automorphism group survives at a representative.
>
> **⟨2⟩2.** Identities go to identities. For $h:y\to z$ and
> $v:z\to e$, $(t^{-1}gu)(u^{-1}hv)=t^{-1}(gh)v$ by cancellation.
> Each object has an arrow to its representative, and distinct
> representatives have no connecting arrows by ⟨1⟩1. Thus this gives
> an equivalence with the full subgroupoid on chosen representatives.
>
> **⟨2⟩3.** Changing the paths to $t',u'$ gives
> $(t^{-1}gu)(u^{-1}u')=(t^{-1}t')(t'^{-1}gu')$.
> This proves naturality of the change of coordinates.

## Queries on two results

**⟨1⟩3. Establish that the groups agree** (`compatible_iff`).
In the signed-word application, first compare the position and label
counts separately. For valid stabiliser chains, sifting decides
membership by [the chain theorem](chain.md). If every generator on
one side sifts on the other, subgroup closure puts every product and
inverse there. Test both inclusions. Conversely, equal groups contain
every generator from either side. Equal generator lists suffice directly.
An incompatible group or domain is an error.

**⟨1⟩4. Characterise the transporter** (`bitorsor`, `member_iff`,
`contains_iff`, `order`).

> **⟨2⟩1.** Assume compatibility. If $c\ne d$, the set is empty
> by ⟨1⟩1. Otherwise $w=tu^{-1}:x\to y$. An arrow $g:x\to y$
> gives $gw^{-1}\in H_x$ and $w^{-1}g\in H_y$ by ⟨1⟩1.
> Either condition suffices by multiplication by $w$. Thus
> $\operatorname{Trans}(x,y)=H_x w=wH_y$.
>
> **⟨2⟩2.** Right multiplication by $w$ has inverse right
> multiplication by $w^{-1}$. A repetition-free list of $H_x$ therefore
> maps to a repetition-free list of precisely the arrows, preserving
> length. The dual argument applies to $H_y$. For finite groups we can
> return the order of $H_x$ without constructing either list.
>
> **⟨2⟩3.** By group cancellation $w^{-1}=ut^{-1}$.
> Sift $g(ut^{-1})$ in the source stabiliser. By ⟨2⟩1 and
> [the chain theorem](chain.md) this decides membership, including for
> candidates outside $H$. Signs and unused labels remain part of
> the signed embedding. The stabiliser hypothesis is exactly the
> conclusion `Coset.Exact.stabiliser`.
>
> **⟨2⟩4.** For a third witnessed result $v:z\to c$, the two
> witnesses compose to $(tu^{-1})(uv^{-1})=tv^{-1}$
> (`witness_mul`, `witness_inv`). QED.

**⟨1⟩5. Determine the possible signs** (`signs`).
Assume a Boolean character with multiplication given by XOR and a
nonempty transporter set. A negative source stabiliser generator $k$
gives a second arrow $kw$ with sign opposite to that of $w$ by ⟨1⟩4.
If every generator is positive, closure under products and inverses
makes every source fixer positive (`Coset.any_negative_iff`).
Every arrow then has the sign of $w$ by ⟨1⟩4. Hence a zero sign
means both signs are attainable.

## Transporting coefficient data

**⟨1⟩6. Prove descent.** Assume sets $F_x$ and maps $F(g):F_x\to F_y$
preserving identities and composition. For a common result type $Y$
consider readouts $f_c:F_c\to Y$ on chosen representatives. Lean allows
a family on all objects and uses its values only on representatives.

> **⟨2⟩1.** Two paths $a,b:x\to c$ differ by the target
> stabiliser element $b^{-1}a$. Thus invariance under $H_c$ implies
> $f_c F(a)=f_c F(b)$. Conversely take $x=c$ and $b=1$ to recover
> invariance under every $a\in H_c$ (`Fibres.independent_iff`).
>
> **⟨2⟩2.** Extend by $\bar f_x=f_c F(t)$. For $g:x\to y$ the
> representatives agree by ⟨1⟩1. Apply ⟨2⟩1 to $t$ and $gu$ to get
> $\bar f_y F(g)=\bar f_x$ (`Fibres.extend_invariant`).
>
> **⟨2⟩3.** At a representative the path is a stabiliser element,
> so $\bar f_c=f_c$ (`Fibres.extend_agrees`). Any invariant
> extension $k$ must satisfy $k_x=k_c F(t)=f_c F(t)$ and is therefore
> this one (`Fibres.extend_unique`). QED.

**Scope.** The descent theorem uses ordinary functorial transport.
It makes no linearity, projective or fusion assumptions. The membership
theorem presumes exact endpoint results and a valid chain. The Rust query
uses those computed values directly. Its correspondence with Lean and
allocation behaviour are tested separately.
