# Why reducing a sum one term at a time works

A change of dummy names can turn a long contraction into a familiar one.
Can we make that change **before** expanding a Bianchi identity, gluing
another contraction, or imposing a relation between different diagrams?

The answer depends on which equations we retain. The following result
describes the exact quotient. Its [Lean proof](../../lean/Canon/Coefficients.lean)
uses finite lists and works even when the set of possible diagrams is
infinite.

## The setting

**H1.** A permitted subgroup $H$ acts on presentations $X$ on the right.
An arrow $g:x\to y$ means $g\in H$ and $x^g=y$. A section supplies a
representative $c(x)$ constant on orbits and a particular arrow
$t_x:x\to c(x)$. It need not use the identity at a representative.
See [arrows and the skeleton](skeleton.md).

**H2.** At $x$ take a set of weighted terms $F_x$. Each arrow carries a
term $u$ to $u^g$ and respects identity and composition. Supply equations
$E_x$ between finite lists of these terms. Carrying both sides of any
such equation along an arrow gives an equation at its target. These
are `Fibres` and `Equations`. A term can already include its scalar.
For example, addition of like terms can be a defining equation.

**H3.** Addition is concatenation. Equality is the least congruence
closed under permutation of summands, the local equations and

$$
[x,u]=[x^g,u^g].
$$

Lean represents derivations by `Presentation.Equal`. In particular,
a repeated summand occurs with its full multiplicity.

**Claim.** Send $(x,u)$ to $(c(x),u^{t_x})$. Two sums are equal if and
only if, at every representative $c$, the resulting lists are equal
modulo $E_c$ and the action of $\operatorname{Aut}(c)$ alone.
For module presentations this is the finite-support direct sum

$$
\bigoplus_c (V_c)_{\operatorname{Aut}(c)}.
$$

The subscript denotes coinvariants, the quotient by differences $v-v^h$.
There is no division by a group order.

## Proof of the claim

⟨1⟩1. **Reduction preserves derivations.**

- ⟨2⟩1. Sending preserves each local equation by H2.
- ⟨2⟩2. On a transport equation for $g:x\to y$, the two sent terms
  are related by $t_x^{-1}g t_y$. This is a loop at $c(x)=c(y)$.
  See `send_rule` and `only_loops`.
- ⟨2⟩3. Maps of lists preserve permutation and concatenation. Induct
  over the derivation by `Presentation.Equal.map`. Changing any chosen
  paths leaves the reduced class fixed by the same loop argument
  (`paths_independent`).

⟨1⟩2. **Reduction reflects derivations.**

- ⟨2⟩1. Include the representative terms back among all terms. Each
  remaining rule is an original rule by `forget_rule`.
- ⟨2⟩2. Each term is equal to its sent and then included image by H3.
  The converse round trip at a representative uses the possibly
  nonidentity loop $t_c$. Apply this termwise by `round_trip` and
  `round_trip_site`.
- ⟨2⟩3. Compose both round trips with ⟨2⟩1. This gives `descend_iff`.
  On quotient classes the two additive maps are inverses of one
  another under composition by `restrict_add`, `include_add`,
  `include_restrict` and `restrict_include`.

⟨1⟩3. **Equality on the representatives separates by object.**

- ⟨2⟩1. Project to one object by deleting all other terms. Every
  remaining rule either becomes a local rule, a loop rule, or the
  equality of two empty sums. Use `pick_rule` and
  `Presentation.Equal.expand`.
- ⟨2⟩2. Conversely, tag the terms of a local derivation by that
  object. This is a valid derivation among the representatives
  (`tag_rule`). Tagging a projection gives exactly the corresponding
  sublist (`picked`).
- ⟨2⟩3. Take a finite list covering the sites in the two sums. Split
  off its first site by permutation, use ⟨2⟩2 there, and recurse on
  the remaining terms with the strictly shorter list. The empty
  covering list forces both sums to be empty. This also handles a
  duplicate site in the covering list.

⟨1⟩4. **QED** by ⟨1⟩1–3, formalised as `coordinate_iff`. Projection
uses decidable equality of representatives. The equivalence of
quotients in ⟨1⟩2 does not require that decision procedure.

## Composing before or after reduction

**Additional assumption.** A gluing operation $B(i,j)$ returns a finite
list of output terms, possibly empty. With either input generator fixed,
it sends every defining equation in the other variable to a derivable
output equality. The three systems may have different groups and fibres.

**Claim.** Gluing only the representative terms and reducing each result
gives exactly the reduction of the full distributed product.

⟨1⟩1. Extend $B$ to two lists by summing $B(i,j)$ over their Cartesian
product. Concatenation in the first variable is literal concatenation
of results. In the second variable the pieces interleave. Induction on
the first list moves them into two consecutive groups by a permutation
(`Pairing.append_right`).

⟨1⟩2. Hold one generator fixed and induct over a derivation in the
other input. A permutation of generators gives a permutation of the
expanded lists. Concatenation distributes and the remaining cases
follow by the assumption. Extend the fixed generator to a sum by
⟨1⟩1. Thus `Pairing.respects` gives a well-defined biadditive operation
on classes (`plus_left`, `plus_right`).

⟨1⟩3. On representative generators include the two inputs, glue and
send all outputs. The extension to lists agrees with doing those three
operations on classes by `Pairing.transfer_apply`. Including a reduced
input gives back its original class by the preceding proof.

⟨1⟩4. **QED** by `glue_commutes`. The compatibility premise is essential.
For example, a gluing that remembers a distinguished cut must transport
that cut too. The [Wick proof](wick.md) treats the subsequent step of
forgetting a cut and its effect on multiplicities.

## When an identity crosses orbits

**Additional assumption.** Supply an arbitrary family $D$ of extra
equations between sums. Their terms may involve several orbits.
Let $p$ be termwise reduction and $i$ inclusion.

**Claim.** Imposing $D$ before reduction has exactly the consequences of
imposing **all** equations $p(a)=p(b)$ for $(a,b)\in D$ after reduction.

⟨1⟩1. Each old rule projects by `send_rule`. Each new rule projects by
definition of `Presentation.image`. This proves the forward implication
by induction on the derivation.

⟨1⟩2. Include a projected new equation. Its left side $i p(a)$ is
equivalent to $a$ by the original rules. Apply the new rule $a=b$,
then the old equivalence $b=i p(b)$. Including an old rule was already
valid. Induct again and remove the two outer round trips.

⟨1⟩3. **QED** by `Presentation.impose_iff` and `mixed_iff`. Separate
blocks now provide coordinates for the *input* to the extra relations.
Those relations can couple the coordinates. The theorem does not say
that it suffices to generate the new equations at one arbitrary labelling,
or that a particular list of physical identities is complete.
