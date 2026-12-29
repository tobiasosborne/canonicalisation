# Why pruning preserves the entire stabiliser

[Canon.Coset](../../lean/Canon/Coset.lean) ·
[Concrete bounds and compact replay](coset-replay.md) ·
[Transport between inputs](skeleton.md)

Consider two leaves with the same least word. The difference between
their transports can be the only sign-reversing symmetry. In particular,
a lower bound equal to the best word does **not** justify discarding the
branch. The proof below establishes a stronger invariant than minimum
preservation.

**Assume** a subgroup $H$ of a group $G$ acting on the right on two
sets. The point action $B$ has a [valid stabiliser chain](chain.md)
for $H$. The object action $A$ on a partially ordered set may have a
kernel. Products act in written order. Fix an input $x$, a proposed
minimum $c$ with $u\in H$ and $x^u=c$, and a list $R$ of retained
elements of $H$ fixing $x$. Write $L=\langle R\rangle$.

At depth $i$, let $J$ be the subgroup represented by the suffix of the
chain. A row $(i,t)$ covers $tJ$, so $t$ acts **before** the remaining
subgroup. For any proposed bound require the implication
`BoundValid`, proved for the [word bound](coset-replay.md#concrete-pruning).

**Claim** When the verifier accepts, $c$ is the least image,
$\operatorname{Trans}(x,c)=Lu$ and $L=H_x$. The reported sign gives
exactly the possible signs at the minimum. The statement covers each
accepted proof irrespective of the strategy that discovered it.

## The coverage invariant

**⟨1⟩1. Identify the suffix subgroup.** All representatives of a valid
chain belong to the initial subgroup. Conversely, [sift](chain.md)
each element, stripping one representative at a time. The terminal
residue is identity, so the representative list generates the subgroup.
Apply the same argument after each stabilisation (`reps_generate`,
`suffix_valid`). This proof needs no faithfulness of the object action.

**⟨1⟩2. Prove coverage by induction on a derivation** (`Covered.sound`).
For every $h\in J$ we prove one of the following.

$$
\big(c\le x^{th}\ \land\ x^{th}\ne c\big)
\qquad\text{or}\qquad
\exists k\in L,\quad th=ku .
$$

> **⟨2⟩1. Split.** Let $r$ range over the representatives for the next
> base point $b$. Sift $h^{-1}$ at $b$. For the matching $r$ we have
> $h^{-1}r^{-1}\in J_b$, hence $h=r^{-1}d$ for $d\in J_b$. Conversely
> every such product belongs to $J$. Apply induction at $tr^{-1}$ to
> $d$ (`split_covers`).
>
> **⟨2⟩2. Prune.** A verified lower bound $a$ satisfies
> $c\le a$, $c\ne a$ and $a\le x^{th}$ for all $h\in J$. By
> transitivity $c\le x^{th}$. Equality would give $a\le c$, hence
> $a=c$ by antisymmetry, a contradiction.
>
> **⟨2⟩3. Reuse an equal word.** Suppose $x^t=x^s$ for an earlier
> row with the same suffix. Retain $k=ts^{-1}$, which fixes $x$ by
> [relative transport](composition.md#consequences-for-transports).
> For each $h\in J$, $th=k(sh)$. Induction at $s$ gives the same
> image comparison or a factorisation $sh=ju$ with $j\in L$.
> In the latter case use $kj\in L$ (`reuse_covers`).
>
> **⟨2⟩4. Transfer by a fixer.** The checker verifies a retained
> fixer $k$ with $kt=sd$ for $d\in J$. Apply induction at $s$ to
> $dh$. The images agree. A factorisation $s(dh)=ju$ gives
> $th=k^{-1}ju$. See the
> [transfer derivation](coset-replay.md#covering-siblings-by-a-retained-fixer).
>
> **⟨2⟩5. Collapse.** Check $c\le x^t$ and that every generator in a
> spanning list $D$ for $J$ fixes $x^t$. Closure gives $x^{th}=x^t$.
> A strictly worse image is settled. In a tie retain $tu^{-1}$ and
> each $tdt^{-1}$ for $d\in D$. Conjugation preserves products and
> inverses. Thus $tht^{-1}\in L$ by induction on a generating expression
> for $h$ (`conjugate_generated`). Now
> $th=(tht^{-1})(tu^{-1})u$.
>
> **⟨2⟩6. QED.** These are the constructors of `Covered`. An
> induction over derivations allows common subproofs to be reused.

## From rows to the answer

**⟨1⟩3. Verify that replay constructs a derivation** (`verify_certified`).

> **⟨2⟩1.** Check $u$ by full sifting and $x^u=c$ by evaluation.
> Define $R$ as the concatenation of all emissions. The induction
> hypothesis on the previously checked keys asserts membership of
> their prefixes in $H$ and coverage with this common $R$.
>
> **⟨2⟩2.** Reject a depth outside the chain or a prefix failing
> full sifting. For a split require every key of ⟨1⟩2.⟨2⟩1 earlier
> in the table. Pruning needs the checked strict bound. Reuse and
> transfer require earlier keys at the same depth. A collapse tests
> the suffix representatives from ⟨1⟩1. Thus the relevant premises
> of ⟨1⟩2 hold. Every emitted element lies in $H$ and fixes $x$ by
> the equalities in its case. For collapse, use $x^{td}=x^t$ to
> check the conjugates (`rule_sound`).
>
> **⟨2⟩3.** Insert the key and continue on the shorter list.
> Earlier facts remain valid. There is no recursive dereference of an
> unverified key. At the end require $(0,1)$, yielding root coverage
> for $H$ and the promised condition on $R$ (`replay_sound`). QED.

**⟨1⟩4. Recover every transporter and fixer** (`cosetSearch_exact`).

> **⟨2⟩1.** By ⟨1⟩3, $L\subseteq H_x$. In particular every $ku$
> with $k\in L$ reaches $c$. Apply ⟨1⟩2 at the root. Every image
> is strictly worse or is $c$, and every transport to $c$ factors
> through $u$ on the left by $L$.
>
> **⟨2⟩2.** For $f\in H_x$, $fu$ is a transport to $c$. By
> ⟨2⟩1, $fu=ku$ for some $k\in L$. Cancel $u$ to obtain $f=k$.
> Hence $L=H_x$. Together with ⟨1⟩3 this proves `verify_exact`.

**⟨1⟩5. Check signs.** For a character into Boolean XOR the identity
is positive and inversion preserves the bit. A negative generator in
$R$ suffices for both signs at $c$ by ⟨1⟩4. Conversely if all are
positive then so is all of $L$, by closure under products and inverses
(`any_negative_iff`). The only possible sign is then the bit of $u$.
This proves `Exact.signs` and `Exact.zero_iff`. QED.

The [reference producer](coset-replay.md#construction-without-an-assumed-minimum)
gives an existence argument separate from soundness. A truncated search
or rejected trace provides no classification.
