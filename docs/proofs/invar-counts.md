# Counting curvature scalars without writing them

[Library](../../src/invar.rs) · [Complete lists of identities](invar.md) ·
[Program](../../src/invar/counts.rs) · [Metrics](../../src/invar/geometry.rs)

Every column of the published tables has a formula in terms of characters. It uses no
contraction and no equation, so it checks the explicit calculation. It also says when a
list of dimension identities is long enough.

## Assumptions

**H1.** $W_\lambda$, $G$, the relations 1 to 4 and $D_{d,\lambda}$ are those of
[the main chapter](invar.md#assumptions). Stage $j$ imposes the first $j$ relations and
the slot symmetries, without tails. So `slots`, `cyclic`, `bianchi` and `commute` are
$j=1,2,3,4$.

**H2.** Let $p_i$, $h_i$ and $e_i$ be the power sums, complete and elementary symmetric
functions, $s_\nu$ the Schur functions and $h_m[F]$ the plethysm. It is the character of
the symmetric power $\operatorname{Sym}^m$.

**Theorem 1.** Let $F^{(j)}_k$ be

| Stage | Tensors of one factor with $k$ derivatives |
|---|---|
| slots | $h_2[e_2]\,p_1^k$ |
| cyclic | $s_{(2,2)}\,p_1^k$ |
| bianchi | $s_{(3,2)}\,p_1^{k-1}$, or $s_{(2,2)}$ for $k=0$ |
| commute | $s_{(k+2,2)}$ |

Let $F$ be the product of $h_m[F^{(j)}_k]$ over the different $k$ with multiplicities $m$,
and of $e_4$ in a dual case. The number of independent scalars of the case in dimension
$d$ is

$$
\sum_{\mu\,\vdash N/2,\ \ell(\mu)\le d}\langle F,s_{2\mu}\rangle .
$$

Without a bound on the rows, this is the pairing of $F$ with the character of all
matchings.

**Theorem 2.** Without a dimension, let $c_\lambda$ be the number of connected scalars of a
case and $t_\lambda$ that of all scalars. Then $t_\lambda$ is the sum, over all ways to
distribute the factors on an unordered list of scalars, of the numbers of multisets
with these cases.

**Status.** Paper proofs, with tests against explicit relations. Theorem 1 at the last
stage also counts exact relations, by the
[theorem on higher relations](invar.md#assumptions).

## Proof of Theorem 1

⟨1⟩1. **Matchings.** $W_\lambda$ is induced from the trivial representation of the
stabiliser of one matching. It contains $M^{\nu}$ exactly once if all rows of $\nu$ are even,
and not otherwise (Macdonald, *Symmetric Functions*, VII.2).

⟨1⟩2. **Dimension identities.** $D_{d,\lambda}$ is the sum of all $M^{2\mu}$ with more than
$d$ rows.

- ⟨2⟩1. $D_{d,\lambda}=\sum_S\alpha_SW_\lambda$ is a submodule, since
  $\sigma\alpha_S=\alpha_{\sigma S}\sigma$.
- ⟨2⟩2. If $\nu$ has at most $d$ rows, an alternation over $d+1$ letters vanishes on
  $M^\nu$. If it has more, some alternation does not. Then the sum contains a nonzero
  submodule of the irreducible $M^\nu$, hence all of it.

⟨1⟩3. **One idempotent per stage.** The relations of a stage are $eW_\lambda$ with an
idempotent $e$, and the remaining scalars are $fW_\lambda$ with $f=1-e$, as in step ⟨1⟩1 of
[Lemma C](invar.md#one-case). The dimension of $fM^\nu$ equals that of $f^*M^\nu$, as
$M^\nu$ is its own dual. By Schur–Weyl duality this is the multiplicity of $S_\nu(V)$ in
$f^*V^{\otimes N}$ for large $V$. That is the space of tensors with the symmetries of the
stage.

⟨1⟩4. **The tensors of one factor.** Two antisymmetric pairs that can be exchanged give
$\operatorname{Sym}^2\Lambda^2V$, with free derivatives. It is
$s_{(2,2)}+e_4$, and the cyclic sum is an alternation over all four slots that removes
$e_4$. The Bianchi identity for the innermost derivative leaves $S_1(V)$ by
[Lemma A](invar.md#one-factor) and free outer derivatives. Commuting derivatives leave
$S_k(V)$ with the diagram $(k+2,2)$, by the same lemma. Equal factors commute, which
gives the symmetric powers.

⟨1⟩5. **QED.** Add the multiplicities over all $\nu=2\mu$ with at most $d$ rows, by
⟨1⟩1 to ⟨1⟩4. The program expands $F=\sum_\rho F_\rho p_\rho$. It pairs $p_\rho$ with
$s_\nu$ to the character value $\chi^\nu(\rho)$, computed by the rule of Murnaghan and
Nakayama. Without a bound it pairs $p_\rho$ with the number of matchings that a
permutation of type $\rho$ fixes. For $n$ cycles of length $k$, a cycle can be paired with
itself in one way if $k$ is even, and with another in $k$ ways. So

$$
a_n=[k\text{ even}]\,a_{n-1}+(n-1)k\,a_{n-2}.
$$

**Proof of Theorem 2.** By [the last section on sources](invar-words.md#one-source-per-orbit)
the scalars form a polynomial algebra on the connected ones. A monomial is a multiset. The
program solves the resulting equation for $c_\lambda$, where only shorter cases enter.
**QED**

## The last column of the tables

In dimension four two volume forms multiply to a sum of products of metrics. So a product
of two dual scalars is an ordinary scalar. The paper removes one connected scalar for each
new relation of this kind.

**Theorem 3.** For $\{0,1,3\}$ this removes nothing, and 42 scalars remain.

⟨1⟩1. The factors have to be split into two sets with an even number of derivatives each.
The only possibility is $\{0\}^*$ and $\{1,3\}^*$.

⟨1⟩2. A scalar of $\{0\}^*$ contains the alternation of the four slots of one curvature, or
a contracted pair inside the antisymmetric tensor. Both vanish, the first by the cyclic
identity. **QED**

For every one of the 48 cases, the difference of the last two columns equals the number
of products of two connected dual scalars of Table 3. The sum is 51, as in the paper. In
general this number is only an upper bound. It is exact if these products are independent
of each other and of the products of ordinary scalars. Our tests confirm this on metrics
for the closures of $\{0,0,0,0\}$, $\{0,0,0,2\}$ and $\{0,1,3\}$.

## Evidence from metrics

`Geometry` chooses a polynomial metric with $g(0)=1$ and random integral coefficients. It
computes the curvature and its covariant derivatives at the origin modulo
$p=2^{61}-1$. The only denominators are powers of two.

**Theorem 4.** Assume that the evaluator is right. Let $m$ scalars have a nonsingular matrix
of values on $m$ metrics modulo $p$. Then they are linearly independent over
$\mathbb Q$ as functions of the metric.

⟨1⟩1. The values lie in $\mathbb Z[\frac12]$ and the matrix is their reduction modulo $p$.
So its determinant is not zero before reduction.

⟨1⟩2. **QED.** A rational dependence between the scalars would be one between the columns.

This is a rigorous lower bound, even though the metrics are random. For the closure of
$\{0,1,3\}$ in dimension four the 152 surviving scalars pass. The certified relations
express all 5159 scalars by them. So their number is exactly 152, and this argument uses
neither [completeness](invar.md) nor characters.

The converse test is weaker. A true identity vanishes on each metric. If a wrong one of
weight $\Lambda$ vanishes at one random point modulo $p$, this is an accident. All
13,728 relations of the main system vanish. With a changed sign, coefficient or tail
the tested ones do not.
