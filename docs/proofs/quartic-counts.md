# Exact quartic counts

[Guide, tables and commands](../quartic-counts.md) · [Lean entry point](../../lean/Canon/QuarticCounts.lean) · [Rust engine](../../src/quartic_counts.rs)

**Assume** $n$ interchangeable vertices with four slots each. Write
$G_n=S_4\wr S_n$ for the permutations of the $4n$ slots that preserve the
vertices as blocks, so $|G_n|=24^n n!$. Let $M_n$ be the set of perfect
matchings of the slots. $G_n$ acts by $(g\cdot m)=g\,m\,g^{-1}$. Let $W$ be a
rational representation of $S_4$ of finite dimension with character $\chi$.
$G_n$ acts on $W^{\otimes n}$ by permuting the factors and acting inside each
one. Put

$$
a_n(W)=\dim\bigl(W^{\otimes n}\otimes\mathbb Q[M_n]\bigr)^{G_n}.
$$

**Prove**

* **A** $a_n$ is a character average. For trivial $W$ it is the number of
  diagrams, the orbits of $G_n$ on $M_n$.
* **E** The $a_n$ are the coefficients of an explicit formal Gaussian
  integral, and integrating its variables in ascending order computes them.
* **L** A changed local polynomial counts the contractions without loops.
* **C** The connected counts follow from the $a_n$ by division.
* **Z** The residues used by the engine determine the integers $a_n$.
* **M** For $W=(2,2)$ and metric dimension $N\ge 2n$, $a_n$ is the dimension of the
  $O(N)$-invariant polynomials of degree $n$ in an algebraic curvature tensor.

| Part | Status |
|---|---|
| A and E | Paper proof and Lean theorems for every $n$ |
| Tables through $n=7$ (scalar) and $n=8$ (curvature) | Lean kernel evaluation |
| C, inversion of the multiset counts | [Paper and Lean](connected.md) for every degree and kernel replay of four pairs of columns through degree 100 |
| L, the symmetric algebra identification in C, Z and M | Paper proof here, with tests of the implementation |
| Correspondence of the Rust code with these formulas | Tests only |

Lean names below are in `Canon.QuarticCounts`. The Lean elimination is an
executable reference on exact rationals. It shares the mathematics of the
Rust engine but not its packed keys, primes or bounds.

## A. Averages over the symmetry group

**⟨1⟩1. Orbits.** For a finite group acting on a finite set,
$\sum_g|\mathrm{Fix}(g)|=|G|\cdot|\text{orbits}|$ (`Action.burnside`).

> **⟨2⟩1.** Count the pairs $(g,x)$ with $g\cdot x=x$ by $x$. Choose a
> representative $r$ of the orbit of $x$ and $t$ with $t\cdot r=x$. Then
> $g\mapsto gt$ is a bijection from the stabiliser of $x$ to
> $\{g:g\cdot r=x\}$ (`Action.coset`).
>
> **⟨2⟩2.** For fixed $r$ these sets partition $G$ as $x$ runs over the
> orbit. Each orbit therefore contributes $|G|$. QED.

**⟨1⟩2. Invariants.** The dimension of the invariants of any finite group on
a finite-dimensional rational space is the average trace.

> **⟨2⟩1.** The average $P$ of the group elements satisfies $gP=P$, by
> reindexing the sum. Hence $P^2=P$, and $Pv=v$ iff $v$ is invariant.
>
> **⟨2⟩2.** An idempotent matrix has trace equal to the dimension of its
> image (`idempotent_dimension`). Write $P=BC$ with the least possible
> inner size $k$. Then the columns of $B$ and the rows of $C$ are
> independent, since a dependence would shorten the factorisation. From $P^2=P$ we get
> $B(CB-1)C=0$, hence $CB=1$ and $\operatorname{tr}P=\operatorname{tr}CB=k$. If $Pv=v$
> then $v=B(Cv)$, so the $k$ columns of $B$ are a basis of the image. QED.

**⟨1⟩3. Conclude A.** Write $g=(\pi;s_1,\dots,s_n)$ and
$\chi_n(g)=\operatorname{tr}(g\mid W^{\otimes n})$. Then

$$
a_n=\frac1{24^n n!}\sum_{g\in G_n}\chi_n(g)\,|\mathrm{Fix}(g\mid M_n)|.
$$

> **⟨2⟩1.** On a basis of labels and matchings the diagonal entry of $g$ is
> the diagonal tensor entry if $g$ fixes the matching and zero
> otherwise. Apply ⟨1⟩2 (`contraction_dimension`). The operators compose
> because a product of sums over the labels is a sum over functions.
>
> **⟨2⟩2.** For trivial $W$ every $\chi_n(g)=1$, so ⟨1⟩1 gives the number of
> orbits (`scalar_average`). QED.

`contraction_dimension` states more than an equality of numbers. It gives
$a_n$ explicit invariant functions such that every invariant function has
unique coordinates in them. `Diagram n` is by definition the quotient of
the matchings by the relabellings, and `card_wreath` computes $|G_n|$.

## E. The generating function

### Fixed matchings

**⟨1⟩4. Matchings fixed by one permutation.** Let $\sigma$ have cycle lengths
$c$. The number $f(c)$ of matchings $m$ with $m\sigma=\sigma m$ depends only
on $c$. It satisfies $f(\varnothing)=1$ and

$$
f(a\mathbin{::}c)=[2\mid a]\,f(c)+\sum_{i:\,c_i=a}a\,f(c\setminus c_i).
$$

> **⟨2⟩1.** Fix a point $x$ of the first cycle. The matching commutes with
> $\sigma$, so $m(x)$ determines $m$ on the whole cycle and has the same period
> $a$ as $x$.
>
> **⟨2⟩2.** If $m(x)=\sigma^i x$, then $m^2=1$ gives $a\mid 2i$. There is no
> fixed point, so $i=a/2$ and $a$ is even. This choice is valid and
> leaves a fixed matching of the other cycles.
>
> **⟨2⟩3.** Otherwise $m(x)$ is one of the $a$ points of another cycle of
> length $a$. Each choice extends to a unique equivariant pairing of the
> two cycles and leaves a fixed matching of the rest. QED.

Lean: `peel` gives the bijections and `count_cons` the recurrence.

**⟨1⟩5. Gaussian moments.** Let $X_1,X_2,\dots$ be independent, where $X_j$ is
Gaussian with mean $[2\mid j]$ and variance $j$. Write $E$ for the expectation
on polynomials. Then $f(c)=E\prod_iX_{c_i}$.

> **⟨2⟩1.** With $m$ cycles of length $j$ and none of that length elsewhere,
> ⟨1⟩4 separates a factor $\mu_j(m)$ with $\mu_j(0)=1$, $\mu_j(1)=[2\mid j]$ and
> $\mu_j(m)=[2\mid j]\mu_j(m-1)+(m-1)j\,\mu_j(m-2)$ (`count_replicate`).
>
> **⟨2⟩2.** This is the recurrence for the moments of $X_j$, by integration by
> parts. Only these moments are used. No integral converges or needs to
> converge below, because $E$ is applied to polynomials. QED.

### Cycles of vertices

**⟨1⟩6. Contract the cycle through one vertex.** Extend the action by a fixed
permutation with cycle lengths $c$ on separate slots. Set

$$
A_n(c)=\frac1{24^n n!}\sum_{g\in G_n}\chi_n(g)\,f\bigl(\mathrm{cyc}(g)\cup c\bigr),
\qquad
\kappa_\lambda=\sum_{s\in S_4,\ \mathrm{cyc}(s)=\lambda}\chi(s).
$$

Then $A_0(c)=f(c)$, and for $n>0$

$$
n\,A_n(c)=\sum_{r=1}^{n}\frac1{24}\sum_\lambda\kappa_\lambda\,A_{n-r}(r\lambda\cup c).
$$

> **⟨2⟩1.** Suppose the first vertex lies on a cycle of $r$ vertices. There
> are $(n-1)!/(n-r)!$ choices of the others in cyclic order. Among the $24^r$
> choices of their slot permutations, every return permutation $s$ around
> the cycle occurs $24^{r-1}$ times.
>
> **⟨2⟩2.** The trace on the $r$ tensor factors is $\chi(s)$, since contracting
> the matrices around the cycle gives the trace of their product.
>
> **⟨2⟩3.** A slot returns to its vertex after $r$ steps, moved by $s$. A cycle
> of $s$ of length $\ell$ gives a cycle of $r\ell$ slots, so the vertex cycle
> contributes the slot cycles $r\lambda$ with $\lambda=\mathrm{cyc}(s)$.
>
> **⟨2⟩4.** The other $n-r$ vertices carry an arbitrary element of $G_{n-r}$.
> Sum over $r$ and $s$ and divide by $24^n n!$. QED.

Lean avoids choosing a cyclic order. It follows the path from one vertex and
either closes it or absorbs the next vertex (`weighted_option`). The
statement about slot cycles is `slotType_cycles`. `Records` says that a
finite table holds the $\kappa_\lambda$. The conclusion is `average_step` with
`average_zero`.

**⟨1⟩7. The exponential formula.** Set
$F(p_1,p_2,p_3,p_4)=\frac1{24}\sum_\lambda\kappa_\lambda\prod_ip_{\lambda_i}$. Then

$$
\boxed{\;\sum_{n\ge0}a_nz^n=E\exp\Bigl(\sum_{r\ge1}\frac{z^r}{r}
F(X_r,X_{2r},X_{3r},X_{4r})\Bigr)\;}
$$

> **⟨2⟩1.** Every coefficient of $z^n$ in the exponential is a polynomial, so $E$
> applies to it. Let $B_n(c)$ be the coefficient of $z^n$ in
> $E\bigl(\prod_iX_{c_i}\exp(\cdots)\bigr)$.
>
> **⟨2⟩2.** Differentiate the exponential by $z$ and multiply by $z$. The result is
> the recurrence of ⟨1⟩6 for $B_n(c)$, with one summand for each $r$
> and $\lambda$ (`expand_derivative`).
>
> **⟨2⟩3.** $B_0(c)=f(c)=A_0(c)$ by ⟨1⟩5. The recurrence determines all later
> values since $n\ne0$ (`expand_unique`). Hence $A_n(c)=B_n(c)$, and
> ⟨1⟩3 with $c=\varnothing$ gives the claim (`average_expand`). QED.

The two main cases are

$$
F_{\rm scalar}=\tfrac1{24}\bigl(p_1^4+6p_1^2p_2+3p_2^2+8p_1p_3+6p_4\bigr),\qquad
F_{(2,2)}=\tfrac1{12}\bigl(p_1^4+3p_2^2-4p_1p_3\bigr).
$$

`scalar_records` and `riemann_records` prove these tables by listing the 24
permutations. The Lean representation for $(2,2)$ acts on the differences
of the three pairings of the four slots.

### Elimination

**⟨1⟩8. Finitely many exponents.** Give $X_j$ the weight $j/4$. In the
coefficient of $z^k$ every monomial has weight at most $k$. This also holds
after some variables are integrated. So through $z^N$ only $j\le4N$ occur,
with exponents at most $4N/j$.

> Each monomial of $z^rF(X_r,\dots,X_{4r})$ has $\sum\ell e_\ell=4$, hence weight
> exactly $r$. Products add both quantities. Integration removes a variable
> and leaves the power of $z$ unchanged. QED.

**⟨1⟩9. Integrate in ascending order.** Multiply by the exponential of a
summand no later than the integration of its least variable. The result
after the last variable is $\sum_{n\le N}a_nz^n$ modulo $z^{N+1}$.

> **⟨2⟩1.** The summands commute, so their exponentials may be multiplied in
> any order.
>
> **⟨2⟩2.** $E$ is a product of expectations over single variables. A factor that
> does not contain $X_j$ passes through the expectation over $X_j$.
>
> **⟨2⟩3.** Integrate $X_1,X_2,\dots$ in turn. Before $X_j$ is integrated, include
> every summand whose least variable is $X_j$. All remaining summands
> are free of $X_j$, so ⟨2⟩2 applies. By ⟨1⟩8 the process ends at
> $j=4N$. QED.

Lean: `value_raise` includes a summand, `value_integrate` integrates a
variable and `value_eliminate` iterates the two. The theorem

```lean
theorem series_exact (h : Records K R)
    (slots : ∀ t ∈ K, t.2 ≠ [] ∧ ∀ i ∈ t.2, 0 < i ∧ i ≤ 4) (le : n ≤ top) :
    (K.series top)[n]? = some (average R n [])
```

holds for every integer matrix representation $R$ of the slot permutations
and every maximum degree. `diagram_count` identifies the value with the
number of orbits for scalar vertices. `curvature_count` is the instance for
$(2,2)$, and `contraction_dimension` interprets its value as a dimension.
Kernel evaluation of `series` gives `scalar_table`, `riemann_table` and hence
`diagrams_seven` and `curvature_basis_eight`.

### The engine's arrangement

These steps concern the tables in
[elimination.rs](../../src/quartic_counts/elimination.rs). They are not in Lean.

**⟨1⟩10. Few open variables.** Distinct variables share a monomial only
through $X_r^2X_{2r}$ and $X_rX_{3r}$. While $X_j$ is integrated, the state involves
only variables $X_i$ with $j\le i\le3j$. If $\kappa_{211}=0$ then only $X_j$ and
$X_{3j}$ occur. In general the variables that occur number at most
$2+\log_2(3j)$.

> **⟨2⟩1.** The monomials of $F$ in two variables are $p_1^2p_2$ and $p_1p_3$. The
> variables split into independent sets under $j\sim2j$ and $j\sim3j$, and $E$
> of the product is the product over these sets.
>
> **⟨2⟩2.** A variable $X_i$ with $i>j$ enters only by a coupling from $i/2$ or
> $i/3$, which has been integrated or is $X_j$ itself. So $i\le3j$. Without $p_1^2p_2$
> the independent sets are $s,3s,9s,\dots$, which gives the second claim.
>
> **⟨2⟩3.** Within one set all indices are $s2^a3^b$ with $s$ prime to 6. For
> each $a$ with $s2^a<3j$ exactly one $b\ge0$ has $j\le s2^a3^b<3j$. There
> are at most $1+\log_2(3j)$ such $a$. The index $3j$ adds one. QED.

**⟨1⟩11. Odd variables have even powers.** When $X_j$ with $j$ odd is
integrated, all its powers in the integrand are even.

> **⟨2⟩1.** The summands that contain only $X_j$ are multiples of $X_j^4$, and of
> $X_j^2$ in part L. The summand $p_1^2p_2$ contributes $X_j^2$ if it involves $X_j$ as $p_1$. It
> cannot involve $X_j$ as $p_2$, because $j$ is odd.
>
> **⟨2⟩2.** The other source of $X_j$ is $X_{j/3}X_j$. Induct along $s,3s,9s,\dots$.
> At $X_{j/3}$ the incoming powers are even. The mean is zero, so only even
> total powers have a nonzero moment. An even total leaves an even number
> of factors $X_{j/3}X_j$. The coupling $X_jX_{3j}$ itself is included in the same
> way when the moment of $X_j$ is taken. QED.

**⟨1⟩12. Line products.** Multiplying by $\sum_it_i(z^dX_j^p)^i$ is an independent
polynomial product on each line of exponents in direction $(d,p)$.

> The product at $(k,e)$ is $\sum_it_i\,A(k-id,e-ip)$. It uses only entries on the
> same line. By ⟨1⟩8 the entries with $4k<je+w$ vanish, where $w$ is
> four times the weight of the other variables. The loops visit each line
> once, from the entry whose predecessor vanishes or lies outside the table. The
> summands in $X_j$ alone are $z^jX_j^4$, $z^{j/2}X_j^2$ and $z^{j/4}X_j$, where
> the index allows them. All are powers of one of them, so the engine
> multiplies by the exponential of their sum at once. QED.

**⟨1⟩13. Packed exponents.** The exponent of $X_i$ takes $\lfloor\log_2(4N/i)\rfloor+1$
bits by ⟨1⟩8. By ⟨1⟩10 the fields from $X_j$ to $X_{3j}$ must fit one 128-bit
key. For fixed $j$ their total width does not decrease with $N$. Enumerating
every $j$ at the largest accepted degree $N=10000$ gives at most 85 bits, at
$j=48$. The engine also asserts the width and would stop rather than wrap.

## L. Contractions without loops

**⟨1⟩14.** Restrict $M_n$ to matchings that join no two slots of the same
vertex. The formula of ⟨1⟩7 holds with

$$
\begin{aligned}
24F^\circ={}&24F-(6\kappa_{1111}+\kappa_{211})p_1^2-(\kappa_{211}+2\kappa_{22})p_2\\
&+3\kappa_{1111}+\kappa_{211}-\kappa_{22}-\kappa_4 .
\end{aligned}
$$

> **⟨2⟩1.** Let $m$ be a matching fixed by $g$. Then $g$ permutes the loops of $m$.
> Sum $(-1)^{\#\text{cycles of }g\text{ on }L}$ over the $g$-invariant sets $L$ of
> loops of $m$. These $L$ are the unions of cycles, so the sum is one if $m$ has no
> loop and zero otherwise.
>
> **⟨2⟩2.** Exchange the sums. The number of loop-free fixed matchings is a signed
> sum over invariant sets $L$ of disjoint pairs within vertices, weighted
> by the number of fixed matchings of the remaining slots.
>
> **⟨2⟩3.** On a cycle of $r$ vertices with return permutation $s$, restriction to
> one vertex is a bijection from invariant sets to the $s$-invariant sets
> of disjoint pairs among its four slots. It preserves the number of
> cycles of pairs. The remaining slot cycles are $r$ times those of $s$
> on the remaining slots. So the derivation in ⟨1⟩6 and ⟨1⟩7 applies with a
> changed local polynomial.
>
> **⟨2⟩4.** The nonempty invariant sets are as follows. QED.

| $s$ | Invariant sets of pairs | Terms added to $\prod p_{\lambda_i}$ |
|---|---|---|
| identity | six single pairs, three double pairs | $-6p_1^2+3$ |
| $(ab)$ | $\{ab\}$, $\{cd\}$, both | $-p_1^2-p_2+1$ |
| $(ab)(cd)$ | $\{ab\}$, $\{cd\}$, both, and two exchanged double pairs | $-2p_2+1-2$ |
| $(abc)$ | none | $0$ |
| $(abcd)$ | the two exchanged diagonals | $-1$ |

The added monomials have weight at most $r$, so ⟨1⟩8 to ⟨1⟩13 still hold.

## C. Connected counts

**⟨1⟩15.** Let $c_k$ be the dimension of the part of
$(W^{\otimes k}\otimes\mathbb Q[M_k])^{G_k}$ supported on connected matchings.
Then $\sum_na_nz^n=\prod_{k\ge1}(1-z^k)^{-c_k}$, also without loops.

> **⟨2⟩1.** $G_n$ preserves the partition of the vertices into connected
> components up to relabelling, so invariants split by component type.
> Averaging identifies invariants with coinvariants.
>
> **⟨2⟩2.** $W^{\otimes n}\otimes\mathbb Q[M_n]$ is the direct sum, over set partitions of
> the vertices, of tensor products of the connected spaces of the blocks.
> Taking coinvariants first inside the blocks and then under exchanges
> of blocks gives the degree $n$ part of the symmetric algebra on
> $\bigoplus_kC_k$ with $\dim C_k=c_k$. Exchanges of blocks bring no
> sign because $G_n$ permutes the factors of $W^{\otimes n}$ without one.
>
> **⟨2⟩3.** The Hilbert series of a symmetric algebra is the stated product. For
> trivial $W$ this counts multisets of connected diagrams. QED.

**⟨1⟩16.** With $b_k=\sum_{d\mid k}d\,c_d$, $n\,a_n=\sum_{k=1}^nb_ka_{n-k}$. This
determines $c_n$ from $a_0,\dots,a_n$.

> Take $z\,\mathrm d/\mathrm dz$ of the logarithm of ⟨1⟩15 and compare
> coefficients. Since $a_0=1$, the equation at $n$ gives $b_n$, and then $n\,c_n$ is
> $b_n$ minus the terms of the proper divisors. The engine checks that
> every subtraction is nonnegative and that $n$ divides the result. QED.

[Recovering the connected part](connected.md) proves the same result directly
for exponent vectors, including the converse for any finite prefix.

## Z. Exact integers from residues

**⟨1⟩17. Reduction is defined.** Let $p>4N+24$ be prime. The coefficients through $z^N$ are
obtained with denominators that are products of integers at most
$\max(4N,24)$. The calculation therefore takes place in the rationals with
denominator prime to $p$, and its image in $\mathbb F_p$ is $a_n\bmod p$, since
$a_n$ is an integer by ⟨1⟩3.

**⟨1⟩18. A bound from exploration codes.** The function `upper_bound` returns
$B$ with $a_n\le B$ for all $n\le N$.

> **⟨2⟩1.** Explore a diagram from any vertex. While a vertex already seen has a
> free slot, take the earliest such vertex and one of its free slots.
> Record whether the partner lies on a new vertex or, if not, the position
> of its vertex in the order of discovery. When no slot is free, continue
> at any unseen vertex.
>
> **⟨2⟩2.** The records determine how many edges join each pair of positions.
> Two diagrams with the same records are therefore equivalent, by
> matching up the edge ends at every vertex.
>
> **⟨2⟩3.** Let $o$ slots be free on $v$ seen vertices. A new vertex leads to
> $o+2$ free slots. Otherwise $o-2$ remain, and the partner's vertex has
> one of the $o-1$ other free slots. This allows at most $\min(o-1,v)$
> positions. The recursion in the code adds these choices, so its value
> $D(N)$ is at least the number of diagrams with $N$ vertices.
>
> **⟨2⟩4.** $D(n)\le D(N)$ for $n\le N$. After a complete record for $n$ vertices
> the recursion can start $N-n$ new vertices, each with two loops.
>
> **⟨2⟩5.** The matchings in one orbit contribute the invariants of $W^{\otimes n}$
> under a stabiliser, of dimension at most $(\dim W)^n$. Hence
> $B=\max(\dim W,1)^ND(N)$ suffices. QED.

**⟨1⟩19. Reconstruction.** The engine uses distinct primes $p_i$ between $2^{61}$
and $2^{62}$. The first $k$ satisfy $p_1\cdots p_k>2^{61k}>B$. One more prime is
appended. Garner's digits of the residues then give $a_n$, and the last
digit is zero.

> **⟨2⟩1.** Every natural number below $p_1\cdots p_{k+1}$ is uniquely
> $d_1+d_2p_1+\dots+d_{k+1}p_1\cdots p_k$ with $0\le d_i<p_i$, and its
> residues determine the digits in turn. As $a_n\le B<p_1\cdots p_k$ its last
> digit vanishes.
>
> **⟨2⟩2.** The engine stops if a last digit is not zero. This detects errors in the
> arithmetic but is not needed for ⟨2⟩1. QED.

**⟨1⟩20. Word arithmetic.** Montgomery reduction is applied only to inputs
below $p\,2^{64}$, and no intermediate value overflows 128 bits.

> Since $p<2^{62}$, four products of residues add to less than
> $4p^2<p\,2^{64}$. The accumulator is below $p\,2^{64}$ before each group of four,
> hence below $p\,2^{65}<2^{127}$ after it. One conditional subtraction restores the
> bound. Reduction of $x<p\,2^{64}$ forms $(x+qp)/2^{64}<2p$ with $q<2^{64}$, and one
> subtraction gives the residue. The moduli are certified by
> Miller–Rabin with the first twelve primes as bases. That test is
> exact below 318665857834031151167461
> ([Sorenson and Webster](https://arxiv.org/abs/1509.00864)). QED.

## M. Meaning for a metric

Let $V$ be a real vector space of dimension $N$ with a positive metric. Let
$K(V)\subset V^{\otimes4}$ be the algebraic curvature tensors. These are
antisymmetric in $ab$ and in $cd$, symmetric under exchange of the pairs, and
satisfy the cyclic identity.

**⟨1⟩21. The slot representation.** $K(V)\cong\mathrm{Hom}_{S_4}(W,V^{\otimes4})$ where $W$
is the irreducible representation $(2,2)$.

> **⟨2⟩1.** A tensor with the four symmetries is the same as an equivariant map
> to $V^{\otimes4}$ from the module with one generator $R_{abcd}$ and
> those relations.
>
> **⟨2⟩2.** Without the cyclic identity this module has the basis
> $R_{abcd},R_{acdb},R_{adbc}$. The identity divides it by the line of their
> sum. A transposition negates the sum, so the line carries the sign character.
>
> **⟨2⟩3.** On the three basis elements the traces for the cycle types
> $1111,211,22,31,4$ are $3,-1,3,0,-1$. Subtract the sign character
> $1,-1,1,1,-1$. This leaves $2,0,2,-1,0$, the character of $(2,2)$. QED.

**⟨1⟩22.** For $N\ge2n$ the $O(N)$-invariant polynomials of degree $n$ on $K(V)$
have dimension $a_n(W)$.

> **⟨2⟩1.** The metric identifies $K(V)$ with its dual. Averaging over the compact
> group $O(N)$ is exact and commutes with $G_n$. By ⟨1⟩21 the space in
> question is $\mathrm{Hom}_{G_n}\bigl(W^{\otimes n},(V^{\otimes4n})^{O(N)}\bigr)$.
>
> **⟨2⟩2.** By the first fundamental theorem for $O(N)$, $(V^{\otimes4n})^{O(N)}$ is
> spanned by the products $g_m$ of $2n$ metrics, one for each $m\in M_n$. We
> use this classical theorem without proof.
>
> **⟨2⟩3.** For $N\ge2n$ the $g_m$ are independent. Given $m$, place
> $e_1,\dots,e_{2n}$ of an orthonormal basis on its $2n$ pairs. The component of
> $g_{m'}$ at this basis tensor is one if $m'=m$ and zero otherwise.
>
> **⟨2⟩4.** Hence the space is $\mathrm{Hom}_{G_n}(W^{\otimes n},\mathbb R[M_n])$. Its
> dimension is the average of $\chi_n(g^{-1})|\mathrm{Fix}(g)|$. A rational character
> takes the same value on $g$ and $g^{-1}$, so this is ⟨1⟩3. QED.

**⟨1⟩23.** For $N\ge2n$ the same holds for totally trace-free curvature
tensors and the count without loops.

> **⟨2⟩1.** Let $\Pi$ be the orthogonal projection of $V^{\otimes4n}$ onto the tensors
> whose traces within each factor vanish. It commutes with $G_n$ and
> $O(N)$. Its kernel $U$ is the sum of the images of metric
> insertions into pairs of slots of one vertex.
>
> **⟨2⟩2.** If $m$ has a loop then $\Pi g_m=0$. So the $\Pi g_m$ without loops span
> the invariants of the image.
>
> **⟨2⟩3.** They are independent. A relation gives a combination of loop-free
> $g_m$ in $U^{O(N)}$. Averaging the insertion maps shows that $U^{O(N)}$ is spanned by
> the $g_m$ with a loop, and ⟨1⟩22⟨2⟩3 makes the coefficients zero. Now
> repeat ⟨1⟩22⟨2⟩4 with loop-free matchings. QED.

For $N<2n$ there are further relations and $a_n$ is only an upper bound for
the $O(N)$-invariants. Invariants of $SO(N)$ that use the orientation are not
counted. Factors commute. Derivatives of the curvature are not covered.

## Cost

**⟨1⟩24.** Count operations on residues for one prime. If $\kappa_{211}=0$, as for
curvature, the elimination through $z^N$ takes $O(N^3)$ operations and $O(N^2)$
memory. For general $W$ both are $N^{O(\log N)}$.

> **⟨2⟩1.** Let $\kappa_{211}=0$. By ⟨1⟩10 the table for $X_j$ has at most
> $(N+1)(4N/j+1)$ entries. Each lies on one line of each local
> factor, and lines have at most $1+4N/j$ steps since the factors have degree at
> least $j/4$. The line products take $O(N\cdot(N/j)^2)$ operations.
> Pairing with the moments for each of at most $N/j+1$ powers of $X_{3j}$ takes
> the same order. For $j>N$ the powers of $X_j$ are at most three and there is
> no coupling, so the cost is $O(N)$ for each $j$. Sum over $j\le4N$ with
> $\sum j^{-2}<2$. The product over the independent sets takes another
> $O(N)$ products of $O(N^2)$ operations.
>
> **⟨2⟩2.** In general the exponents of at most $2+\log_2(12N)$ variables, each at
> most $4N$, describe a state. This gives $N^{O(\log N)}$ rows of $N+1$ residues.
> The work for each row is polynomial in $N$. QED.

The bound in ⟨1⟩18 satisfies $\log_2B=O(N\log N)$ for fixed $W$, so the number
of primes is $O(N\log N)$. The direct sum over conjugacy classes in
[classes.rs](../../src/quartic_counts/classes.rs) visits every class with a
nonzero character. For scalar vertices their number is the coefficient of $x^n$ in
$\prod_k(1-x^k)^{-5}$, which grows faster than any power of $n$. The general bound
in ⟨1⟩24 is an upper bound. It does not show that scalar counting requires more
than polynomial time.

## Relation to earlier work

The derivation above is self-contained apart from ⟨1⟩22⟨2⟩2 and the cited
primality bound. The mathematics of parts A and E is not new.

* [Read (1959)](https://doi.org/10.1112/jlms/s1-34.4.417) enumerates graphs with
  prescribed degrees by superposition. OEIS
  [A129429](https://oeis.org/A129429) attributes the scalar case to equation
  (5.8) there.
* [Getzler and Kapranov](https://arxiv.org/abs/dg-ga/9408003), Theorems 8.13 and
  8.18, give the general statement for graphs with symmetric local data. They
  use the same formal Gaussian measure with a shifted mean for even index.
* [Weingart](https://arxiv.org/abs/2404.16355) tabulates invariants of the curvature tensor by
  metric dimension. The stable entries through degree 7 and the numbers of
  generators agree with $a_n$ and $c_n$. Theorem 1.1 there concerns the stable range
  $n<\tfrac12\dim V$, consistent with ⟨1⟩22.
