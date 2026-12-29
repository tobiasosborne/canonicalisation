# Fusion systems, gauges and the toric-code twist

[Guide](../fusion.md) · [Rust modules](../../src/fusion.rs) · [Ising in Lean](ising.md) · [Tests](../../tests/fusion.rs) · [Independent oracle](../../tests/fusion_oracle.py)

## Conventions

**Assume** a finite fusion ring with every multiplicity zero or one. Its
simple objects are $0,\dots,r-1$ with unit $0$, also written $1$ for a named
system. Write $c\in ab$ for an admissible vertex $a\,b\to c$. Let $K$ be a
field and $K^\times$ its nonzero elements.

An **F-system** assigns $F^{abc}_{d;ef}\in K$ to each $e\in ab$, $d\in ec$,
$f\in bc$, $d\in af$. It expands the tree $((ab)_e\,c)_d$ in the trees
$(a\,(bc)_f)_d$. It is **consistent** if every matrix $F^{abc}_d$ is
invertible and, for all admissible $a,b,c,d,e,f,g,h,t$,

$$
F^{ecd}_{t;fg}\,F^{abg}_{t;eh}
=\sum_j F^{abc}_{f;ej}\,F^{ajd}_{t;fh}\,F^{bcd}_{h;jg}.
\tag{P}
$$

Here $e\in ab$, $f\in ec$, $t\in fd$, $g\in cd$, $h\in bg$ and $t\in ah$.
An inadmissible factor makes its term zero.

**The gauge group** is $\mathcal G=(K^\times)^V$, one factor
$\Gamma^{ab}_c$ for each vertex. No factor is pinned, including those with a
unit leg. It acts by

$$
(\Gamma F)^{abc}_{d;ef}
=\frac{\Gamma^{ab}_e\,\Gamma^{ec}_d}{\Gamma^{bc}_f\,\Gamma^{af}_d}\,F^{abc}_{d;ef}.
\tag{G}
$$

These are the only identifications made below, unless a relabelling is
declared separately. The conventions are equations 10, 12 and 51 of
[Barkeshli et al.](https://arxiv.org/abs/1410.4540)

The code uses $K=\mathbb Q(\sqrt2)$ and $K=\mathbb Q(\sqrt2,i)$. Each
operation returns the exact reduced value or an overflow error. Coordinates
over $1,\sqrt2$ and over $1,i$ are unique, so coordinate equality decides
equality in $K$.

## A. Complete pentagon verification

**Claim A.** `verify` reports success exactly when the F-system is
consistent. It evaluates $\sum_{a,b,c,d,t}(\dim V^{abcd}_t)^2$ scalar equations,
where $V^{abcd}_t$ is the space of fusion trees.

**⟨1⟩1.** The left-nested trees $(e,f)$ and the right-nested trees $(g,h)$
index two bases of $V^{abcd}_t$. By associativity of the ring they have the
same size. The constructor checks equality of the two sizes for every
three-object block, which gives the four-object statement by two rebracketings.

**⟨1⟩2.** The nested loops range over all $(e,f)$, then all $(g,h)$ with the
same total. Each pair gives one equation and none is repeated. This proves
the count.

**⟨1⟩3.** The left side of (P) is the $(g,h)$ coordinate of the route through
$(ab)(cd)$. That route has at most one intermediate tree for a fixed pair.
The right side sums over the only free channel $j$ of the other route.
Thus the scalar equations are the matrix equation in full.

**⟨1⟩4.** Exact Gauss–Jordan elimination finds a nonzero pivot in every
column or proves that the matrix is singular.

**⟨1⟩5. QED** by ⟨1⟩1–4. The tests obtain the same counts by applying F to
superpositions of explicit trees, without using (P).

**Claim A′.** $\mathcal G$ preserves consistency.

**⟨1⟩1.** Substitute (G) into (P). In every term the factors at vertices
containing $j$ cancel, as does $\Gamma^{eg}_t$ on the left. Both sides acquire

$$
\frac{\Gamma^{ab}_e\Gamma^{ec}_f\Gamma^{fd}_t}{\Gamma^{cd}_g\Gamma^{bg}_h\Gamma^{ah}_t}.
$$

**⟨1⟩2.** A gauge multiplies the rows and columns of $F^{abc}_d$ by nonzero
scalars, so invertibility is preserved. **QED.**

## B. Diagonal form of the gauge action

Let $S$ be the set of nonzero F-symbols, $m=|S|$ and $n=|V|$. By (G) there is
$A\in\mathbb Z^{m\times n}$ with
$(\Gamma F)_k=F_k\prod_v\Gamma_v^{A_{kv}}$ for $k\in S$. For an integer row
$u$ write $F^u=\prod_k F_k^{u_k}$.

**Claim B.** If `GaugeLattice::new` succeeds, it returns distinct pivot
symbols $k_1,\dots,k_\rho$, degrees $g_i\ge1$, integer rows $T_i$ and $I_k$
for the other symbols, and $U\in GL_n(\mathbb Z)$ with these properties.

1. $T_iAU=g_i\,\epsilon_{c_i}$ for distinct columns $c_i$, and $I_kAU=0$.
2. $T_i$ is the unit row of $k_i$ plus a combination of earlier $T_j$.
   $I_k$ is the unit row of $k$ plus a combination of all $T_j$.
3. The rows $T_i$ and $I_k$ together form a basis of $\mathbb Z^m$.

The output depends only on the fusion rules and on $S$.

**⟨1⟩1. Invariant.** Before each round, processed rows satisfy 1. Every
remaining row vanishes in all processed columns. It equals the unit row of
its symbol plus a combination of processed rows.

> **⟨2⟩1.** Choose the first remaining nonzero row of least gcd $g$.
> Euclid's algorithm subtracts multiples of the column with the smallest entry.
> The other entries become smaller than it, so the minimum decreases until
> one nonzero entry is left. These are unimodular operations on unprocessed
> columns. Processed rows are zero there and do not change. The survivor is
> $\pm g$, and a column sign makes it $g$.
>
> **⟨2⟩2.** If $g$ fails to divide an entry of this column in a remaining
> row, the function returns `UnsupportedTorsion`. Otherwise subtract the
> quotient multiple of the pivot row from each remaining row. This clears the
> column and changes the monomial by the same combination.

**⟨1⟩2. Termination.** Each round removes one row. The loop stops when every
remaining row is zero. Those rows are the $I_k$.

**⟨1⟩3.** Properties 1 and 2 are the final invariant. Order the symbols with
the pivots first. By 2 the transition matrix is unitriangular, which proves 3.

**⟨1⟩4.** Every choice inspects only $A$ and the fixed symbol order, giving
the last assertion. **QED.** Checked arithmetic returns an error before any
exponent can wrap.

## C. Normal form and equivalence

**Claim C.** Let $F,F'$ be F-systems on one ring for which Claim B applies.

1. $F'=\Gamma F$ for some $\Gamma\in\mathcal G$ iff the supports agree,
   $F^{I_k}=F'^{I_k}$ for every $k$, and $F'^{T_i}/F^{T_i}$ is a $g_i$-th power
   in $K^\times$ for every $i$.
2. If every $F^{-T_i}$ is a $g_i$-th power, the orbit of $F$ contains exactly
   one system whose pivot symbols all equal one.
3. The stabiliser of $F$ is isomorphic to
   $(K^\times)^{n-\rho}\times\prod_i\mu_{g_i}(K)$.

**⟨1⟩1. Coordinates.** Since $U$ is invertible over $\mathbb Z$, every
gauge has the unique form $\Gamma_v=\prod_c y_c^{U_{vc}}$. Then
$(\Gamma F)^{T_i}=y_{c_i}^{g_i}F^{T_i}$ and $(\Gamma F)^{I_k}=F^{I_k}$ by B1.

**⟨1⟩2.** By B3, the values $F^{T_i},F^{I_k}$ determine each nonzero $F_k$ as
an integer monomial, and any nonzero values occur.

**⟨1⟩3. Prove 1.** Multiplication by nonzero scalars preserves the support.
The remaining conditions are necessary by ⟨1⟩1. Conversely choose roots
$y_{c_i}$ of the ratios and set the other $y_c$ to one. The coordinates of
$\Gamma F$ and $F'$ agree, so ⟨1⟩2 gives $\Gamma F=F'$.

**⟨1⟩4. Prove 2.** By B2 and induction on $i$, all pivot symbols equal one
iff all $F^{T_i}=1$. Such a system has prescribed $T$ coordinates and the
$I$ coordinates of $F$, so it is unique by ⟨1⟩2. It exists by ⟨1⟩3.

**⟨1⟩5. Prove 3.** By ⟨1⟩1 and ⟨1⟩2, $\Gamma$ fixes $F$ iff
$y_{c_i}^{g_i}=1$ for all $i$. The other coordinates are free. **QED.**

`canonicalise` computes the system in 2 and returns its gauge. It reports
`MissingSquareRoot` if the hypothesis fails for degree two. `equivalence`
decides 1 for degrees at most two and applies the gauge it returns. For a
higher degree both accept the value one and otherwise return
`UnsupportedTorsion`. A
negative answer names the failed condition. The caller can recheck
$I_kA=0$ or $T_iA\in 2\mathbb Z^n$ with `Monomial::weight` and the values with
`Monomial::evaluate`. No step in Claims B and C uses the pentagon.

**Corollary C′ (unit normalisation).** Suppose $F$ and $F'=\Gamma F$ both have
$F^{abc}=1$ whenever a leg is the unit. Then $\Gamma^{a1}_a$ and
$\Gamma^{1b}_b$ all equal $\Gamma^{11}_1$. Unrestricted gauges therefore
give the same equivalence relation on such systems as gauges
preserving the vacuum convention of Barkeshli et al.

**Proof.** By (G), $F^{a1b}_c$ is multiplied by $\Gamma^{a1}_a/\Gamma^{1b}_b$.
This is one for all $a,b$. **QED.**

### Replaying supplied witnesses

**Assume** two F-systems on a common fusion ring, and arithmetic that
completes. **Claim** Acceptance by the witness verification methods implies
the corresponding assertion for the supplied tables.

**⟨1⟩1.** A positive witness acts by (G) at every admissible entry.
Equality with the second table proves the transport. For a canonicalisation,
reconstruct the pivot indices from the original support and require one at
every pivot of the transported table. Claim C gives uniqueness. Neither
check needs to solve a root equation.

**⟨1⟩2.** A negative witness either gives a coordinate with exactly one
zero or a monomial on common nonzero support. Check the index range,
all weights, and the reported values against the original tables. Zero
weights and unequal values obstruct equivalence by Claim C. Even weights
and a nonsquare ratio obstruct equivalence because every possible
multiplier is a square. Neither of these checks constructs a lattice.

**⟨1⟩3.** For a declared list of relabellings require either a successful
transport for one listed index, or one separation per index with no missing
or extra entries. The relabellings are rechecked on the source fusion rules.
The empty list offers no possible transports. Include the identity to
permit pure gauge changes. QED by ⟨1⟩1–2.

[Lean scope and certificate arguments](category.md#proof-coverage-for-the-fusion-algorithms)
give the abstract gauge criteria. The [reduced Ising theorem](ising.md#deriving-the-table-from-the-pentagon)
checks the eleven determining equations in the kernel.

## D. The Ising fusion rules

Let the simple objects be $1,\psi,\sigma$ with $\psi^2=1$,
$\psi\sigma=\sigma\psi=\sigma$ and $\sigma^2=1+\psi$. For $\tau\in K$ define
$F_\tau$ by $F^{\psi\sigma\psi}_\sigma=F^{\sigma\psi\sigma}_\psi=-1$ and

$$
F^{\sigma\sigma\sigma}_\sigma=\tau\begin{pmatrix}1&1\\1&-1\end{pmatrix}
\quad\text{in channels }1,\psi,
$$

with every other symbol equal to one. The fixed-species toric-code twist has
$\tau=\kappa/\sqrt2$ and $\kappa=\pm1$.

**Claim D.** Over any field $K$, the map $\tau\mapsto F_\tau$ is a bijection
from $\{\tau\in K:2\tau^2=1\}$ to gauge classes of consistent F-systems on
these fusion rules.

**⟨1⟩1. There are 136 equations.** Count words by the number $s$ of legs
$\sigma$. For $s=0,1,2,3,4$ there are $16,32,24,8,1$ words, with
$1,1,2,1,2$ totals of dimension $1,1,1,2,2$. The sum of squared dimensions is
$16+32+48+32+8=136$.

**⟨1⟩2. $F_\tau$ is consistent if $2\tau^2=1$.** The displayed matrix has
determinant $-2\tau^2=-1$. The difference of the two sides of (P) is a
polynomial in $\tau$ with integer coefficients. All 136 vanish at
$\tau=1/\sqrt2$ by exact evaluation, checked in the kernel by
[the Ising proof](ising.md). The primitive polynomial $2\tau^2-1$ is the
minimal polynomial up to scale. By Gauss's lemma it divides each difference
over $\mathbb Z$. They vanish in every $K$ in which $2\tau^2=1$.

**⟨1⟩3. Fix the gauge.** Let $F$ be consistent. All one-by-one matrices are
nonzero.

> **⟨2⟩1. Unit legs.** Take $b=c=1$ in (P). Cancelling $F^{a1d}_e\ne0$ gives
> $F^{a1d}_e=F^{a11}_aF^{11d}_d$, and all-unit legs give $F^{111}_1=1$.
> Set $\Gamma^{a1}_a=1/F^{a11}_a$, $\Gamma^{1d}_d=F^{11d}_d$ and other factors one.
> At $a=d=1$ these agree. Afterwards $F^{a11}=F^{11d}=F^{a1d}=1$.
> With $c=d=1$, (P) becomes $F^{ab1}_f=(F^{ab1}_f)^2$. With $a=b=1$ it gives
> $F^{1cd}_h=(F^{1cd}_h)^2$. Thus every symbol with a unit leg equals one.
>
> **⟨2⟩2. Three more symbols.** Choose
> $\Gamma^{\psi\psi}_1$, then $\Gamma^{\sigma\psi}_\sigma$, then
> $\Gamma^{\sigma\sigma}_1$. By (G) they multiply $F^{\psi\psi\sigma}_\sigma$,
> $F^{\sigma\psi\sigma}_1$ and $F^{\psi\sigma\sigma}_1$ respectively by their
> first power. No factor changes a symbol set earlier in this list, so all
> three can be set to one. No vertex with a unit leg changes, so ⟨2⟩1 persists.

**⟨1⟩4. Solve the equations.** Write
$w=F^{\psi\psi\psi}_\psi$, $\beta=F^{\psi\sigma\psi}_\sigma$,
$\gamma=F^{\sigma\psi\psi}_\sigma$, $p=F^{\psi\sigma\sigma}_\psi$,
$q=F^{\sigma\psi\sigma}_\psi$, $r_x=F^{\sigma\sigma\psi}_x$ and
$M=F^{\sigma\sigma\sigma}_\sigma$. Each row is one instance of (P).

| Legs $abcd$ | $(e,f;g,h;t)$ | Equation | Conclusion |
|---|---|---|---|
| $\psi\psi\sigma\sigma$ | $(1,\sigma;1,\psi;1)$ | $1=p$ | $p=1$ |
| $\psi\psi\sigma\sigma$ | $(1,\sigma;\psi,1;\psi)$ | $w=p$ | $w=1$ |
| $\sigma\psi\psi\sigma$ | $(\sigma,\sigma;\sigma,\sigma;1)$ | $1=\gamma$ | $\gamma=1$ |
| $\psi\sigma\psi\sigma$ | $(\sigma,\sigma;\sigma,1;\psi)$ | $pq=\beta p$ | $q=\beta$ |
| $\psi\sigma\sigma\psi$ | $(\sigma,1;\sigma,1;\psi)$ | $pr_\psi=r_1w$ | $r_\psi=r_1$ |
| $\sigma\sigma\psi\psi$ | $(1,\psi;1,\sigma;1)$ | $1=\gamma r_1r_\psi$ | $r_1^2=1$ |
| $\psi\sigma\sigma\sigma$ | $(\sigma,1;1,\sigma;\sigma)$ | $M_{11}=M_{\psi1}$ | $M_{\psi1}=M_{11}$ |
| $\sigma\sigma\sigma\psi$ | $(1,\sigma;\sigma,1;\sigma)$ | $M_{11}=\gamma M_{1\psi}r_1$ | $M_{1\psi}=r_1M_{11}$ |
| $\psi\sigma\sigma\sigma$ | $(\sigma,1;\psi,\sigma;\sigma)$ | $\beta M_{1\psi}=M_{\psi\psi}$ | $M_{\psi\psi}=\beta r_1M_{11}$ |
| $\sigma\sigma\sigma\sigma$ | $(1,\sigma;1,\sigma;1)$ | $1=M_{11}^2+M_{1\psi}M_{\psi1}$ | $1=(1+r_1)M_{11}^2$ |
| $\sigma\sigma\sigma\sigma$ | $(1,\sigma;1,\sigma;\psi)$ | $0=M_{11}^2+M_{1\psi}M_{\psi1}q$ | $0=(1+r_1q)M_{11}^2$ |

The tenth row excludes $r_1=-1$, so $r_1=1$. This leaves no solution in
characteristic two. Put $\tau=M_{11}$. Then
$2\tau^2=1$ and $\tau\ne0$. The last row gives $q=\beta=-1$, hence $F=F_\tau$.
Thus every class contains some $F_\tau$ with $2\tau^2=1$.

**⟨1⟩5. The classes are distinct.** By Claim E,
$F^{\sigma\sigma\sigma}_{\sigma;11}F^{\sigma1\sigma}_{1;\sigma\sigma}=\tau$
is gauge invariant. **QED.** The oracle independently finds every solution in
the gauge of ⟨1⟩3 over seven prime fields. There are none over
$\mathbb F_2,\mathbb F_3,\mathbb F_5,\mathbb F_{11}$ and two over
$\mathbb F_7,\mathbb F_{17},\mathbb F_{23}$.

**Claim D′ (corruption).** Reversing the sign of $M_{\psi\psi}$ in $F_\tau$
breaks exactly 12 equations.

**⟨1⟩1.** Among equations with one leg $\psi$ and three legs $\sigma$, eight
contain $M_{\psi\psi}$, once each. Both sides are single nonzero terms, so
all eight fail.

**⟨1⟩2.** For four legs $\sigma$ the long side is
$M_{ej}\,F^{\sigma j\sigma}_t\,M_{jg}$ summed over $j$. The pairs
$(e,g)=(1,\psi)$ and $(\psi,1)$ each contain $M_{\psi\psi}$ linearly, for both
totals $t$. These four equations change. The pair $(\psi,\psi)$ contains its
square and does not change. The pair $(1,1)$ does not contain it.

**⟨1⟩3. QED** since a unit leg leaves no entry of $M$ or the same entry on both
sides. The corrupted matrix is also singular.

## E. Indicator and SPT stacking

**Claim E.** For a self-dual simple object $a$ the scalar
$t_a=F^{aaa}_{a;00}\,F^{a0a}_{0;aa}$ is invariant under $\mathcal G$.

**Proof.** By (G) the two factors are multiplied by
$\Gamma^{0a}_a/\Gamma^{a0}_a$ and $\Gamma^{a0}_a/\Gamma^{0a}_a$. **QED.**

In a unitary system with strict unit, $t_a=\varkappa_a/d_a$ by equation 13 of
Barkeshli et al., where $\varkappa_a=\pm1$ is the Frobenius–Schur
indicator and $d_a>0$ the quantum dimension. Hence `indicator` returns
$\varkappa_a$ for every system over $\mathbb Q(\sqrt2)$ gauge equivalent to
one of these. All exhibited tables are unitary.

**Claim E′.** Let $x,y,z$ be homomorphisms from the fusion rules to
$\mathbb Z_2$, additive at every vertex. Multiplying $F^{abc}$ by
$(-1)^{x(a)y(b)z(c)}$ preserves consistency. For $x=y=z$ equal to the defect
parity it maps $F_\tau$ to $F_{-\tau}$, and exchanges the two indicators.

**⟨1⟩1.** In (P) additivity gives $x(e)=x(a)+x(b)$, $z(g)=z(c)+z(d)$ and
$y(j)=y(b)+y(c)$. The exponents on the two sides are
$x(e)y(c)z(d)+x(a)y(b)z(g)$ and $x(a)y(b)z(c)+x(a)y(j)z(d)+x(b)y(c)z(d)$. Both
equal the same four-term sum modulo two.

**⟨1⟩2.** For the defect parity, only $F^{\sigma\sigma\sigma}_\sigma$ has three
odd legs. Its sign reverses. **QED.**

This is the F-symbol part of gluing in the nontrivial bosonic $\mathbb Z_2$
SPT, whose cocycle is $\alpha(1,1,1)=-1$. By Claim D the stacked and
unstacked defects are inequivalent, even over $\mathbb C$. They have no
nontrivial relabelling because the Ising fusion rules have no nontrivial automorphism.

## F. Both defect species

Let $\mathcal C_\kappa$ be the product of $\{1,e\}$ with trivial F-symbols and
$F_{\kappa/\sqrt2}$. Name $m=e\psi$, $\sigma_+=\sigma$ and
$\sigma_-=e\sigma$. Then $\sigma_\pm^2=1+\psi$ and $\sigma_+\sigma_-=e+m$.

**Claim F.** $\mathcal C_\kappa$ is consistent, has 2176 scalar pentagons and
equals the printed equations 615–617 of Barkeshli et al. Both species have
indicator $\kappa$.

**⟨1⟩1.** An admissible label is a pair. All products of symbols, admissibility
conditions and terms of (P) factor. The $\mathbb Z_2$ factor has $2^4=16$
equations, each $1=1$. Hence there are $16\cdot136=2176$ equations and each holds.

**⟨1⟩2.** The second component of a charge $e^{x}m^{y}$ is $\psi^{y}$. The
Ising values become $(-1)^{a_mc_m}$, $(-1)^{b_md_m}$ and
$\kappa(-1)^{e_mf_m}/\sqrt2$ in the three printed cases.

**⟨1⟩3.** $F^{\sigma_\pm\sigma_\pm\sigma_\pm}_{\sigma_\pm;11}=\kappa/\sqrt2$. **QED.**

### Exchanging e and m

**Claim F′.** The relabelling $e\leftrightarrow m$ of $\mathcal C_\kappa$ is
gauge equivalent to $\mathcal C_\kappa$ over $\mathbb Q(\sqrt2,i)$. It is
not equivalent over any subfield of $\mathbb R$.

**⟨1⟩1.** For $a\in\{e,m\}$ put

$$
Q_a=F^{aa\sigma_+}_{\sigma_+;1\sigma_-}\,
F^{\sigma_+aa}_{\sigma_+;\sigma_-1}\,
F^{a\sigma_+a}_{\sigma_+;\sigma_-\sigma_-}\,
F^{\sigma_+1\sigma_+}_{1;\sigma_+\sigma_+}.
$$

By (G) a gauge multiplies $Q_a$ by
$(\Gamma^{\sigma_-a}_{\sigma_+}/\Gamma^{a\sigma_-}_{\sigma_+})^2$. All other
factors cancel.

**⟨1⟩2.** The table gives $Q_e=1$ and $Q_m=-1$. After relabelling
$Q_e=-1$. A gauge relating the systems would contain a ratio squaring to
$-1$, impossible in a subfield of $\mathbb R$.

**⟨1⟩3.** Over $\mathbb Q(\sqrt2,i)$ `equivalence` returns an explicit gauge and
applies it to every symbol. Eight of its factors are imaginary. **QED.**

The physical gauge group contains $i$. The distinction between $e$ and $m$
in F-symbols alone is thus a choice of basis over $U(1)$, as Barkeshli et al. state.
In their data the choice is tied to $R^{em}$ and $R^{me}$.

The associated lattice has rank 34 on 40 vertices and one degree-two pivot. By Claim C3 the
stabiliser has a nontrivial component. Its sign representative is asymmetric
in the two factors of a vertex. A natural isomorphism
$\gamma_a\gamma_b/\gamma_c$ is symmetric because fusion commutes. This gauge
therefore fixes every F-symbol but need not fix braiding data.

### What the pentagon leaves open

Let $x$ be the $e$-parity and $s$ the defect parity.

**Claim F″.** Twisting $\mathcal C_+$ by $(-1)^{x(a)s(b)s(c)}$ gives a
consistent system $\mathcal M$ with trivial F-symbols on $1,e,m,\psi$. Its
indicators are $+1$ on $\sigma_+$ and $-1$ on $\sigma_-$. It is gauge equivalent
to neither $\mathcal C_+$ nor $\mathcal C_-$ over $\mathbb C$, even after any
relabelling.

**⟨1⟩1.** Consistency is Claim E′. The sign requires two defects, so all-charge
symbols do not change.

**⟨1⟩2.** At $a=b=c=\sigma_+$ the sign is $+1$ because $x(\sigma_+)=0$. At
$\sigma_-$ it is $-1$.

**⟨1⟩3.** Automorphisms preserve the set of noninvertible objects
$\{\sigma_+,\sigma_-\}$ and gauges preserve indicators. The indicators on this
set are equal for $\mathcal C_\pm$ and unequal for $\mathcal M$. **QED.**

**Claim F‴ (what braiding adds).** Let $\mathcal D$ be a consistent system over
$\mathbb C$ on the six-object fusion rules with $t_e=1$. Suppose there are
isomorphisms $c_y:e\otimes y\to y\otimes e$ for every $y$, natural in $y$ and
satisfying the hexagon for $y\otimes y'$. Suppose that crossing two copies of
$e$ past $y$ is the identity after $e\otimes e\cong1$. Then $\mathcal D$ is
gauge equivalent to $\mathcal C_\kappa$ for one $\kappa=\pm1$.

**⟨1⟩1.** The objects $1,e$ with $c$ form a braided subcategory
$\mathcal E$ of the Drinfeld centre. Its associator on $eee$ is $t_e=1$ in a
strict-unit gauge, so $\mathcal E$ is $\mathrm{Vec}_{\mathbb Z_2}$ as a fusion category.

**⟨1⟩2.** Let $\mathcal I$ be the subcategory on $1,\psi,\sigma_+$. Define
$J(u,y)=u\otimes y$ on $\mathcal E\boxtimes\mathcal I$. Reorder
$u\otimes y\otimes u'\otimes y'$ with the inverse of $c$ moving $u'$ past $y$.
The associativity condition for $J$ reduces by naturality to compatibility
with $y\otimes y'$ and with $u'\otimes u''$. The first is the hexagon. The
second is the condition on two copies of $e$ and its unit cases. Thus $J$ is monoidal.

**⟨1⟩3.** $J$ sends the six pairs to the six distinct simple objects, so it is
an equivalence. It is the identity on names. Its action on one-dimensional
vertex spaces is a gauge change from the product F-symbols to those of $\mathcal D$.

**⟨1⟩4.** By Claim D over $\mathbb C$, $\mathcal I$ is gauge equivalent to
$F_{\kappa/\sqrt2}$. **QED** by the definition of $\mathcal C_\kappa$.

A $\mathbb Z_2$-crossed braiding extending the toric code supplies $c$. In
the convention of Barkeshli et al. the crossing $y\otimes e\to e\otimes y$
acts on $y$ by the group label of $e$, which is trivial. Take $c_y$ to be its
inverse. For a trivial label the symbols $U$ and $\eta$ are one and the
heptagons reduce to hexagons. The vacuum braids trivially, which gives the
condition on two copies of $e$. Claim F‴ therefore excludes $\mathcal M$ from these
extensions and allows at most two F-classes. It does not construct their
$R$, $U$ or $\eta$ symbols.

## G. Self-dual systems of elementary abelian 2-groups

Let $A=\mathbb Z_2^k$ and let $\chi:A\times A\to\{\pm1\}$ be a symmetric
nondegenerate bicharacter. Add one object $\sigma$ with $a\sigma=\sigma a=\sigma$
and $\sigma^2=\sum_{a\in A}a$. Choose $\tau^2=1/|A|$ and set
$F^{a\sigma b}_\sigma=F^{\sigma a\sigma}_b=\chi(a,b)$,
$F^{\sigma\sigma\sigma}_{\sigma;ab}=\tau\chi(a,b)$, with other symbols one.

**Claim G.** This system is consistent.

**⟨1⟩1.** With no noninvertible leg or exactly one, (P) says that $\chi$ is
multiplicative in each argument or $1=1$. With two or three it says the
same after using symmetry and $\chi=\chi^{-1}$.

**⟨1⟩2.** With four, put $e,g$ for the channels of $\sigma\sigma$ on the left and
right and $t$ for the total. The short side is one if $t=eg$ and zero
otherwise. The long side is
$\tau^2\sum_{j\in A}\chi(e,j)\chi(j,t)\chi(j,g)=\tau^2\sum_j\chi(j,egt)$.
Nondegeneracy makes this $\tau^2|A|=1$ if $egt=1$ and zero otherwise. The
same orthogonality makes $\tau\chi$ invertible. **QED.**

This is the elementary 2-group case of the Tambara–Yamagami construction with
$\chi$ and $\tau$ real. `tambara_yamagami` checks symmetry and nondegeneracy.
For $k=2$ the tests verify 1216 pentagons for each of eight inputs. They form
exactly four classes under $\mathcal G$ over $\mathbb Q(\sqrt2)$ and all six automorphisms.

## H. Fibre functors

A **fibre functor** assigns to each simple object a nonzero finite-dimensional
vector space $W_a$ over $K$, with isomorphisms
$W_a\otimes W_b\cong\bigoplus_{c\in ab}W_c$ that carry $F$ to the
associativity of vector spaces, and with $W_0=K$.

**Claim H.**

1. The dimensions $n_a=\dim W_a$ are positive integers with
   $n_an_b=\sum_{c\in ab}n_c$. Such a list is unique, and `integral_dimensions`
   finds it if it exists.
2. If $a\bar a$ is a sum of $s$ invertible objects, then $n_a^2=s$.
3. If $a^2=0$ as labels, then $t_a=1$.

**⟨1⟩1.** Taking dimensions proves the equations. Regard $n$ as a vector. It is a positive
eigenvector of every fusion matrix with eigenvalue $n_a$. Transitivity of the
fusion ring and the Perron–Frobenius theorem make $n_a$ the unique such value.
Choose $b$ with $n_b$ maximal. Then $n_an_b\le|ab|\,n_b$, so
$n_a\le\max_b|ab|$. The search tries every list within these bounds and prunes
only violated equations or strict lower bounds. This proves 1.

**⟨1⟩2.** An invertible object has $n_un_{\bar u}=1$, hence $n_u=1$. The dual has
$n_{\bar a}=n_a$ because $W_{\bar a}$ is dual to $W_a$. This proves 2.

**⟨1⟩3.** For $a^2=0$ the spaces $W_0,W_a$ are one-dimensional. In chosen
bases the structure maps are a gauge taking $F$ on $\{0,a\}$ to the trivial
system. By Claim E, $t_a=1$. **QED.**

For Ising $n_\sigma^2=2$, so neither $F_\tau$ nor $\mathcal C_\kappa$ has a
fibre functor. The obstruction depends only on the fusion rules and is the same for both
indicators. For $k=2$ in Claim G all dimensions are integral and the tests
return no obstruction. That result is inconclusive.

## I. Counting fusion spaces

Let $N_x$ be the matrix with $(N_x)_{uc}=1$ iff $c\in ux$. The number of fusion
trees with leaves $x_1,\dots,x_n$ and total $c$ is
$(\epsilon_0N_{x_1}\cdots N_{x_n})_c$, by induction on $n$.

**Claim I.** `count_channels` and `count_copies` return these numbers
exactly or report overflow. For a word containing $s\ge1$ objects
$\sigma_\pm$ and any charges, two totals have dimension $2^{s/2-1}$ if $s$ is even, and
one has dimension $2^{(s-1)/2}$ if $s$ is odd. Every other total has dimension zero.

**⟨1⟩1.** The stored pair $(w,k)$ represents the vector $2^kw$. Applying $N_x$ is
linear, and removing a common factor $2^j$ replaces $(w,k)$ by
$(w/2^j,k+j)$. All integer operations are checked. Repeated squaring uses
the same representation for matrices. The factors commute as powers of one
matrix.

**⟨1⟩2.** Prove the dimensions by induction on the word. Before any defect
one charge has dimension one. A first defect gives one species
dimension one. A charge permutes the totals within $\{1,\psi\}$, $\{e,m\}$ or
$\{\sigma_+,\sigma_-\}$, or exchanges the first two sets. From one species with
dimension $2^{(s-1)/2}$, another defect gives that dimension to both
members of $\{1,\psi\}$ or both members of $\{e,m\}$. The next defect sends
both members to the same species and doubles the dimension. **QED.**

After common factors are removed the vector contains only zeros and ones. A
word of $n$ objects thus needs $O(n)$ operations on small integers and
constant memory apart from the input. For one repeated object $O(\log n)$
matrix products suffice, since $N_\sigma^{2j}=2^{j-1}N_\sigma^2$. The space of
$10^6$ defects of one species with trivial total has dimension $2^{499999}$.

## Scope against a full symmetry-enriched phase

| Data or statement | Status here |
|---|---|
| One species: both F-systems, all solutions up to gauge, stacking | Claims D and E, over every field |
| Both species: printed F-symbols, normal form, equivalence | Claims C and F, exact in $\mathbb Q(\sqrt2)$ and $\mathbb Q(\sqrt2,i)$ |
| All consistent six-object F-systems | Not classified. Claim F″ shows more than two exist |
| F-classes admitting the $e$ half-braiding of a crossed extension | At most the two $\mathcal C_\kappa$, by Claim F‴ |
| Crossed braiding $R$, symmetry action $U$, fractionalisation $\eta$ | Outside this module. They need the heptagon and symmetry equations |
| SPT stacking on $R,U,\eta$ | Outside this module. Claim E′ covers F alone |
| Gauged theory, modular data, lattice Hamiltonians | Outside this module |

The proofs concern the mathematical data and algorithms. The Rust
implementation is tested against them and has no formal correspondence proof.
[The Lean module](ising.md) checks its own Ising tables in the kernel.
