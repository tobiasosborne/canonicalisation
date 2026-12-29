# Fibonacci fusion, braids and links

[Rust API](../../src/fibonacci.rs) · [Guide](../fibonacci.md) ·
[Example](../../examples/fibonacci.rs) ·
[Tests](../../tests/fibonacci.rs) ·
[Independent oracle](../../tests/fibonacci_oracle.py)

Claims A to I hold over any commutative ring $K$ unless a step says
otherwise. Names in italics are theorems in the Lean module linked at the
head of each claim. [The last section](#what-is-checked-and-by-what) separates
kernel theorems from tests and from arguments made only on paper.

**Notation.** The simple objects are $1$ and $\tau$ with $\tau^2=1+\tau$.
Fix one basis vector $v^{ab}_c$ for every allowed fusion $ab\to c$. The number
$F^{abc}_{d;ef}$ is the coefficient of the right tree ($bc\to f$, $af\to d$) in
the left tree ($ab\to e$, $ec\to d$). A gauge rescales $v^{ab}_c$ by a unit
$g^{ab}_c$ and gives

$$
F'^{abc}_{d;ef}=\frac{g^{ab}_e\,g^{ec}_d}{g^{bc}_f\,g^{af}_d}\,F^{abc}_{d;ef}.
$$

For $a\in K$ let $T_a$ be the table with

$$
F^{\tau\tau\tau}_\tau=\begin{pmatrix}a&1\\a&-a\end{pmatrix}
$$

in the order $1,\tau$ and every other allowed symbol equal to one. Over
$\mathbb Q(\sqrt5)$ put $\varphi=(1+\sqrt5)/2$. **Fibonacci** is $T_{1/\varphi}$
and **Yang–Lee** is $T_{-\varphi}$.

## A. The pentagon

[Canon.Fibonacci](../../lean/Canon/Fibonacci.lean)

**Claim** There are 50 scalar pentagon equations. The table $T_a$ satisfies all
of them if $a^2+a=1$. Conversely, let $F$ be a table whose symbols with a unit
among $a,b,c$ equal one. Write $f=F^{\tau\tau\tau}_{1;\tau\tau}$ and
$F^{\tau\tau\tau}_\tau=\left(\begin{smallmatrix}p&q\\u&v\end{smallmatrix}\right)$.
The pentagon forces

$$
f=1,\qquad v=-p,\qquad qu=p,\qquad p^2+p=1 .
$$

No symbol is assumed invertible in the converse.

**⟨1⟩1. The equations.** Fix four leaves $a,b,c,d$, a total $t$, a left path
$ab\to e$, $ec\to f$, $fd\to t$ and a right path $cd\to g$, $bg\to h$,
$ah\to t$. The equation is

$$
F^{ecd}_{t;fg}F^{abg}_{t;eh}=\sum_j F^{abc}_{f;ej}F^{ajd}_{t;fh}F^{bcd}_{h;jg},
$$

where a symbol that is not allowed counts as zero. The space of $k$ copies of
$\tau$ has dimensions $(1,0),(0,1),(1,1),(1,2),(2,3)$ for $k=0,\dots,4$ and
totals $1,\tau$. Summing squares over the choices of leaves gives
$1+4\cdot1+6\cdot2+4\cdot5+13=50$. The kernel builds the list, proves
that it contains exactly the allowed paths and counts it without repetition
(*mem_cells*, *cells_exact*).

**⟨1⟩2. Sufficiency.** With a unit leaf both sides of each equation for $T_a$
are the same monomial. Of the 13 equations with four leaves $\tau$, eight are
identities in $a$. The difference of the two sides in the other five is
$1-a-a^2$ three times and $\pm a(1-a-a^2)$ twice. All vanish (*sufficient*).

**⟨1⟩3. Necessity.** Take four leaves $\tau$ and write a cell as $(e,f,g,h,t)$.

$$
\begin{aligned}
(1,\tau,1,\tau,1)&: & p^2+fqu&=1, &
(1,\tau,\tau,\tau,1)&: & pq+fqv&=0,\\
(1,\tau,1,\tau,\tau)&: & p^2+quv&=0, &
(1,\tau,\tau,1,\tau)&: & fqu&=p,\\
(\tau,1,\tau,1,\tau)&: & qu&=f^2p.
\end{aligned}
$$

> **⟨2⟩1.** The first and fourth give $p^2+p=1$. So $p(p+1)=1$ and $p$ is a unit.
>
> **⟨2⟩2.** Multiply the second by $u$ and use the fourth.
> Then $p(qu+v)=0$ and $v=-qu$.
>
> **⟨2⟩3.** Put this in the third, so $(qu)^2=p^2$. The fifth gives $f^4=1$. The
> fourth and fifth give $f^3p=p$, so $f^3=1$. Hence $f=1$, $qu=p$ and $v=-p$.

This is *forced*. The conditions are also sufficient, by B⟨1⟩2 and ⟨1⟩2.

**⟨1⟩4. The executable check.** *failures* lists the cells whose sides differ.
It is empty exactly for a solution (*failures_exact*, *pentagon_iff*). QED.

## B. Gauge classes

[Canon.FibonacciClass](../../lean/Canon/FibonacciClass.lean)

**Claim** Let $F$ satisfy the pentagon, and let its symbols with a unit among
$a,b,c$ be invertible. Then

$$
a(F)=F^{\tau\tau\tau}_{\tau;11}\,F^{\tau1\tau}_{1;\tau\tau}
$$

satisfies $a^2+a=1$, and $F$ is gauge equivalent to $T_{a(F)}$ over $K$ itself.
Two such tables are equivalent if and only if their values of $a$ agree.

**⟨1⟩1. Invariance.** Under a gauge the first factor of $a(F)$ changes by
$g^{1\tau}_\tau/g^{\tau1}_\tau$ and the second by the inverse of this
(*invariant_gauge*). Both paths of a pentagon change by the same product of
endpoint factors, since each internal vertex cancels. Gauges therefore preserve
the pentagon (*gauge_pentagon*).

**⟨1⟩2. Normal form.** Two steps suffice.

> **⟨2⟩1.** Put $x=F^{11\tau}_{\tau;1\tau}$ and $y=F^{\tau11}_{\tau;\tau1}$. Eight
> pentagons with unit leaves express the other unit symbols by $x$ and $y$:
> $F^{1\tau\tau}_1=x^{-1}$, $F^{\tau\tau1}_1=y^{-1}$,
> $F^{\tau1\tau}_1=F^{\tau1\tau}_\tau=xy$, and the remaining four are one. The
> gauge $g^{1\tau}_\tau=x$, $g^{\tau1}_\tau=y^{-1}$ turns all ten into one.
>
> **⟨2⟩2.** Claim A applies. The upper left entry is now $p=a(F)$, and
> $q\cdot u(p+1)=p(p+1)=1$ shows that $q$ is a unit. The gauge
> $g^{\tau\tau}_1=u(p+1)$ makes $q$ equal to one and $u$ equal to $p$.

No root is extracted, so the gauge has entries in $K$ (*classification*).

**⟨1⟩3. Separation.** By ⟨1⟩1 and ⟨1⟩2 the classes correspond to the solutions
of $a^2+a=1$ in $K$ (*separated*, *equivalent_iff*, *classes*). QED.

The Rust function `classify` returns the gauge. `Classification::verify` checks
it by substitution, without the solver. The general solver applied to this ring
finds three independent gauge directions and no torsion.

## C. Galois conjugation is not a gauge change

[Canon.FibonacciConjugate](../../lean/Canon/FibonacciConjugate.lean) ·
[Canon.FibonacciField](../../lean/Canon/FibonacciField.lean)

**Claim** If $a$ is a root of $x^2+x=1$, so is $\bar a=-1-a$. The tables $T_a$
and $T_{\bar a}$ are inequivalent whenever $5\ne0$. Over $\mathbb Q(\sqrt5)$
there are exactly two classes, and $\sqrt5\mapsto-\sqrt5$ exchanges them.

**⟨1⟩1.** Substitution gives $\bar a^2+\bar a=a^2+a$. The two are equal exactly if
$2a+1=0$, and $(2a+1)^2=5$ (*conjugate_root*, *conjugate_equivalent*,
*discriminant*, *conjugate_inequivalent*).

**⟨1⟩2.** If $K$ has no zero divisors, $(b-a)(b+1+a)=0$ for any second root
$b$, so there are at most two roots (*roots*). A ring homomorphism $s$
maps $T_a$ to $T_{s(a)}$ and gauges to gauges (*Hom.table*,
*Hom.equivalent*). If $s(a)=\bar a$, it sends the class of $a$ to the class of
$\bar a$ (*conjugate_class*).

**⟨1⟩3.** Write elements of $\mathbb Q(\sqrt5)$ as $c+d\varphi$ with norm
$c^2+cd-d^2$. A nonzero element of norm zero would make $5$ a rational square.
Descent modulo five excludes this (*five_descent*, *no_root_five*), so the
field has no zero divisors (*Golden.domain*). Now ⟨1⟩1 and ⟨1⟩2 give two
classes (*two_classes*) and their exchange (*conjugation_exchanges*). QED.

A field automorphism acts on every number at once. A gauge change acts on basis
vectors and fixes $a$. Both preserve the pentagon, but only a gauge
relates two descriptions of one category over $K$.

**Deformations.** If multiplication by five is injective, no root moves to first
order. For $e^2=0$ and roots $a$, $a+e$ one has $(2a+1)e=0$, hence $5e=0$ and
$e=0$ (*rigid*). If $2a+1=0$, which forces characteristic five, $T_{a+e}$ solves
the pentagon for every $e$ with $e^2=0$. It is equivalent to $T_a$ only if $e=0$
(*deforms*).

## D. No fibre functor

[Canon.FibonacciConjugate](../../lean/Canon/FibonacciConjugate.lean)

**Claim** No assignment of positive integers to $1,\tau$ respects the fusion rules.
The space of $n+1$ copies of $\tau$ has dimension $f_n$ for total $1$ and
$f_{n+1}$ for total $\tau$, with $f_0=0$, $f_1=1$ and $f_{n+2}=f_{n+1}+f_n$.

**⟨1⟩1.** Multiplication by the unit preserves the positive dimension of
$\tau$, so the unit has dimension one. A fibre functor thus assigns to
$\tau$ a dimension with $d^2=1+d$. For
$d\le1$ the left side is too small, and $d\ge2$ gives $d^2\ge2d>1+d$
(*no_dimension*, *no_character*). This applies to both species, since only the
fusion rules enter.

**⟨1⟩2.** Append one $\tau$. The dimensions $(x,y)$ become $(y,x+y)$. Start from
$(0,1)$ at one copy and induct (*paths_fibonacci*). Repeated squaring computes
the same numbers (*powers_fibonacci*). QED.

## E. Positive and orthonormal bases

[Canon.FibonacciPositive](../../lean/Canon/FibonacciPositive.lean) ·
[Canon.FibonacciField](../../lean/Canon/FibonacciField.lean)

A **metric** assigns a number $h^{ab}_c$ to each vertex. It is preserved by $F$ if

$$
\sum_f F^{abc}_{d;ef}F^{abc}_{d;e'f}\,h^{bc}_fh^{af}_d
=\delta_{ee'}\,h^{ab}_eh^{ec}_d .
$$

The numbers are the squared lengths of real basis vectors. A table is
**orthogonal** if it preserves the metric $h=1$.

**Claim** Over an ordered commutative ring, a table as in B preserves a positive
metric if and only if $a(F)>0$. Over any commutative ring, the class of $T_a$
contains an orthogonal table if and only if $a$ is a square. Hence Fibonacci has
a positive metric and Yang–Lee has none. Neither class has an orthogonal table
over $\mathbb Q(\sqrt5)$.

**⟨1⟩1. A metric.** For $T_a$ take $h^{\tau\tau}_1=1/a=1+a$ and all other lengths
one. In the block of $\tau\tau\tau\to\tau$ the first row has square
$a^2/a+1=1/a$, the second $a^2/a+a^2=1$, and their product is $a^2/a-a=0$
(*preserved_normal*). A gauge multiplies $h^{ab}_c$ by $(g^{ab}_c)^2$
(*preserved_gauge*), so every consistent table has a metric.

**⟨1⟩2. A constraint.** For any metric preserved by $T_a$ the product of the two
rows is

$$
a\,h^{\tau\tau}_1h^{\tau1}_\tau=(h^{\tau\tau}_\tau)^2
$$

after cancelling $a$ (*cup_length*). If all lengths are positive, so is $a$.
Conversely, if $a>0$ the metric in ⟨1⟩1 is positive. Transport both statements by
the gauge of claim B (*positive_iff*). Of $a$ and $-1-a$ exactly one is positive
(*one_positive*).

**⟨1⟩3. Orthogonal tables.** Let $g$ be a gauge from an orthogonal table to
$T_a$. It carries $h=1$ to the lengths $(g^{ab}_c)^2$, so the constraint reads $a(g^{\tau\tau}_1g^{\tau1}_\tau)^2=(g^{\tau\tau}_\tau)^4$,
so $a$ is a square. Conversely, if $w^2=a$ then $g^{\tau\tau}_1=w$ gives the
symmetric orthogonal block
$\left(\begin{smallmatrix}a&w\\w&-a\end{smallmatrix}\right)$ (*orthogonal_iff*).

**⟨1⟩4. The field.** Both $1/\varphi$ and $-\varphi$ have norm $-1$, but a square
has norm $n^2\ge0$ (*not_square*, *no_orthogonal*). QED.

Positivity is a property of the class, orthogonality of a basis. The Rust table
for Fibonacci is not a unitary matrix, and `positivity` returns its metric. The
function `unitary` adjoins $\sqrt{1/\varphi}$ and returns the orthogonal
table. For Yang–Lee the obstruction survives over $\mathbb C$. In a unitary table
$|F^{\tau\tau\tau}_{\tau;11}|\le1$ and $|F^{\tau1\tau}_{1;\tau\tau}|=1$, while
$|a|=\varphi>1$. The kernel has the inequality $a^2>1$ (*entry_exceeds*). The step
to complex unitary matrices is on paper.

## F. Braidings

[Canon.FibonacciBraid](../../lean/Canon/FibonacciBraid.lean)

A braiding has an invertible $R^{ab}_c$ at each vertex. Moving $c$ past $a$ and
$b$ one at a time must agree with moving it past their product:

$$
R^{ac}_xF^{acb}_{d;xy}R^{bc}_y=\sum_fF^{cab}_{d;xf}R^{fc}_dF^{abc}_{d;fy}.
$$

There are 15 such equations, and 15 more for $\bar R^{ab}_c=(R^{ba}_c)^{-1}$
(*hexagon_count*).

**Claim** For $z\in K$ with $1+z+z^2+z^3+z^4=0$ the table $T_a$ with

$$
a=z+z^4,\qquad R^{\tau\tau}_1=z^2,\qquad R^{\tau\tau}_\tau=-z
$$

and $R=1$ at the other vertices satisfies all thirty hexagons. Every consistent
braided table with invertible unit symbols is gauge equivalent to exactly one of
these. Given a root $z$ in a domain, all roots are among $z,z^2,z^3,z^4$.
They are distinct if $5\ne0$. Replacing $z$ by $z^2$ sends the parameter
$a$ of claim B to $-1-a$.

**⟨1⟩1. Necessity.** Put $F$ in normal form. The equations with a unit leaf give
$(R^{11}_1)^2=R^{11}_1$, $(R^{1\tau}_\tau)^2=R^{1\tau}_\tau$ and
$(R^{\tau1}_\tau)^2=R^{\tau1}_\tau$, so these units equal one. Write $r,s$ for
$R^{\tau\tau}_1,R^{\tau\tau}_\tau$. Three leaves $\tau$ give

$$
r=s^2,\qquad ar^2=a^2+as,\qquad -as^2=a+a^2s .
$$

> **⟨2⟩1.** Cancel the unit $a$ and set $z=-s$. Then $r=z^2$, $z^4=a-z$
> and $z^2-az+1=0$.
>
> **⟨2⟩2.** So $a=z+z^4$, and substitution in the last equation gives $z^5=1$.
> Now $a^2+a-1=z^2+2+z^8+z+z^4-1=1+z+z^2+z^3+z^4$, which vanishes.

This uses the first family only (*braid_forced*).

**⟨1⟩2. Sufficiency.** The same relations give the first family by substitution
(*braid_hexagon*). The inverse crossing is the one for $z^4=z^{-1}$, which has
the same $a$. This gives the second family (*braided_sufficient*).

**⟨1⟩3. Gauges.** A gauge changes $R^{ab}_c$ by $g^{ba}_c/g^{ab}_c$ and preserves
the hexagons (*gauge_hexagon*). It fixes $R^{\tau\tau}_\tau=-z$. With B, ⟨1⟩1 and
⟨1⟩2 this classifies the braided tables (*braided_classification*,
*braided_separated*).

**⟨1⟩4. The roots.** The polynomial factors as
$(w-z)(w-z^2)(w-z^3)(w-z^4)$, which gives the list without zero divisors
(*four_roots*). If two of the powers agreed, then $z=1$ and $5=0$
(*roots_distinct*). Finally $z^2+z^8=z^2+z^3=-1-(z+z^4)$ (*parameter_square*). QED.

The Galois group $(\mathbb Z/5)^\times$ of $\mathbb Q(\zeta)$ thus acts simply
transitively on the four braided classes. The element $4$ is complex conjugation.
It fixes the fusion class and gives the mirror braiding. The elements $2$ and $3$
exchange Fibonacci and Yang–Lee.

**Where five vanishes.** A symmetric braiding, with $R^{ab}_cR^{ba}_c=1$, needs
$z^2=1$, and with $z^5=1$ this gives $z=1$ and $5=0$. In characteristic five $z=1$
does occur (*symmetric_iff*, *symmetric_five*). A field can also contain $a$ but no
$z$. An exhaustive test finds two fusion classes and no braiding over
$\mathbb F_{19}$.

## G. Twists, links and the torus

[Canon.FibonacciModular](../../lean/Canon/FibonacciModular.lean)

Use the notation of F, with $d_1=1$, $d_\tau=d=1/a=1+a$. Put
$\theta_a=d_a^{-1}\sum_cd_cR^{aa}_c$, $S_{ab}=\sum_cd_cR^{ab}_cR^{ba}_c$,
$D^2=1+d^2$ and $p_\pm=\sum_ad_a^2\theta_a^{\pm1}$.

**Claim** $\theta_\tau=z^3$ and
$S=\left(\begin{smallmatrix}1&d\\d&-1\end{smallmatrix}\right)$. With
$T=\mathrm{diag}(\theta)$,

$$
S^2=D^2,\qquad(ST)^3=p_+S^2,\qquad p_+p_-=D^2,\qquad p_+=-z^4p_- ,
$$

and the Verlinde sum $\sum_xS_{ax}S_{bx}S_{cx}/S_{1x}$ is $D^2$ if $c\in ab$ and
zero otherwise. $D^2$ is invertible if and only if $5$ is.

**⟨1⟩1.** From $d^2=1+d$, $d=1+z+z^4$ and $z^5=1$ one finds
$z^2-dz=-1-z=dz^3$, which is $d\theta_\tau$ (*twist_exact*). Similarly
$z^4+dz^2=-1$, which is $S_{\tau\tau}$ (*link_values*). The balancing equation
$R^{ab}_cR^{ba}_c\theta_a\theta_b=\theta_c$ holds at every vertex (*balanced*).

**⟨1⟩2.** The matrix identities are products of two by two matrices, reduced with
the relations in ⟨1⟩1 (*link_square*, *torus*, *gauss_product*, *central_charge*,
*verlinde*).

**⟨1⟩3.** $(D^2)^2=(2+d)^2=5d^2$ and $d$ is a unit (*total_square*,
*nondegenerate_iff*). QED.

For $z=\zeta^k$ with $\zeta=e^{2\pi i/5}$ write $\theta_\tau=e^{2\pi ih}$ and
$p_+/p_-=e^{2\pi ic/4}$.

| $k$ | Species | $h$ | $c$ modulo 4 |
|---|---|---|---|
| 1 | Fibonacci | 3/5 | 6/5 |
| 2 | Yang–Lee | 1/5 | 2/5 |
| 3 | Yang–Lee | 4/5 | 18/5 |
| 4 | Fibonacci | 2/5 | 14/5 |

The usual charge modulo 8 also needs a choice of square root of $D^2$. We make none.

## H. The braid group on any number of strands

[Canon.FibonacciPaths](../../lean/Canon/FibonacciPaths.lean) ·
[Canon.FibonacciStrands](../../lean/Canon/FibonacciStrands.lean)

A **path** on $n$ strands is a sequence $1=x_0,x_1,\dots,x_n$ with
$x_i\in x_{i-1}\tau$. The crossing $\sigma_i$ of strands $i,i+1$ changes only
$x_i$. With $x=x_{i-1}$ and $w=x_{i+1}$ its matrix is

$$
B_{yy'}=\sum_fF^{x\tau\tau}_{w;yf}\,R^{\tau\tau}_f\,
          \bigl[(F^{x\tau\tau}_w)^{-1}\bigr]_{fy'} .
$$

The inverse has right channels as rows and left channels as columns.
Each numerical block of $T_a$ is its own inverse, although the labels
can differ. For instance, for $x=w=1$ the left channel is $\tau$ and
the right channel is $1$. Matrices act on row vectors, and a word is a
product in written order.

**Claim** For every $n$ these matrices satisfy the braid relations. The matrix
for $z^4$ is the inverse, and $\sigma_i-z^3\sigma_i^{-1}=z^2-z$.

**⟨1⟩1. One interior label.** Operators that change only $x_i$ multiply as
matrices in $y$ for fixed $x,w$ (*act_mul*). Inverse and skein relation follow
from $R=\mathrm{diag}(z^2,-z)$, since $r-z^3r^{-1}=z^2-z$ for both $r=z^2$ and
$r=-z$ (*cross_uncross*, *skein*).

**⟨1⟩2. Distant crossings.** If $j\ge i+2$, the crossing $\sigma_i$ fixes the
neighbours $x_{j-1},x_{j+1}$ of $x_j$ and the reverse holds too. The two matrices
act on different labels, and either order gives the product of the same two
entries (*far*).

**⟨1⟩3. Neighbouring crossings.** Fix $x=x_{i-1}$ and $w=x_{i+2}$. Both sides
change two labels (*actTwo_mul*).

> **⟨2⟩1.** Let $x=1$. If $w=1$ there is one path. If $w=\tau$ there are two, with
> $\sigma_i=R=\mathrm{diag}(z^2,-z)$ and $\sigma_{i+1}=MRM$. Here $M$ is the block
> of $T_a$ and $M^2=1$. The hexagons with three leaves $\tau$ and total $\tau$ say
> $RMR=MR'M$ with $R'=\mathrm{diag}(1,-z)$. So
> $\sigma_i\sigma_{i+1}\sigma_i=(RMR)MR=MR'R$ and
> $\sigma_{i+1}\sigma_i\sigma_{i+1}=MRM(RMR)M=MRR'$. Diagonal matrices commute.
>
> **⟨2⟩2.** Let $x=\tau$. By the pentagon, F-moves split the space of paths from $x$
> to $w$ into the choices of a total $u$ of the three strands and of a vertex
> $xu\to w$. Both crossings act on the first factor only, as in ⟨2⟩1.

The kernel does not use this argument. It compares both sides for all 64 choices
of $x,w$ and the two pairs of labels, as polynomials in $z$
(*entry_value*, *yang_baxter*).

**⟨1⟩4. More strands.** A strand added on the right keeps products and the
identity (*widen_mul*, *widen_unit*). Induction on $n$ moves the relations to all
positions (*gen_cancel*, *gen_far*, *gen_braid*). QED.

## I. The Markov trace and the Jones polynomial

[Canon.FibonacciMarkov](../../lean/Canon/FibonacciMarkov.lean)

Let $\mathrm{Tr}_n(A)=\sum_pd_{x_n}A_{pp}$ over paths $p$ on $n$ strands. For a
word $w$ with exponent sum $e(w)$ put

$$
\Lambda_n(w)=\theta_\tau^{-e(w)}\,\mathrm{Tr}_n(w).
$$

**Claim** $\Lambda$ is unchanged by the braid relations, by conjugation and by
$w\mapsto w\sigma_n^{\pm1}$ from $n$ to $n+1$ strands. It gives $d$ for the
unknot, gains a factor $d$ for each added strand without crossings, and satisfies

$$
z^{-1}\Lambda(L_+)-z\,\Lambda(L_-)=(z^3-z^{-3})\,\Lambda(L_0).
$$

By Markov's theorem $\Lambda$ is an invariant of oriented links, and
$\Lambda/d$ is the [Jones polynomial](https://doi.org/10.1090/S0273-0979-1985-15304-2)
at $t=z$, $\sqrt t=z^3$.

**⟨1⟩1. Cyclicity.** A word preserves $x_n$. In $\sum_{p,q}d_{x_n(p)}A_{pq}B_{qp}$
one may replace $x_n(p)$ by $x_n(q)$, then exchange the sums (*trace_comm*).

**⟨1⟩2. Adding a strand.** The channels of $x_n\tau$ have total dimension $d\,d_{x_n}$
(*trace_widen*).

**⟨1⟩3. Adding a crossing.** Let $A$ act on $n$ strands. It fixes $x_n$ and
$x_{n+1}$, while $\sigma_n$ changes only $x_n$. So only $A_{pp}B_{x_nx_n}$
contributes to the diagonal of $A\sigma_n$. Sum over $w=x_{n+1}$. For $y=x_n$ and
$x=x_{n-1}$ the claim is $\sum_wd_wB_{yy}(x,w)=\theta_\tau d_y$. There are three cases.

$$
\begin{aligned}
x=1,\ y=\tau&:& z^2-dz&=dz^3,\\
x=\tau,\ y=1&:& d\,(z^2+z^4)&=z^3,\\
x=\tau,\ y=\tau&:& -z+d\,(1+z^2+z^3)&=dz^3 .
\end{aligned}
$$

Each follows from $d=1+z+z^4$ (*partial_trace*, *trace_cross*). For
$\sigma_n^{-1}$ use $z^4$ (*trace_uncross*).

**⟨1⟩4. Invariance.** The factor $\theta_\tau^{-e}$ cancels the factor from
⟨1⟩3. The exponent sum does not change under braid relations and conjugation.
Claim H and ⟨1⟩1 finish the list (*closure_step*). An induction over
chains of moves gives invariance on Markov classes, for all strand numbers
(*closure_markov*).

**⟨1⟩5. The skein relation.** Rotate the crossing to the front by ⟨1⟩1 and
insert $\sigma-z^3\sigma^{-1}=z^2-z$. The words for $L_\pm$ have exponent sums
$e(L_0)\pm1$. Multiply by $z$ (*closure_skein*). The values for the unknot and an
idle strand are *closure_unknot* and *closure_split*. QED.

The skein relation and the value for the unknot determine the Jones polynomial.
The kernel derives two examples from the rules above: $z+z^3-z^4$ for the trefoil
(*trefoil*) and $z^{-2}-z^{-1}+1-z+z^2$ for the figure eight (*figure_eight*). The
mirror image has the value for $z^{-1}$ (*closure_mirror*). Markov's theorem and
the uniqueness of the Jones polynomial are cited, not formalised.

## J. A braid of infinite order

[Canon.FibonacciOrder](../../lean/Canon/FibonacciOrder.lean)

**Claim** Suppose the integers embed in $K$. For every root $z$ and every $n>0$,
the matrix of $(\sigma_1\sigma_2^{-1})^n$ on three strands is not the identity.

**⟨1⟩1.** On total charge $\tau$ the braid is
$\left(\begin{smallmatrix}z^2&\\&-z\end{smallmatrix}\right)B(z^4)$. Its
determinant is one and its trace is $a^2$. So the traces $t_n$ of its powers obey
$t_{n+2}=a^2t_{n+1}-t_n$ with $t_0=2$, $t_1=a^2$ (*twine_recurrence*,
*trace_twine*, *block_unit*).

**⟨1⟩2.** Since $a^2=1-a$, there are integers with $t_n=p_n-q_na$. They start
$(1,1),(0,3)$ and satisfy $p_{n+2}=p_{n+1}+q_{n+1}-p_n$,
$q_{n+2}=p_{n+1}+2q_{n+1}-q_n$ (*trace_powers*). The inequalities $q_n>0$,
$q_n\le q_{n+1}$, $p_n,p_{n+1}\ge0$ and $p_n\le p_{n+1}+q_{n+1}$ hold for $n=1$ and
are inherited (*traces_positive*).

**⟨1⟩3.** If $t_n=2$, then $p_n-2=q_na$. With $a^2+a=1$ this gives
$(p_n-2)^2+(p_n-2)q_n=q_n^2$ in $K$, hence in $\mathbb Z$. Then
$(2p_n-4+q_n)^2=5q_n^2$ with $q_n>0$, which C⟨1⟩3 excludes (*trace_ne_two*). The
identity has $t=2$ (*infinite_order*). QED.

In the real embedding $a=-\varphi$ the trace is $\varphi^2>2$ and the powers grow.
For $a=1/\varphi$ the matrices are unitary in a suitable basis and all traces stay
in $[-2,2]$. The integers $p_n,q_n$ are the same. This is Galois conjugation used
as a proof method: a unitary braid has infinite order because its nonunitary
conjugate visibly does. [The projective version](fibonacci-projective.md) allows an
overall phase. The much stronger
[density theorem of Freedman, Larsen and Wang](https://arxiv.org/abs/math/0103200)
is not used or proved here.

## What is checked, and by what

**The kernel** proves the italic names in A to J for all commutative rings that
satisfy the stated hypotheses, and for all strand numbers in H and I. It uses the
pinned toolchain without added axioms.

**Rust** computes with the same tables, moves and conventions over
$\mathbb Q(\sqrt5)$, $\mathbb Q(\zeta)$ and $\mathbb Q(\sqrt5,\sqrt{1/\varphi})$.
No theorem connects the Rust source to the Lean definitions. The link is
testing:

- [Rust tests](../../tests/fibonacci.rs) enumerate all strict solutions and braidings
  over small prime fields, change every symbol once, move tables by seeded gauges and
  compare closures with a Kauffman state sum.
- [The Python oracle](../../tests/fibonacci_oracle.py) reads the printed tables. It
  rebuilds the pentagons, hexagons, gauges, torus relations and path matrices from
  definitions, and finds the Jones polynomials from Temperley–Lieb diagrams with
  integer coefficients. It shares no code with the crate.
- [Boundary tests](../../tests/fibonacci_boundaries.rs) cover malformed words,
  mismatched data, budgets and overflow.

**On paper only** are the passage from complex unitary tables to $|a|\le1$ in E, the
interpretation of a fibre functor as a dimension function in D, Markov's theorem and
the uniqueness of the Jones polynomial in I.

### Limits

- The classification concerns skeletal tables for one fusion ring. Over
  $\mathbb C$ it agrees with
  [Ostrik's classification of rank two](https://arxiv.org/abs/math/0203255).
- Rust numbers have 128-bit numerators and denominators. Overflow in a checked
  calculation leaves the question open. Use `try_conjugate` for potentially
  large coefficients. The low-level `conjugate` convenience method can panic
  when the conjugate is outside this range.
- The number of paths grows like $\varphi^n$. Matrices are dense, so
  `braid_matrix`, `closure` and `jones` need a path budget.
  [Path budgets](fibonacci-limits.md) are proved and tested separately. The Lean
  theorems have no such bound.
- `jones` evaluates at primitive fifth roots of unity. It does not return the
  polynomial, and different links can share all four values. The knot $8_{19}$ has
  $V=t^3+t^5-t^8$, which is one at each of them, as for the unknot.
- Metrics are real and diagonal in the vertex basis. The central charge is known
  modulo four.
- Infinite order is shown for one braid. Nothing here says that the representation is
  faithful or dense.

### Reproduce

```sh
cargo run --locked --example fibonacci
cargo test --locked --test fibonacci --test fibonacci_boundaries --test fibonacci_projective
cargo run --quiet --locked --example fibonacci -- --tables \
  | python3 tests/fibonacci_oracle.py
cd lean && lake build Canon.FibonacciProjective Canon.FusionBudget
```

`make check` adds the axiom audit and the replay by `leanchecker`.
