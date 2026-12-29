# Linear quotients in Rust

**Code** [src/linear](../../src/linear.rs) ·
**Checker** [check.rs](../../src/linear/check.rs) ·
**Independent checker** [Canon.Linear.Check](../../lean/Canon/Linear/Check.lean)

This proof covers the algorithms of the Rust module. The
[guide](../linear.md) explains how to use them. Lean proves the checker's
theorem for its own implementation, see `checked`, `Certified.rank` and
`Certified.normal_iff`. No theorem in Lean is about the Rust code.

**Assume** $n$ columns with unit vectors $e_0,\dots,e_{n-1}$ of
$V=\mathbb Q^n$, and equations $A_0,\dots,A_{M-1}\in V$ in $K\ge1$
consecutive stages. Write $R_k$ for the span of the equations of the stages
$1,\dots,k$. The *leading column* of a nonzero vector is its greatest column
with a nonzero entry.

**A certificate** has rules $p\mapsto\rho_p\in V$, each in one stage, a number
$m$, and pairs $(s_1,c_1),\dots,(s_r,c_r)$ of a row and a column. Write $P_k$
for the columns with a rule in the stages up to $k$, and $F_k$ for the
others. The checker accepts if the following hold.

- **H1** No column has two rules. A rule of stage $k$ has
  $\rho_p\in\operatorname{span}\{e_j:j<p,\ j\in F_k\}$.
- **H2** For every equation $A$ of stage $k$, $N_k(A)=0$. Here $N_k$ is the
  linear map with $N_k(e_c)=e_c$ for $c\in F_k$ and
  $N_k(e_p)=N_k(\rho_p)$ for $p\in P_k$.
- **H3** $2\le m<2^{31}$, the rows $s_i$ are distinct, and exactly
  $|P_k|$ of them lie in the stages up to $k$. Let $B_i$ be $A_{s_i}$ times
  the least common denominator of its entries. Elimination modulo $m$ in the
  given order leaves a unit at $c_i$ in row $i$ for every $i$.

$N_k$ is well defined by recursion on the column, since $\rho_p$ has only
columns below $p$.

## The checker

**Theorem 1.** On acceptance, for every $k$,

- $v\in R_k$ iff $N_k(v)=0$,
- the classes of $e_c$ for $c\in F_k$ are a basis of $V/R_k$,
- $\dim R_k=|P_k|$, and $P_k$ is the set of leading columns of $R_k$,
- $N_k(v)$ is the only vector on $F_k$ congruent to $v$ modulo $R_k$.

**⟨1⟩1. $N_k$ is a projection onto $\operatorname{span}F_k$, and its kernel
$Z_k$ is spanned by $e_p-\rho_p$ for $p\in P_k$.** $N_k$ is the identity on
$F_k$, and its values lie there by induction on the column. It vanishes on
each $e_p-\rho_p$ by definition. These $|P_k|$ vectors have different leading
columns, so they are independent, and $\dim Z_k=n-|F_k|=|P_k|$.

**⟨1⟩2. $R_k\subseteq Z_k$.** Let $A$ be an equation of stage $l\le k$. By H2
$A\in Z_l$. By ⟨1⟩1 $Z_l\subseteq Z_k$, because $P_l\subseteq P_k$.

**⟨1⟩3. $B_1,\dots,B_r$ are independent over $\mathbb Q$.**

> **⟨2⟩1.** Suppose $\sum_i x_iB_i=0$ with rational $x_i$, not all zero. Scale
> them to integers with greatest common divisor one.
>
> **⟨2⟩2.** Let $E_i$ be row $i$ after elimination modulo $m$. Then
> $E_i\equiv B_i-\sum_{j<i}l_{ij}E_j$, it vanishes at $c_1,\dots,c_{i-1}$, and
> its entry $u_i$ at $c_i$ is a unit. So $B_i\equiv E_i+\sum_{j<i}l_{ij}E_j$,
> and $0\equiv\sum_iy_iE_i$ with $y=x(1+l)$, where $1+l$ is unitriangular.
>
> **⟨2⟩3.** At $c_1$ only $E_1$ has a nonzero entry, so $y_1u_1\equiv0$ and
> $y_1\equiv0$. Repeat this at $c_2$ and so on. Hence $y\equiv0$ and
> $x\equiv0$ modulo $m$.
>
> **⟨2⟩4.** Then $m\ge2$ divides every $x_i$. This contradicts ⟨2⟩1.
> Nothing here needs $m$ to be prime.

**⟨1⟩4. $R_k=Z_k$.** By H3 and ⟨1⟩3, $R_k$ contains $|P_k|$ independent
vectors. By ⟨1⟩1 and ⟨1⟩2 it lies in $Z_k$, which has that dimension.

**⟨1⟩5. The leading column of a nonzero $v\in Z_k$ is in $P_k$.** Let it be
$c\in F_k$. $N_k$ maps smaller columns to smaller columns by H1, so the entry
of $N_k(v)$ at $c$ is that of $v$. It is not zero, a contradiction.
Conversely $p\in P_k$ is the leading column of $e_p-\rho_p$.

**⟨1⟩6. QED.** The first claim is ⟨1⟩4. The second and the fourth are ⟨1⟩1
and ⟨1⟩4 for a projection. The third is ⟨1⟩4 and ⟨1⟩5.

**Corollary 2.** The basis, the ranks and all normal forms depend only on the
spans $R_k$ and on the numbering of the columns. So do the rules, because
$\rho_p=N_k(e_p)$ for a rule of stage $k$.

**Corollary 3.** The first $k$ stages of an accepted certificate, with their
pivots, are a certificate of the first $k$ stages of the system. The
conditions for these stages do not mention later ones. This is
`Quotient::prefix`.

**Evaluation of $N_k$** (`Fold`). One pass replaces columns in descending
order, and a rule of a later stage is not used. A replaced column never
returns, by H1. The code multiplies the whole vector by nonzero integers to
avoid fractions. This does not change whether the result is zero. Sums use
checked 128-bit integers, and after an overflow the row is evaluated again
without a size limit.

**Elimination modulo $m$** (`Elimination`) reduces row $i$ by the earlier rows
in ascending order. Row $j$ vanishes at $c_1,\dots,c_{j-1}$, so an entry that
has been removed stays zero. Columns other than the $c_i$ have no influence
on the verdict and are dropped. Entries stay below $m^2$ and products below
$m^2$, so a sum is below $2^{63}$.

## Evidence for one answer

**Theorem 4.** Let $d=a-b$. If $\sum_ic_iA_i=d$, then $a$ and $b$ have the same
class. If a functional $f$ has $f(A_i)=0$ for all $i$ and $f(d)=1$, they do
not.

**⟨1⟩1.** The first claim is the definition of the span. **⟨1⟩2.** In the
second case $f$ vanishes on $R_K$ but not on $d$. **⟨1⟩3. QED.**

**Theorem 5.** For every $d$, one of the two exists.

**⟨1⟩1.** For $c\in F_K$ let $f_c(v)$ be the entry of $N_K(v)$ at $c$. It
vanishes on $R_K$ by Theorem 1. If $N_K(d)$ has a nonzero entry $q$ at $c$,
then $f=q^{-1}f_c$ is as required.

**⟨1⟩2.** Its values follow from $f_c(e_j)=\delta_{cj}$ for $j\in F_K$ and
$f_c(e_p)=\sum_j\rho_{pj}f_c(e_j)$, by ascending $p$ (`functional`).

**⟨1⟩3.** If $N_K(d)=0$, then $d\in R_K$, and by ⟨1⟩3 and ⟨1⟩4 of Theorem 1 it
is a unique combination of $B_1,\dots,B_r$. The prover computes it below.

**⟨1⟩4. QED.**

**The combination** (`Prover`). Let $B$ be the integer matrix with rows $B_i$
restricted to the columns $c_1,\dots,c_r$.

**⟨1⟩1.** $B$ is nonsingular by H3 and ⟨2⟩2 of Theorem 1. A combination
$xB=d|_c$ is therefore unique. For $d\in R_K$ it equals $d$ on all columns,
since the combination that exists is one solution.

**⟨1⟩2.** Factor $B$ modulo a prime $q$ that divides no leading minor. Put
$t_0=d|_c$, scaled to integers. Let $x_i$ solve $x_iB\equiv t_i$ modulo $q$,
and $t_{i+1}=(t_i-x_iB)/q$. This is integral, and
$t_0=(\sum_{i<j}q^ix_i)B+q^jt_j$. So the partial sums agree with $x$ modulo
$q^j$ (Dixon 1982).

**⟨1⟩3.** By Lemma 6 the entries of $x$ are found for some $j$. A candidate is
returned only if it gives $d$ exactly. **⟨1⟩4. QED.**

## The solver

The solver proposes a certificate and returns it only if `verify` accepts.
Its correctness is Theorem 1. What remains is that it gets there.

**Lemma 6 (reconstruction).** Let $M_1\mid M_2\mid\cdots$ grow without
bound, and let $x_i$ be the class of a fixed fraction $a/b$ modulo $M_i$, with
$b$ prime to all $M_i$. From some $i$ on, `Residues::fraction` returns
exactly $a/b$.

**⟨1⟩1. No small wrong fraction.** If $a'/b'$ is in the same class and
$|ab'|+|a'b|<M_i$, then $ab'\equiv a'b$ gives $ab'=a'b$.

**⟨1⟩2. The guess with a known denominator $D$.** It returns $a'/D$ only if
$|a'|D<M_i^{15/16}$, up to a constant factor (`Residues::convincing`). As
$a,b,D$ are bounded, ⟨1⟩1 applies for large $M_i$ and the guess is right. If
$b$ divides $D$, the true numerator passes the test for large $M_i$. The
exponent matters. With a bound $\epsilon M_i$ a wrong $a'\approx jM_i/b$ could
pass for arbitrarily large $M_i$.

**⟨1⟩3. Otherwise Euclid's algorithm** on $(M_i,Dx_i)$ stops at the first
remainder $a'$ below $2^{t}$, for about half the bits $t$ of $M_i$. Write
$a'=uM_i+b'Dx_i$. Then $|b'|\le M_i/2^{t}$. For large $M_i$ the bound in ⟨1⟩1
holds, so $a'/b'=\alpha/\beta$, the reduced form of $Da/b$. If $a'=k\alpha$ and
$b'=k\beta$, then $k$ divides $u$ as well, since $M_i$ divides
$\alpha-\beta Dx_i$. As $u$ and $b'$ are coprime, $k=\pm1$. So $a'$, $b'$ and $D$
are bounded, and $|a'b'D|<M_i^{15/16}$ for large $M_i$, which is the test for
acceptance. With one word, the code takes the pair before the largest
quotient (Monagan 2004) and applies the same test.

**⟨1⟩4.** In a row, $D$ is only ever multiplied by the denominator of what
remains, so it divides the common denominator and is bounded. **⟨1⟩5. QED.**

**Theorem 7.** Let $q_1,q_2,\dots$ be primes. If only finitely many of them
are misleading, as defined below, and the modulus search ends, then `solve`
returns an accepted certificate.

**⟨1⟩1. Elimination modulo a prime $q$** scales rows to integers and reduces
each by the rules so far, greatest column first. A nonzero rest gives a rule
for its leading column and a pivot. At the end of a stage the new rules are
rewritten in the columns that are still free (`Echelon::substitute`), by
ascending column, so that each needs one pass. The result is what Theorem 1
describes, over the field with $q$ elements.

**⟨1⟩2. The rational answer dominates.** Let $\pi_{\ge c}$ keep the columns from
$c$ on. The number of leading columns of $R_k$ in $[c,n)$ is the rank of
$\pi_{\ge c}(R_k)$. A minor that is nonzero modulo $q$ is nonzero, so this
number is not smaller over $\mathbb Q$ than modulo $q$. Take the first stage
and there the greatest column where the pivot columns of the two differ.
The column belongs to the rational answer. `Image::compare` orders images by
this rule.

**⟨1⟩3. Selected rows.** Let $S$ be the rows that gave pivots modulo $q_1$.
They are independent over $\mathbb Q$, and span the same space as all rows
modulo $q_1$. Call $q_1$ misleading if the rational rules of the system
restricted to $S$ have other pivot columns than those modulo $q_1$, or if some
row outside $S$ is not in the rational span of the rows of $S$ up to its
stage. Both can happen only if $q_1$ divides one of finitely many nonzero
minors.

**⟨1⟩4. A further prime $q$** eliminates only $S$. If its image is smaller, $q$
is skipped. If it is greater, then $q_1$ is misleading by ⟨1⟩2, and the search
starts again. If it is equal and $q_1$ is not misleading, then the minor of the
pivot rows and columns of every stage is not divisible by $q$. The
rational rules have a denominator dividing that minor, and reduce to
the image.

**⟨1⟩5.** So the coefficients known modulo $q_1q_2\cdots$ are classes of the
rational ones, and Lemma 6 finds them. Before that, a guess can be wrong. It
is accepted only if the rules reduce all rows of $S$ to zero. There are as
many rules as independent rows in $S$, so then they are the right rules for $S$
by the argument of Theorem 1.

**⟨1⟩6.** If these rules do not reduce another row to zero, that row is not in
the span and $q_1$ is misleading. Otherwise H1 and H2 hold.

**⟨1⟩7. The modulus.** The order of the pivots is that of elimination modulo
$q_1$, so all leading minors $\Delta_i$ in that order are nonzero. Every $m$
prime to all $\Delta_i$ satisfies H3. The search starts at $2^{31}-1$ and goes
down.

**⟨1⟩8. QED.** Only finitely many primes are misleading or skipped.

**The two assumptions.** Neither failure could produce a wrong answer. The
search would only go on.

- For every stage and every $c$ fix one nonzero minor that shows the rank of
  $\pi_{\ge c}(R_k)$, for the whole system and for the rows in $S$. A
  misleading or skipped prime divides one of them. If their number is $\mu$
  and each has at most $\beta$ bits, at most $\mu\beta/61$ of the primes above
  $2^{61}$ are unsuitable. The code draws $q_i$ in descending order from
  $\pi\cdot2^{60}$. More than $10^{16}$ primes lie between $2^{61}$ and that
  number, which is more than $\mu\beta/61$ for any system that fits in memory
  today.
- The modulus search surely ends if the $\Delta_i$ have less than
  $3\cdot10^9$ bits together, since the product of all primes below $2^{31}$
  is longer. Beyond that, success of the first few moduli is
  expected but not proved.

## Families of vectors

**Theorem 8.** For classes $b_0,\dots,b_{s-1}$ in $V/R_K$ take columns
$y_0,\dots,y_{s-1}$ followed by the basis $F_K$, and the equations
$N_K(b_i)-y_i=0$. Then $y_i$ is a basis column iff $b_i$ is not a combination
of $b_0,\dots,b_{i-1}$. A vector on $F_K$ has a normal form on the $y_i$ alone
iff its class lies in the span of the family.

**⟨1⟩1.** The map $y_i\mapsto N_K(b_i)$, $e_c\mapsto e_c$ onto
$\operatorname{span}F_K$ has a kernel of dimension $s$. The $s$ equations are
independent and lie in it. So the quotient is $V/R_K$, with $y_i$ the class of
$b_i$.

**⟨1⟩2.** By Theorem 1 a column is in the basis iff it is not a combination of
smaller ones. The columns below $y_i$ are $y_0,\dots,y_{i-1}$.

**⟨1⟩3.** A class in the span is a combination of the independent members, by
⟨1⟩2. This is a vector on basis columns, hence the normal form by uniqueness.
The converse is clear. **⟨1⟩4. QED.** The rules of the other $y_i$ are a basis
of the relations.

## Arithmetic

- **Sums of residues** below $q<2^{62}$ stay below $2^{63}q$. A product is below
  $2^{62}q$, so one conditional subtraction restores the bound. Montgomery
  reduction needs a value below $2^{64}q$ (`Field::accumulate`).
- **Lehmer steps** simulate Euclid's algorithm on the leading 61 bits and stop
  when the two extreme quotients differ. All steps taken are then steps
  for the full numbers. In the half algorithm a block starts only if the
  smaller number has more than $t+62$ bits. A number that served as a divisor
  in the block is at least one unit of the 61-bit window, hence above $2^t$.
  So only the last remainder can be below $2^t$, and it is the first one.
- **Tests** compare division, greatest common divisors and the half algorithm
  with their definitions, and the whole module with textbook elimination in
  Rust and in Python. See `tests/linear*.rs` and `tests/linear_oracle.py`.
