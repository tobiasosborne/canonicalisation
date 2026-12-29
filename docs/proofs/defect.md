# Exact operations on a long line of duality defects

**Rust** [defect](../../src/defect.rs) · [example](../../examples/defect.rs) ·
[tests](../../tests/defect.rs) · [trace oracle](../../tests/defect_oracle.py).
**Guide** [A million defects](../defects.md).
**Local data** [Crossed theory](crossed.md).
**Lean** [Wave functions, measurement and typed replay](defect-replay.md).

Put $N=2m$ defects $\sigma^s$ of one species on a line, with $m>0$. With the total charge
fixed they span a space of dimension $2^{m-1}$. This page proves that a perfect
matching of the defects, with one sign per pair, describes every state reached
from paired defects by exchanges and by measurements of two defects. It gives
the update rules, exact probabilities, overlaps and tests for equality of
braids.

| Claim | Content | Rust |
|---|---|---|
| [A](#a-one-exchange-from-f-and-r) | The exchange of neighbours, from the F and R tables | `Exchange` |
| [B](#b-majorana-operators) | Majorana form, and the meaning of a distant channel | `Exchange::chirality`, `DefectState::channel` |
| [C](#c-signed-matchings) | Matchings are states, with constant-time updates | `cross`, `project`, `measure` |
| [D](#d-cycles-decide-overlaps-and-charges) | Overlaps, charges and certificates of orthogonality | `overlap`, `parity`, `segment`, `total` |
| [E](#e-braids) | Composition, powers, equality and the full twist | `Braid` |
| [F](#f-joining-separating-and-odd-lines) | Joining, separating, odd lines | `join`, `separate` |
| [G](#g-exchange-by-measurement) | Three measurements exchange two defects | `project` |
| [H](#h-traces) | Acceptance of a trace | `Trace::verify` |

## Conventions

Defects and pairs are numbered from zero. Bit 0 stands for the charge $1$ and
bit 1 for $\psi$. The three signs of the theory are $\kappa,s_e,s_\psi$ and
$\zeta=e^{2\pi i/16}$. Put

$$x=s\,s_\psi,\qquad t=\sqrt\kappa\,\zeta^{s_\psi},\qquad
r_0=R^{\sigma^s\sigma^s}_1=t^s,\qquad r_1=R^{\sigma^s\sigma^s}_\psi=t^{-3s}.$$

The number $x=\pm1$ is the **chirality**. The basis vector
$|b_0\dots b_{m-1}\rangle$ fuses defects $2j,2j+1$ to $b_j$ and then fuses the
results from left to right. The total charge is $\sum_jb_j$ modulo 2. Pauli
operators $X_j,Y_j,Z_j$ act on bit $j$, and $Z_j=1$ on $b_j=0$.

$B_i$ is the counterclockwise exchange of defects $i$ and $i+1$ given by $R$.
A product $VW$ performs $W$ first. States are rays. A statement about an
operator is exact unless it says "up to a phase".

## A. One exchange, from F and R

**Assume** the entries of [the crossed theory](crossed.md#the-data) for one
species and any of the eight sign choices.

**Prove**

$$B_i=\frac{r_0+r_1}2+\frac{r_0-r_1}2P_i=\varphi\,\frac{1+ixP_i}{\sqrt2},\qquad
P_{2j}=Z_j,\quad P_{2j+1}=X_jX_{j+1},\quad \varphi=r_0\zeta^{-2x}.$$

The $B_i$ satisfy the braid relations exactly.

**⟨1⟩1. Entries that occur.** For $a,b,c\in\{1,\psi\}$ the table has
$F^{abc}=1$ and $F^{a\sigma\sigma}=1$. It also has
$F^{\sigma\sigma\sigma}_\sigma[b,c]=\kappa(-1)^{bc}/\sqrt2$, because
$\chi(\psi,\psi)=-1$. The symmetry fixes both species. Neither neighbour passes
a fusion vertex when they exchange, so $U$ and $\eta$ do not enter.

**⟨1⟩2. Even positions.** Defects $2j$ and $2j+1$ already fuse to $b_j$.
Therefore $B_{2j}=\operatorname{diag}(r_0,r_1)$ on bit $j$.

**⟨1⟩3. Odd positions.** Let $b,b'$ be the bits of pairs $j,j+1$ and $d=b+b'$.

> **⟨2⟩1.** Let $C$ be the charge of the pairs before $j$. The associator
> $F^{Cbb'}=1$ groups the two pairs, and $(F^{b\sigma\sigma}_d)^{-1}=1$ gives
> the tree $(((\sigma\sigma)_b\sigma)_\sigma\sigma)_d$.
>
> **⟨2⟩2.** $F^{\sigma\sigma\sigma}_\sigma$ passes to the channel $c$ of defects
> $2j+1$ and $2j+2$. There the exchange is $\operatorname{diag}(r_0,r_1)$.
>
> **⟨2⟩3.** With $H=\frac1{\sqrt2}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$
> the operator on $b$ is
> $(\kappa H)^{-1}\operatorname{diag}(r_0,r_1)\,\kappa H=\frac{r_0+r_1}2+\frac{r_0-r_1}2X$.
> The matrix is symmetric, so rows and columns need no convention. Since $d$ is
> fixed, a flip of $b$ also flips $b'$.
>
> **⟨2⟩4.** Undo ⟨2⟩1. No phase remains, and $\kappa$ has cancelled.

**⟨1⟩4. Ratio.** $r_1/r_0=t^{-4s}$ and $t^4=\zeta^{4s_\psi}=i^{s_\psi}$, so
$r_1=i^{-x}r_0=-ix\,r_0$. Hence $\frac{r_0-r_1}2=ix\frac{r_0+r_1}2$, and
$\frac{r_0+r_1}2=r_0\frac{1-ix}2=\frac{r_0\zeta^{-2x}}{\sqrt2}$.

**⟨1⟩5. Braid relations.** Put $T_i=(1+ixP_i)/\sqrt2$. If $|i-j|>1$ then $P_i$
and $P_j$ commute. Neighbours anticommute and $P_i^2=1$. Expansion gives

$$2\sqrt2\,T_iT_{i+1}T_i=2ix\,(P_i+P_{i+1}),$$

since $1-P_i^2=0$ and $-(P_iP_{i+1}+P_{i+1}P_i)=0$, while
$(ix)^3P_iP_{i+1}P_i=ixP_{i+1}$. The result is symmetric in $i$ and $i+1$. Both
sides of the relation carry $\varphi^3$.

**⟨1⟩6. QED.** Steps ⟨1⟩2 to ⟨1⟩5.

**The phase.** A symmetry gauge multiplies $r_0$ and $r_1$ by one common phase.
Only their ratio is a property of the defect. The class of $B_i$ up to a phase
is therefore meaningful and $\varphi$ is a choice of gauge. The constants
$\kappa$ and $s_e$ do not enter the ratio.

**Other tables.** The proof used the entries in ⟨1⟩1 and $r_1=\pm i\,r_0$.
`Exchange::from_data` checks exactly these on a given table and returns the
first F entry that differs. It accepts all eight Ising braided theories. It
rejects equivalent data in another vertex gauge.

## B. Majorana operators

$$\gamma_{2j}=Z_0\cdots Z_{j-1}X_j,\qquad \gamma_{2j+1}=Z_0\cdots Z_{j-1}Y_j,\qquad
P_{ij}=-i\gamma_i\gamma_j\quad(i<j).$$

**Prove.** (1) The $\gamma_i$ are Hermitian, square to one and anticommute.
(2) $P_{i,i+1}=P_i$. (3) Conjugation by $B_i$ fixes the other $\gamma_j$, and

$$B_i\gamma_iB_i^{-1}=-x\,\gamma_{i+1},\qquad
B_i\gamma_{i+1}B_i^{-1}=x\,\gamma_i.$$

(4) $P_{ij}$ is the channel of $i$ and $j$ after $j$ moves next to $i$ by the
exchanges $B^x$. (5) The charge of consecutive defects $l,\dots,r-1$, with
$r-l$ even, is $P_{l,l+1}P_{l+2,l+3}\cdots$. (6) Complex conjugation exchanges
the two chiralities and sends $P_{ij}$ to $(-1)^{j-i-1}P_{ij}$.

**⟨1⟩1.** (1) is the Jordan–Wigner calculation. For (2),
$-iX_jY_j=Z_j$ and $-iY_jZ_jX_{j+1}=X_jX_{j+1}$.

**⟨1⟩2.** $T_i=(1+x\gamma_i\gamma_{i+1})/\sqrt2$ by (2). Both $\gamma_i$ and
$\gamma_{i+1}$ anticommute with $\gamma_i\gamma_{i+1}$, so
$T_i\gamma T_i^{-1}=T_i^2\gamma=x\gamma_i\gamma_{i+1}\gamma$ for either. This is
(3). All other $\gamma_j$ commute with $\gamma_i\gamma_{i+1}$.

**⟨1⟩3.** By (3), $B_k^x$ sends $\gamma_{k+1}$ to $x\cdot x\,\gamma_k=\gamma_k$.
Let $W=B_{i+1}^x\cdots B_{j-1}^x$. Then $W\gamma_jW^{-1}=\gamma_{i+1}$ and
$W\gamma_iW^{-1}=\gamma_i$, so $WP_{ij}W^{-1}=P_{i,i+1}$. This is (4). Passing
one intermediate defect on its other side changes the sign.

**⟨1⟩4.** Neighbours $l,l+1$ have the channel $P_l$ by claim A, and so on. The
charges $1$ and $\psi$ fuse by addition of bits. This is (5).

**⟨1⟩5.** The matrices $Z_j$ and $X_jX_{j+1}$ are real, so conjugation fixes
$P_i$ and replaces $x$ by $-x$ in $T_i$. Multiplying neighbours,
$P_iP_{i+1}\cdots P_{j-1}=(-i)^{j-i}\gamma_i\gamma_j$. Hence
$P_{ij}=i^{\,j-i-1}P_i\cdots P_{j-1}$, which gives (6). QED.

Let $\Gamma=P_{01}P_{23}\cdots P_{N-2,N-1}=(-i)^m\gamma_0\cdots\gamma_{N-1}$. It
is the total charge as a sign. It commutes with every $P_{ij}$ and $B_i$.

## C. Signed matchings

A **signed matching** pairs all $N$ defects and gives each ordered pair of
partners a sign with $s(j,i)=-s(i,j)$. It stands for the operators

$$A_{ij}=s(i,j)\,(-i)\gamma_i\gamma_j=A_{ji}.$$

For $i<j$ the pair has channel $1$ if $s(i,j)=1$ and $\psi$ if $s(i,j)=-1$.

### C1. A matching is a state

**Claim.** Exactly one ray satisfies $A_{ij}=1$ for all pairs. Different signed
matchings give different rays. If $i$ and $j$ are not partners, each channel of
$P_{ij}$ has probability $\frac12$.

**⟨1⟩1. Monomials.** For $S\ne\emptyset$ of even size, $\gamma_S=\prod_{i\in S}\gamma_i$
anticommutes with $\gamma_i$ for $i\in S$. So its trace is zero.

**⟨1⟩2. One ray.** The $A_{ij}$ of one matching commute and square to one. The
projection $\Pi=\prod\frac12(1+A_{ij})$ onto their common eigenspace expands
into $2^{-m}$ times products. All except $1$ are multiples of some $\gamma_S$
with $S\ne\emptyset$. By ⟨1⟩1, $\operatorname{tr}\Pi=2^{-m}2^m=1$.

**⟨1⟩3. Probability.** Let $k\neq j$ be the partner of $i$. Then $P_{ij}$
anticommutes with $A_{ik}$. In the state $\langle P_{ij}\rangle
=\langle A_{ik}P_{ij}A_{ik}\rangle=-\langle P_{ij}\rangle=0$.

**⟨1⟩4. Distinct rays.** By ⟨1⟩3 the partner of $i$ is the only $j$ with
$\langle P_{ij}\rangle\neq0$, and this value fixes the sign. QED.

There are $(2m-1)!!\,2^m$ such states. For four and six defects these are 12 and
120, twice the number of stabiliser states of one and two qubits. For eight
defects there are 1680, fewer than the $2\cdot1080$ stabiliser states of three
qubits in both charge sectors.

### C2. Exchange

**Claim.** Let $k$ and $l$ be the partners of $i$ and $i+1$. If $k=i+1$ then
$B_i$ fixes the state. Otherwise it gives the pairs $\{i,l\}$ and $\{i+1,k\}$
with

$$s'(i,l)=x\,s(i+1,l),\qquad s'(i+1,k)=-x\,s(i,k),$$

and leaves the others alone. For $B_i^{-1}$ replace $x$ by $-x$.

**Proof.** ⟨1⟩1. $B_i$ maps the ray of $\{A\}$ to the ray of
$\{B_iAB_i^{-1}\}$. ⟨1⟩2. Substitute claim B(3) in $A_{ik}$ and $A_{i+1,l}$.
⟨1⟩3. If $k=i+1$ then $\gamma_i\gamma_{i+1}$ maps to
$-x^2\gamma_{i+1}\gamma_i=\gamma_i\gamma_{i+1}$. ⟨1⟩4. $B_i^{-1}$ inverts (3),
which exchanges the signs. QED.

### C3. Projection

**Claim.** Let $i,j$ be distinct and $o=\pm1$. Project onto the channel with
$s(i,j)=o$. If $i$ and $j$ are partners the probability is one when $o$ is their
present sign and zero otherwise. If their partners are $k\ne j$ and $l\neq i$,
the probability is $\frac12$. The new state has the pairs $\{i,j\}$ and
$\{k,l\}$ with

$$s'(i,j)=o,\qquad s'(k,l)=s(k,i)\;o\;s(j,l).$$

The sign of the new outer pair is the product along the path $k,i,j,l$.

**⟨1⟩1.** The first case and the value $\frac12$ are C1.

**⟨1⟩2. The product.** Put $A'_{ij}=o(-i)\gamma_i\gamma_j$. Then

$$A_{ik}A_{jl}A'_{ij}=s(i,k)s(j,l)\,o\,(-i)^3\,
\gamma_i\gamma_k\gamma_j\gamma_l\gamma_i\gamma_j
=-s(i,k)\,o\,s(j,l)\,(-i)\gamma_k\gamma_l .$$

Here $\gamma_i\gamma_k\gamma_j\gamma_l\gamma_i\gamma_j
=-\gamma_k\gamma_j\gamma_l\gamma_j=\gamma_k\gamma_l$ and $(-i)^3=-(-i)$. Finally
$-s(i,k)=s(k,i)$.

**⟨1⟩3. Survivors.** The operator $A'_{ij}$ commutes with $A_{ik}A_{jl}$, since
it anticommutes with both factors, and with all other pairs. These operators
still equal one on the projected vector. So does $A'_{ij}$, hence also
their product ⟨1⟩2. The projected vector is nonzero. These $m$ operators form
the claimed matching, which fixes the ray by C1. QED.

Both updates preserve the total charge, because $\Gamma$ commutes with $B_i$ and
$P_{ij}$.

## D. Cycles decide overlaps and charges

Take two signed matchings $M,M'$ with signs $s,s'$ on the same defects. Their
union is a set of cycles $v_0,v_1,\dots,v_{2r-1}$ whose steps alternate between
$M$ and $M'$. A shared pair is a cycle with $r=1$. The **holonomy** of a cycle
is

$$h=s(v_0,v_1)\,s'(v_1,v_2)\,s(v_2,v_3)\cdots s'(v_{2r-1},v_0).$$

The length is even, so the direction does not matter.

### D1. One identity

**Claim.** On each cycle
$\displaystyle\prod_{M}A_e\prod_{M'}A'_e=-h$, with the products over its pairs in
$M$ and in $M'$.

**⟨1⟩1. $r=1$.** The product is $s(v_0,v_1)s'(v_0,v_1)=-s(v_0,v_1)s'(v_1,v_0)=-h$.

**⟨1⟩2. $r>1$.** By C3⟨1⟩2 with $k,i,j,l=v_0,v_1,v_2,v_3$,
$A_{v_1v_0}A_{v_2v_3}A'_{v_1v_2}$ is the operator of a pair $\{v_0,v_3\}$ with
sign $s(v_0,v_1)s'(v_1,v_2)s(v_2,v_3)$. The operators of one matching commute.
Move these three together. What remains is the product for a cycle with $r-1$ in
place of $r$ and the same $h$. Use induction. QED.

### D2. Overlap

**Claim.** Let unit vectors $\psi,\psi'$ belong to $M,M'$, and let there be $c$
cycles. If every holonomy is $-1$ then
$|\langle\psi,\psi'\rangle|^2=2^{c-m}$. Otherwise the vectors are orthogonal.

**⟨1⟩1. A cycle with $h=1$.** Let $X$ and $Y$ be its two products in D1. They
square to one and $XY=-1$, so $X=-Y$. Then
$\langle\psi,\psi'\rangle=\langle X\psi,\psi'\rangle=-\langle\psi,Y\psi'\rangle
=-\langle\psi,\psi'\rangle$.

**⟨1⟩2. All $h=-1$.** The value is

$$\operatorname{tr}\Pi\Pi'=4^{-m}\sum_{E\subseteq M,\;E'\subseteq M'}
\operatorname{tr}\Big(\prod_{E}A_e\prod_{E'}A'_e\Big).$$

By C1⟨1⟩1 a term vanishes unless $E$ and $E'$ cover the same defects. This
happens for the $2^c$ unions of cycles. There D1 makes the product one, with
trace $2^m$. The sum is $4^{-m}2^c2^m$. QED.

**Corollary.** Measuring all pairs of $M'$ in any order gives outcomes with
total probability $2^{c-m}$ and the state $\psi'$. The product of the commuting
projections is $\Pi'$.

### D3. Charges

For an even set $S=\{s_0<s_1<\cdots\}$ let
$Q_S=P_{s_0s_1}P_{s_2s_3}\cdots$. By claim B(5) this is the total charge if $S$
is a run of neighbours.

**Claim.** If $S$ contains the partner of each member, then $Q_S=\prod(-h)$ in
the state of $M$. The product runs over the cycles formed on $S$ by $M$ and the
pairs $\{s_{2a},s_{2a+1}\}$ with sign $+1$. Otherwise both values have
probability $\frac12$.

**⟨1⟩1.** In the first case multiply D1 over the cycles. The factors from $M$
equal one in the state.

**⟨1⟩2.** In the second case let $i\in S$ have its partner $k\notin S$. Then
$Q_S$ is a multiple of $\gamma_S$ and anticommutes with $\gamma_i$ but commutes
with $\gamma_k$. So it anticommutes with $A_{ik}$. Finish as in C1⟨1⟩3. QED.

**Certificate of orthogonality.** Let $S$ be the set of defects on a cycle with
$h=1$. It is closed under both matchings. The operator $Q_S$ is $\pm X$ with $X$
from D2⟨1⟩1. It has one value in $\psi$, and the opposite value in $\psi'$
because $X=-Y$. `Overlap::conflict` returns this set, and two calls of `parity`
confirm it.

## E. Braids

For a braid operator $W$ write $W^{-1}\gamma_jW=\varepsilon_j\gamma_{o(j)}$. This
is possible by claim B(3).

### E1. Rules

**Claim.** (1) If $W'=B_iW$ then
$\varepsilon'_i\gamma_{o'(i)}=x\,\varepsilon_{i+1}\gamma_{o(i+1)}$ and
$\varepsilon'_{i+1}\gamma_{o'(i+1)}=-x\,\varepsilon_i\gamma_{o(i)}$. Other entries stay.
(2) If $W=W_2W_1$ then $o(j)=o_1(o_2(j))$ and
$\varepsilon_j=\varepsilon_{2,j}\,\varepsilon_{1,o_2(j)}$. (3) The state $W\psi$ has the
pairs $\{i,j\}$ for which $o(i),o(j)$ are partners in $\psi$, with sign
$\varepsilon_i\varepsilon_j\,s(o(i),o(j))$. (4) Let $j$ lie on a cycle of $o$
with length $L$ and let $\varepsilon$ be the product of its signs. For
$n=qL+u$ with $0\le u<L$,
$W^{-n}\gamma_jW^n=\varepsilon^q\,W^{-u}\gamma_jW^u$.

**Proof.** ⟨1⟩1. For (1) use $B_i^{-1}\gamma_iB_i=x\gamma_{i+1}$ and
$B_i^{-1}\gamma_{i+1}B_i=-x\gamma_i$, from claim B(3). ⟨1⟩2. (2) is
$W_1^{-1}(W_2^{-1}\gamma_jW_2)W_1$. ⟨1⟩3. For (3),
$W\gamma_{o(i)}W^{-1}=\varepsilon_i\gamma_i$. Conjugate the operators of $\psi$.
⟨1⟩4. By (2), going once around the cycle multiplies $\gamma_j$ by
$\varepsilon$. Repeat $q$ times. QED.

`Braid::power` collects the signs on each cycle once. It therefore takes time
linear in $N$ for every exponent in `i128`.

### E2. Equality on one charge sector

**Claim.** Fix the total charge $\Gamma=\tau$. Two braid operators $W,W'$ agree
there up to a phase if and only if $W^{-1}P_iW$ and $W'^{-1}P_iW'$ agree there for
$0\le i<N-1$. For $N=2$ this always holds. For $N\ge4$ two operators
$\pm P_{ab},\pm P_{cd}$ agree on the sector if and only if they are equal, or $N=4$
and they are related by

$$P_{01}P_{23}=P_{12}P_{03}=-P_{02}P_{13}=\Gamma .$$

**⟨1⟩1. The $P_i$ act irreducibly.** An operator on the sector that commutes
with all $Z_j$ is diagonal. If it also commutes with all $X_jX_{j+1}$, its
diagonal entries agree, because these flips connect all bit strings of one
total. So it is a scalar.

**⟨1⟩2. First equivalence.** If the pullbacks agree then $W'W^{-1}$ commutes with
every $P_i$. Use ⟨1⟩1. The converse is clear.

**⟨1⟩3. Second equivalence.** For $N=2$ the sector has dimension one. Let
$N\ge4$. An invertible operator differs from its negative, so assume
$\{a,b\}\neq\{c,d\}$ and that the operators agree. Then the trace of their product on
the sector is its dimension. The product is a multiple of $\gamma_T$, where $T$ is the
symmetric difference and $2\le|T|\le4$. The trace on the sector is
$\operatorname{tr}\gamma_T\frac{1+\tau\Gamma}2$. By C1⟨1⟩1 it vanishes unless $T$ is
the set of all defects, so $N=4$.

**⟨1⟩4. Four defects.** Expand each product of the display. For example,
$P_{12}P_{03}=-\gamma_1\gamma_2\gamma_0\gamma_3=-\gamma_0\gamma_1\gamma_2\gamma_3=\Gamma$
and $P_{02}P_{13}=-\gamma_0\gamma_2\gamma_1\gamma_3=-\Gamma$. QED.

`Braid::difference` tests this criterion and returns the first $i$ at which it
fails. For $N\geq6$ it passes exactly when the two signed permutations are
equal or differ by one overall sign. Consecutive pairs $\{o(i),o(i+1)\}$
determine $o$, and the products $\varepsilon_i\varepsilon_{i+1}$ determine the
signs up to that choice.

### E3. What is known about the phase

**Claim.** Let $N\ge6$ and let $W,W'$ agree up to a phase on the sector $\tau$.
Let $w,w'$ count their exchanges with signs. Then $W=c\,W'$ there with
$c=\pm\varphi^{w-w'}$ if the signed permutations are equal, and
$c=\pm i^m\varphi^{w-w'}$ if they are opposite.

**⟨1⟩1.** Remove $\varphi$ from each exchange. The remaining products $U,U'$ of
$T_i^{\pm1}$ are real combinations of the $\gamma_S$, since
$T_i^{\pm1}=(1\pm x\gamma_i\gamma_{i+1})/\sqrt2$. So is $V=U'^{-1}U$.

**⟨1⟩2.** If the permutations are equal, $V$ commutes with every $\gamma_j$ and is
a scalar. The $\gamma_S$ are independent, so the scalar is real. As $V$ is
unitary it is $\pm1$.

**⟨1⟩3.** If they are opposite, $V$ anticommutes with every $\gamma_j$, as does
$\gamma_0\cdots\gamma_{N-1}$. By ⟨1⟩2 applied to their quotient,
$V=\pm\gamma_0\cdots\gamma_{N-1}=\pm i^m\Gamma$. QED.

`Braid::scalar` returns $\varphi^w$. The library does not compute the remaining
sign.

### E4. The full twist

**Claim.** Let $C=B_0B_1\cdots B_{N-2}$, which moves the last defect to the front.
Then $C^N$ has $N(N-1)$ exchanges and is a phase on each charge sector.

**Proof.** ⟨1⟩1. By claim B(3), $C\gamma_jC^{-1}=-x\gamma_{j+1}$ for $j<N-1$ and
$C\gamma_{N-1}C^{-1}=x^{N-1}\gamma_0$. ⟨1⟩2. Each $\gamma_j$ goes once around, so
$C^N\gamma_jC^{-N}=(-x)^{N-1}x^{N-1}\gamma_j=-\gamma_j$. ⟨1⟩3. Every $P_i$ is
fixed. Use E2⟨1⟩1. QED.

## F. Joining, separating and odd lines

**F1. Joining.** Placing a line of $N'$ defects to the right of $N$ defects gives
the tensor product. Its matching is the disjoint union, with the second set of
labels shifted by $N$.

**Proof.** The string $Z_0\cdots Z_{m-1}$ occurs twice in $P_{a+N,b+N}$ and
cancels. So $P_{a+N,b+N}=1\otimes P_{ab}$, and $P_{ab}=P_{ab}\otimes1$ for the
first line. Apply C1. QED.

**F2. Separating.** Let the interval $S=\{l,\dots,r-1\}$ contain the partner of
each member. Renumber $S$ and its complement in order and keep all signs. Then
each charge $Q_T$ with $T$ in one part has the same distribution as before.
The total charges satisfy $\tau=\tau_S\tau_{S^c}$.

**Proof.** ⟨1⟩1. By D3 the distribution of $Q_T$ depends only on the partners
and signs on $T$ and on the order of its members. ⟨1⟩2. $\gamma_S$ has even
degree and commutes with every $\gamma_j$ for $j\notin S$. Therefore
$\gamma_0\cdots\gamma_{N-1}=\gamma_S\gamma_{S^c}$. Compare the powers of $-i$.
QED.

To fuse two neighbours, measure them and separate the interval. If the channel
is $\psi$, this fermion carries the missing part of the total charge.

**F3. Odd lines.** Let $N=2m$ and consider only exchanges $B_i$ with $i<N-2$ and
channels among defects $0,\dots,N-2$. On the sector $\tau$ these act as on a line
of $N-1$ defects with total charge $\sigma^s$.

**Proof.** ⟨1⟩1. In the tree $(\cdots(\sigma\sigma)\cdots\sigma)_\sigma\sigma)_\tau$
the first $N-1$ defects fuse to $\sigma^s$ before the last one joins. The last
vertex is unique. So both spaces have the same basis. ⟨1⟩2. The listed
operators act inside the first subtree. ⟨1⟩3. The move
$F^{C\sigma\sigma}=1$ identifies this tree with the paired basis. QED.

## G. Exchange by measurement

**Claim.** Let $a,b$ be partners with sign $p=s(a,b)$ and let $i,j$ be two other
defects. Project $(i,a)$, then $(a,j)$, then $(a,b)$ onto its old sign $p$. Let
$u=s(i,a)$ and $v=s(a,j)$ be the signs found in the first two steps. Each step
has probability $\frac12$. At the end $a,b$ are partners with sign $p$, and the
other defects have undergone

$$\gamma_i\mapsto-y\gamma_j,\qquad\gamma_j\mapsto y\gamma_i,\qquad y=uv.$$

For $j=i+1$ this is $B_i$ if $y=x$ and $B_i^{-1}$ if $y=-x$.

**⟨1⟩1. $i$ and $j$ are not partners.** Let their partners be $k$ and $l$. Apply
C3 three times.

| Step | Pairs | New sign |
|---|---|---|
| $(i,a)$ | $\{i,a\},\{k,b\},\{j,l\}$ | $s(k,b)=s(k,i)\,u\,p$ |
| $(a,j)$ | $\{a,j\},\{i,l\},\{k,b\}$ | $s(i,l)=u\,v\,s(j,l)$ |
| $(a,b)$ | $\{a,b\},\{j,k\},\{i,l\}$ | $s(j,k)=s(j,a)\,p\,s(b,k)=v\,p\,s(k,b)$ |

The last entry is $uv\,s(k,i)$, so $s(k,j)=-y\,s(k,i)$ and $s(i,l)=y\,s(j,l)$. These
are the signs that the stated map gives.

**⟨1⟩2. $i$ and $j$ are partners.** The first two steps give
$s(j,b)=s(j,i)up$ and $s(i,b)=uv\,s(j,b)=v\,p\,s(j,i)$. The third gives
$s(j,i)'=s(j,a)\,p\,s(b,i)=(-v)\,p\,(-v\,p\,s(j,i))=s(j,i)$. The stated map also
preserves $\gamma_i\gamma_j$.

**⟨1⟩3.** No step acts on two partners, so C3 gives probability $\frac12$ each
time. The last statement is claim B(3). QED.

The sign $y$ comes from the outcomes. In terms of the two channels as signs
$o_1,o_2$, it is $y=-o_1o_2$ if $a$ lies on one side of both $i$ and $j$. If $a$
lies between them, $y=o_1o_2$.

## H. Traces

A trace lists the theory, initial channels, operations with their
probabilities, and the final pairs. The [format](../defects.md#traces) has no
other content.

**Claim.** `Trace::verify` accepts a trace exactly when every operation is
possible, each stated probability and their product are correct, and the stated
pairs describe the final ray.

**⟨1⟩1. Invariant.** The replay stores a braid $W$ and a matching state $\psi$ such
that the state after the operations read so far is $W\psi$ up to a phase.

> **⟨2⟩1.** Initially $W=1$ and $\psi$ is the listed basis state.
>
> **⟨2⟩2.** An exchange changes $W$ to $B_i^{\pm1}W$ by E1(1).
>
> **⟨2⟩3.** For a projection use $P_{ij}W\psi=W(W^{-1}P_{ij}W)\psi$. Here
> $W^{-1}P_{ij}W=\varepsilon_i\varepsilon_j(-i)\gamma_{o(i)}\gamma_{o(j)}$. This is
> $\pm P$ at the pair of old positions, with one more sign if $o(i)>o(j)$.
> The replay projects $\psi$ onto the corresponding channel by C3. The
> probability is the same because $W$ is unitary.

**⟨1⟩2.** At the end the replay computes the matching of $W\psi$ by E1(3). By C1
two matchings describe the same ray only if they are equal. The rows are
sorted, so comparison of lists is comparison of matchings. QED.

The signs $\kappa$ and $s_e$ do not affect any claim of a trace. A trace remains
true if they are changed.

A wrong chirality need not make a trace false. By claim B(6) it reverses only
channels at even distance, and a selected outcome can hide the change. The
trace of eight defects printed by the example is accepted with either species.
One exchange $B_1$ of two vacuum pairs separates the cases. It gives
$P_{02}=-x$ and $P_{13}=x$.

## Cost

| Operation | Time | Extra memory |
|---|---|---|
| Exchange, projection, channel of two defects | constant | none |
| Append an exchange to a braid | constant | none |
| Apply, compose, invert or take any power of a braid | $O(N)$ | $O(N)$ |
| Overlap, total charge, join, separate | $O(N)$ | $O(N)$ |
| Charge of a run of $k$ neighbours | $O(k)$ | $O(k)$ |
| Charge of a listed set of $k$ defects | $O(k)$ expected | $O(k)$ |
| Verify a trace with $K$ operations | $O(N+K)$ | $O(N)$ |

A state takes $4N$ bytes. A partner is below $2^{31}$ and shares a 32-bit word
with its sign. Probabilities store the exponent in `u64`. These are counts of
elementary steps in the algorithms above, not measurements.

## What was checked, and by what

| Statement | Exact test in Rust |
|---|---|
| Claim A and the braid relations | All basis vectors of six defects, 16 theories, operators computed from the crossed tables on left combs |
| Claim C and preservation of total charge | Random programs on 2, 4, 6 and 8 defects in 16 theories, compared after every step with exact amplitudes |
| Claim D | All pairs among the 12 and among the 120 states of four and six defects, with all even subsets, for one theory |
| D2 | Basis probabilities add to one for all 1680 states of eight defects |
| Claim E | Exact matrices for random pairs of words on 2, 4 and 6 defects in one theory. Composition and powers in 16 theories, with exponents up to the `i128` limits |
| F3 | Five defects as an odd line, 16 theories |
| Claim G | All 12 states, positions and outcomes, 16 theories |
| Claim H | Each token of a small trace replaced in turn by other tokens. Only the signs $\kappa,s_e$ may change |

The test oracle builds fusion trees with general labels. Its operators come
from $F^{-1}DF$ with entries looked up in `CrossedData`. It uses neither paired
bits nor Majorana operators. Its distant channels use claim B(4) as definition.

The Python oracle shares no code with the crate. It transcribes F and R again
and works on trees that fuse from the right. These use the entries
$F^{\sigma\sigma a}$ instead of $F^{a\sigma\sigma}$. For larger traces it uses a
second set of update rules, with an arrow on each pair instead of a sign.
Tests on finite inputs do not replace the proofs above.

## Limits

- All defects have the same species. Two defects of different species fuse to
  $e$ or $m$, and mixed lines are not implemented.
- A projection acts on two defects. Projecting the joint charge of four or more
  can lead to a state without a matching. `parity` gives its exact
  distribution, but there is no operation that performs it.
- There are no superpositions of different matchings and no gates outside the
  braid group. The phase of a state and the sign in E3 are not tracked.
- Anyons $e$ and $m$ do not appear as separate particles, and no defect moves
  around one.
- Exchanges are ideal operations on the fusion space. There is no model of
  noise, energy or a lattice.
- The Rust program is tested against these statements. No theorem relates its
  source code to them.

## Reproduce

```sh
cargo test --locked --test defect
cargo run --release --locked --example defect
cargo build --locked --example defect
python3 tests/defect_oracle.py target/debug/examples/defect
target/debug/examples/defect --trace 1000000 | python3 tests/defect_oracle.py -
```
