# Bare three-loop vacuum integrals

The two skeletons share one exact reduction over ℚ(d) to three scalar
masters. For the one-electron-loop 1PI self-dual calculation, this is
the step between scalarisation and the application of external factors.
The [four-, six- and eight-photon results](#the-first-three-orders)
are followed by the [reduction proof](#reduction-theorem), the
[master audit](#analytic-values-and-source-audit) and the
[replay derivation](#how-to-reproduce-the-independent-replay).

Run `bash check.sh` here for the independent checks, or point
`python3 evaluate.py /path/to/z2.json` at a background expansion. Python
3.10+ suffices for the reduction, with no third-party packages.

The input is an array, or a dictionary with separate `AABB` and `ABAB`
arrays. For instance, one crossed tetrahedron is

```json
[{"powers":[1,1,1,1,1,1],"num":[1],"den":[1]}]
```

The two nonempty integer coefficient arrays give the numerator and
denominator in ascending powers of d. Powers act on the following Euclidean
denominators in order, at mass one.

$$
 A=p^2+1,\quad B=(p+q)^2+1,\quad C=(p+r)^2+1,\quad
 H=(p+q+r)^2+1,\quad U=q^2,\quad V=r^2.
$$

The per-loop measure is $d^d k/\pi^{d/2}$. Negative powers insert
numerators. The adjacent skeleton AABB combines repeated powers at
A and has $h\le 0$. The crossed skeleton ABAB can also have positive H.
Both can have pinches. The caller must first reduce any external
tensor structures to d-dimensional scalar products.

`masters` reports coefficients of the basis
[used by Baikov](https://arxiv.org/pdf/hep-ph/9603267#page=3)
in the order T, M, N. His line order is U,V,B,C,H,A. T has indices
(1,1,1,0,0,0), M has (0,1,1,0,1,1), N has (1,1,1,1,0,0).
`overGammaCubed` gives the Laurent coefficients divided by
$\Gamma(1+\epsilon)^3$ for $d=4-2\epsilon$. A missing monomial or exponent
through the requested order means zero. The default is through the finite
part. Use `--through k` to change it, or `--masters-only` for the
unexpanded rational reduction. Out-of-table requests fail.

No skeleton weights, trace conventions, signs, field or coupling factors
are added. To convert each bare scalar integral to three Fourier measures
multiply by $(4\pi)^{-3d/2}$ and restore the mass factor
$(m^2)^{3d/2-\sum n_i}$. Keep any mass powers in the numerator coefficients
separate. No subtractions are performed.

The expansion of N/T uses [Schröder and Vuorinen, Eq. (6.13)](https://arxiv.org/pdf/hep-ph/0503209#page=14).
In the output L means $\log 2$, a4 and a5 mean
$\operatorname{Li}_{4,5}(1/2)$ and zeta3 and zeta5 denote zeta values.

## The first three orders

The unweighted inputs from the background calculation include the spin
trace with $\operatorname{tr}1=4$. The input digests are recorded in
[z2.first.sha256](z2.first.sha256), [z3.first.sha256](z3.first.sha256)
and [z4.first.sha256](z4.first.sha256).
The saved results [z2.first.json](z2.first.json),
[z3.first.json](z3.first.json) and [z4.first.json](z4.first.json)
contain the full rational master
coefficients as well as these results after division by
$\Gamma(1+\epsilon)^3$. All cubic poles vanish.
The [four-photon claim for a magnetic field](plane.first.json) uses the
same conventions with the rank-two input of the
[background calculation](../background/README.md#a-magnetic-field-of-rank-two).
`check.sh` regenerates that input, compares its digest and replays the claim
by the second route. The [compiled checker](../ibpcert/README.md) replays it too.

| skeleton | terms | distinct signed square orbits | $\epsilon^{-2}$ | $\epsilon^{-1}$ | finite |
| --- | ---: | ---: | ---: | ---: | --- |
| $b^4$ AABB | 1,293 | 663 | $112/5$ | $332/15$ | $-281026/405 + 512\zeta(3)$ |
| $b^4$ ABAB | 3,637 | 717 | $-32/5$ | $176/15$ | $1885163/1620 - 38257\zeta(3)/40$ |
| $b^6$ AABB | 5,181 | 2,615 | $-1664/21$ | $-70688/315$ | $-4169804/1575 + 2048\zeta(3)$ |
| $b^6$ ABAB | 17,193 | 3,100 | $256/21$ | $256/45$ | $65203087/12600 - 1451399\zeta(3)/336$ |
| $b^8$ AABB | 15,880 | 7,971 | $2432/5$ | $2848288/1575$ | $-77279984/11025 + 8192\zeta(3)$ |
| $b^8$ ABAB | 58,678 | 10,270 | $-256/5$ | $-122624/1575$ | $1225060117961/67737600 - 61651673\zeta(3)/4096$ |

Here $b=eB/m^2$ and $z=4b^2$ on the self-dual slice. The conversion
from $b^{2n}$ to $z^n$ contributes $4^{-n}$, independently of the
diagram weights. Each row is a bare scalar sum. Neither connected
reducible graphs nor extra electron loops enter the calculation.

Run the focused checks from any directory via the path to `check.sh`.
The default run needs the repo's pinned Lean 4.37.1 and Python only.
Optionally pass any of the original input paths for a digest check,
byte-for-byte comparison and independent replay. The large input files
are kept with the background calculation. From this folder, run

```sh
bash check.sh ../background/z{2,3,4}.json
```

[replay.py](replay.py) is an independent finite-part check. It imports
no producer modules. It reconstructs the Cartesian rows, chooses another
pivot order, computes two-mass moments via a tensor source, and propagates
exact Laurent series with explicit precision. It checks each reduced
coefficient through $\epsilon^3$ and the Laurent result through the finite
part. It does not certify rational-function equality at higher orders.
Its master input is [Grozin, Smirnov and Smirnov,
Eqs. (3.1)–(3.3)](https://arxiv.org/pdf/hep-ph/0609280#page=8).
For a different input, `python3 replay.py input.json output.json`
checks the default output of `evaluate.py` without using the saved digests.
The two methods share the physical master conventions and mathematical
IBP identities. Agreement checks the scalar integration step conditional
on the input and those identities.

[Masters.lean](Masters.lean) checks the general IBP eliminations,
the symmetry generators and signed transport, the Schwinger determinant
and its two insertion polynomials, photon descent and the soundness of
weighted row replay over a field. Its hypotheses `IBP` and `Routing`
separate analytic and change-of-variables obligations. The field can
contain the dimensional regulator. The Python runs are separate
implementations. The Lean theorems do not assert that the Python
interpreter, JSON parsing, master evaluations or analytic continuation
are correct.

## Reduction theorem

**Assumptions.** Regard the integrals as meromorphic functions of $d$,
with standard dimensional regularisation of scaleless subintegrals.
Assume unit-Jacobian reroutings, vanishing integrated divergences and
continuation of the Schwinger and beta identities used below. These are
analytic hypotheses. In particular a total derivative may be continued
from a common convergence region with auxiliary indices. This prescription
is needed even for the three tadpoles at $d=4$. Work over $\mathbb Q(d)$
for the coefficients, before fixing $d=4-2\epsilon$. A zero *polynomial*
cannot be a pivot. A pivot that vanishes only at the expansion point
requires Laurent division.

**Claim.** For every integer sextuple the following finite recurrence
expresses its integral $I(a,b,c,h,u,v)$ as $tT+mM+nN$. Here $m$ in the
linear combination is a coefficient, with the physical mass already set
to unity. This is a spanning statement. No independence of the three
analytic functions is required.

### ⟨1⟩1. Preserve all index data under rerouting

⟨2⟩1. The transformations $(p,q,r)\mapsto(p+q,-q,r)$ and
$(p,q,r)\mapsto(p,r,q)$ have unit absolute determinant. In line order
they induce $(A\ B)(C\ H)$ and $(B\ C)(U\ V)$. Pull back exponents
by these permutations. A reflection in the other axis is the conjugate
of the first by the second. The two independent flips give four images
and exchange of the axes gives the remaining four. The implementation
takes the maximum by its pivot preference and then lexicographic order
to settle ties. The ordering has no effect on the integral.

⟨2⟩2. The identity $2q\cdot r=A+H-B-C$ turns a numerator insertion
into four shifted indices. The first flip negates this expression.
For example $(2,1,1,-1,1,1)$ goes to $(1,2,-1,1,1,1)$. Moving the
denominators while keeping the numerator at H gives a different integral
in the oracle. See `signed_transport`, `numerator_flip` and
`weighted_transport` in Lean.

⟨2⟩3. If no two opposite massive corners are positive, after ⟨2⟩1
one loop appears only in a polynomial and a possible pure massless
power. Its integral is scaleless. With exactly two positive opposite
corners orient them at B,C. If either photon is absent, fixing
$y=p+q,z=p+r$ again leaves a pure massless or polynomial integral.
These tests justify the zero rows, including cases with negative powers.
With three positive corners put the missing one at H.

### ⟨1⟩2. Generate first-order identities

⟨2⟩1. Write $I[F]$ for insertion of a rational function $F$ into
the seed integral. Thus $I[A/B]=I(a-1,b+1,c,h,u,v)$.
With independent squared masses, differentiating a denominator gives
$-\partial_{m_i^2} I(n)=n_i I(n+e_i)$. A raised propagator is often
called a dot. To avoid a system involving many simultaneous derivatives,
use just the vector fields in ⟨2⟩2 and ⟨2⟩3.

⟨2⟩2. Let $k=(p,q,r)$ and let $l_i$ give the linear form on line $i$.
The product rule for $\partial_{k_s}\cdot(k_t\,\prod D_i^{-n_i})$
gives

$$
 d\delta_{st} I=\sum_i n_i l_{is}
 I[2(l_i\cdot k)\cdot k_t/D_i].
$$

For example $2p\cdot q=B-A-U$, $2p\cdot r=C-A-V$ and
$W=2q\cdot r=A+H-B-C$. These and $p^2=A-1$ reconstruct every dot
product. With $s=q$ and $t=q,r$ respectively the equations become

$$
 \begin{aligned}
 (d-2u-b-h) I &= I[b(U-A)/B+h(U-C)/H],\\
 0&=I[b(H-B-V)/B+h(H-B+V)/H+uW/U].
 \end{aligned}
$$

The second equation has been multiplied by $-1$ relative to the
divergence residual. Define $Q$ as the left side minus the right side
of the first equation and $R$ as the right side of the second.

⟨2⟩3. Sum the three Euler fields $s=t$. Each massive line contributes
$2(D_i-1)$ in the numerator and each photon contributes $2D_i$.
Consequently

$$
 (3d-2\sum_i n_i)I+2I[a/A+b/B+c/C+h/H]=0.
$$

This also follows by simultaneous mass differentiation in ⟨2⟩1 and
homogeneity. In Lean, `IBP` records these analytic equations,
the shear $\partial_q\cdot p$ at a simple adjacent seed and the
dilation of $p$ at fixed $p+q,p+r$. It does not assume the solved
recurrences below.

### ⟨1⟩3. Four positive massive powers reduce to N and pinches

⟨2⟩1. Pick a dotted corner B by ⟨1⟩1. Let $b$ be its power **after**
lowering by one. Apply $Q$ at $u+1$ and add $R$ at $v+1$.
The two terms with H raised cancel. Solving the remaining equation
gives the following identity, with every insertion on the right
relative to the lowered seed.

$$
\begin{aligned}
 2b I[1/B] = I\big[&
 (d-2u-2-b-h)/U+bA/(BU)+hC/(HU)\\
 &+bH/(BV)+(h-b)/V-hB/(HV)+uW/(UV)\big].
\end{aligned}
$$

Each term has lower total massive power than the target or fewer
positive corners. The pivot $2b$ is nonzero. See `crossedDot`.

⟨2⟩2. Denote $I(1,1,1,1,u,v)$ by $J(u,v)$. The two flips in
⟨1⟩1 act transitively on its four corners even when $u\ne v$.
The dilation in ⟨1⟩2 therefore expresses a single dot at $u=w-1$
in terms of $J(w-1,v)$. Substitute this in $Q$ at $u=w$ and identify
the two pinches by reflection. The result, `crossedPhoton`, is

$$
 4(d-2w-2)J(w,v)=(6+2w+2v-3d)J(w-1,v)-8I(0,2,1,1,w,v).
$$

⟨2⟩3. For $u>0$ use $w=u$ and solve for the left side. For $u<0$
use $w=u+1$ and solve for $J(w-1,v)$. When $u=0$ exchange axes if
$v\ne0$. Both pivot polynomials are nonzero. The unpinched child
decreases $|u|+|v|$ by one, as in `photon_decreases`.
The terminal value $J(0,0)=N$ is the four-mass banana.

### ⟨1⟩4. Three positive massive powers reduce to T and pinches

⟨2⟩1. For $h\le0$, a dot at B or C can be removed with $Q$ alone
after orienting it at B and taking the lowered seed as in ⟨1⟩3.

$$
 bI[1/B]=I[(d-2u-2-b-h)/U+bA/(BU)+h(C/U-1)/H].
$$

The $h$ term is omitted when $h=0$. Otherwise it reduces the numerator
degree. This is `adjacentSide`.

⟨2⟩2. When $b=c=1$ the vector field
$p\cdot(\partial_p-\partial_q-\partial_r)$ changes A while fixing B,C.
Its action on H is $-B-C+U+V+2$, on U it is $A+U-B$ and on V
it is $A+V-C$. Terms pinching B or C are zero by ⟨1⟩1 whenever
the accompanying power of H is nonpositive. For $h=0$ the H
derivative has zero coefficient. Thus `adjacentCentre` gives

$$
 2a I[1/A]=I[2a+u+v-d+h(U+V+2)/H+uA/U+vA/V].
$$

⟨2⟩3. Write $X_h(u,v)=I(1,1,1,h,u,v)$ and
$P_{b,h}(u,v)=I(0,b,1,h,u,v)$. With $h<0$, add $Q$ on $X_h(u,v)$
to $R$ on $X_{h+1}(u-1,v)$. The B dot at $h,u-1$ and the
undotted term at $h+1,u-1$ both cancel. Drop scaleless terms by
⟨1⟩1. The resulting `adjacentNumerator` equation is

$$
\begin{aligned}
 (d-u-2-h)X_h(u,v)={}&I(1,2,1,h+1,u-1,v-1)-P_{2,h}(u,v)\\
 &-(h+1)X_{h+2}(u-1,v-1)-(u-1)P_{1,h+1}(u,v).
\end{aligned}
$$

At $h=-1$ omit the term with $h+2$. Both two-mass terms matter.

⟨2⟩4. Set $X=X_0$, $Y=I(1,2,1,0,u,v)$ as a function of $u,v$.
By ⟨1⟩2, $Y(u-1,v)=(d-2u-1)X(u,v)+P_{2,0}(u,v)$.
In $\partial_q\cdot p$, insert
$2p\cdot(p+q)=A+B-U-2$ and $2p\cdot q=B-A-U$.
Eliminating $Y(u-1,v)$ gives

$$
 2Y(u,v)=(2+u-d)X(u,v)-uP_{1,0}(u+1,v).
$$

Use the first equality at $w=u+1$ to eliminate the remaining dot.
This proves `adjacentPhoton`,

$$
 2(d-2w-1)X(w,v)=(1+w-d)X(w-1,v)
 -(w-1)P_{1,0}(w,v)-2P_{2,0}(w,v).
$$

Solve in the direction of ⟨1⟩3. The terminal value $X(0,0)=T$
factorises into three tadpoles by changing to $p,p+q,p+r$.
For example $X(1,0)=(2-d)T/[2(d-3)]$, and

$$
 X(1,1)=\frac{(d-2)^2}{4(d-3)^2}T+
         \frac{3d-8}{4(d-3)}M .
$$

### ⟨1⟩5. Two opposite positive massive powers reduce to M

⟨2⟩1. Let $D=d/2$, $n=(0,b,c,0,u,v)$ and $f=u+v-D$.
By ⟨1⟩1 the four remaining powers are positive.
Hold $y=p+q,z=p+r$ fixed and put $k=y-z$. Integrating q against
$U^{-u}V^{-v}$ gives $(k^2)^{-f}$ times

$$
 B_D(u,v)=\frac{\Gamma(D-u)\Gamma(D-v)\Gamma(f)}
 {\Gamma(u)\Gamma(v)\Gamma(2D-u-v)} .
$$

Indeed combine the photon parameters, shift $q$ by the fraction $xk$,
and integrate the common parameter and the beta density in $x$.

⟨2⟩2. The remaining two massive lines and $(k^2)^{-f}$ give

$$
 E_D(b,c,f)=
 \frac{\Gamma(D-f)\Gamma(b+c+f-2D)\Gamma(b+f-D)\Gamma(c+f-D)}
 {\Gamma(D)\Gamma(b)\Gamma(c)\Gamma(b+c+2f-2D)} .
$$

For Schwinger parameters $s,t,l$ the Gaussian determinant is
$st+l(s+t)$. Integrate $l$ by the substitution $l=st x/(s+t)$.
The beta integral contributes $\Gamma(f)\Gamma(D-f)/\Gamma(D)$,
canceling the original $1/\Gamma(f)$. Integrating $s+t$ and
$s/(s+t)$ gives the other gamma factors. The product $B_D E_D$
at $b=c=u=v=1$ defines M. At arbitrary positive powers and shifts
$D\mapsto D+s$ for integer $s\ge0$, each gamma argument differs from
its reference by an integer. Repeated $\Gamma(x+1)=x\Gamma(x)$
gives the exact rational ratio in `mixed`.

⟨2⟩3. Remaining A,H numerator powers can be inserted one at a time.
Write $P(\alpha)=\det\sum_j\alpha_j l_j l_j^t$. Each independent
triple of line vectors has determinant $\pm1$, and the dependent
triples are ABU, ACV, BHV, CHU. Lean proves the expansion directly in
`determinant_support` and verifies both derivatives in `insertA` and
`insertH`. After the three Gaussians the kernel is
$\exp(-\sum_{j=1}^4\alpha_j)P^{-D}$. Applying $-\partial_{\alpha_i}$
for $i=A,H$ yields

$$
 I_d(n-e_i)= I_d(n)+D
   \sum_{\{j,k\}:\,\det(l_i,l_j,l_k)\ne0}
    n_j n_k I_{d+2}(n+e_j+e_k).
$$

The sum uses unordered pairs. The first term is the mass squared.
The other term differentiates $P^{-D}$, whose additional inverse
power of $P$ shifts the dimension by two. Multiplication by
$\alpha_j$ raises its index and contributes $n_j$ from the gamma
normalisation. Equivalently integrate by parts in $\alpha_i$ at
general indices, then continue, which explains the same factors
even for zero or negative indices. Every nonzero child has strictly
lower total degree of the two massive numerators. This proves the
recursion `moment`.

### ⟨1⟩6. The recursion terminates and preserves sums

⟨2⟩1. Order states lexicographically by number of positive massive
powers, total negative massive degree, sum of excesses of positive
massive powers above one, then $|u|+|v|$. All are natural numbers
and invariant under ⟨1⟩1. In ⟨1⟩3 a dot elimination lowers the first
or third component. In ⟨1⟩4, ⟨2⟩1–2 lower the first, second or
third, and ⟨2⟩3 lowers the first or second. The undotted recursions
either pinch or lower the last component. In ⟨1⟩5 the dimension shift
does not offset the decrease in negative degree. Thus strong induction
proves the claim for every finite signed input.

⟨2⟩2. Each pivot is nonzero over $\mathbb Q(d)$. For any field
specialisation a nonzero pivot is still required by `solvePivot`.
Given a row table, `replay_sound` starts with true base entries,
requires every dependency to be established, compares the weighted
right sides and cancels the pivot. Induction on the remaining rows
proves equality for the requested sum. Coefficients and multiplicities
are retained by `weighted_congr`. Memoising a solved tuple or adding
coefficients of orbit mates before solving is therefore sound.
This theorem is a field-level replay specification. The executable
cross-check below regenerates identities independently.

⟨2⟩3. The producer uses integer numerator and denominator polynomials
with coprime content and positive leading denominator. For common
linear factors it accepts only exact synthetic division. If the
denominator cannot be split by this fast path, primitive
pseudo-remainders compute the full gcd. In a product of reduced
fractions a common factor can only cross from one numerator to the
other denominator, so these two gcds suffice. No numerical evaluation
points are needed. Both implementations require memory for their
reachable states and have finite machine and Python recursion limits.
The CLI rejects malformed terms, zero denominators and unsupported
series orders. It constructs the complete result before writing JSON.
Resource exhaustion is a failed run and yields no completeness claim.

**QED.**

## Analytic values and source audit

**Assumptions and claim.** In addition to the assumptions above, take
the gamma expansion and the stated massive vacuum evaluations as
analytic input. The following substitutions suffice for the four
saved finite parts. The separate unit crossed example probes one
higher order than those sums.

**⟨1⟩1. Fix the measure and T.** Write $e=\epsilon$ in this section,
$G=\Gamma(1+e)$ and $\bar I=I/G^3$. The one-loop radial integral is
$\Gamma(1-D)=G/[e(e-1)]$. Thus $\bar T=[e(e-1)]^{-3}$.
This sign matters. [Schröder and Vuorinen, Eq. (6.4)](https://arxiv.org/pdf/hep-ph/0503209#page=13)
use the one-loop tadpole J with an additional $\pi^D$. Their ratios
to $J^3$ agree with our ratios to T. This checks the overall sign and
removes the measure factor.

**⟨1⟩2. Expand M.** Substitute unit powers in ⟨1⟩5 of the reduction
proof and shift gamma arguments to one. The result is

$$
 \frac{M}{T}=
 \frac{-2(1-e)^2(1-4e)}{3(1-3e)(2-3e)(1-2e)}
 \frac{\Gamma(1-e)\Gamma(1+3e)\Gamma(1+2e)^2}
 {\Gamma(1+e)^2\Gamma(1+4e)} .
$$

For $k\ge 2$ the logarithm of the gamma quotient has coefficient
$(-1)^k[(-1)^k+3^k+2\cdot2^k-2-4^k]\zeta(k)/k$.
The linear and quadratic terms vanish. Exponentiating gives
$1+8\zeta(3)e^3-2\pi^4 e^4/5+144\zeta(5)e^5+
(32\zeta(3)^2-4\pi^6/7)e^6+O(e^7)$.

**⟨1⟩3. Expand N and check a second expression.** In the producer
the seven coefficients of N/T are transcribed from
[Schröder and Vuorinen, Eq. (6.13)](https://arxiv.org/pdf/hep-ph/0503209#page=14).
In particular they start

$$
 \frac NT=-2-\frac53e-\frac12e^2+\frac{103}{12}e^3+
 \frac7{24}(163-128\zeta(3))e^4+O(e^5).
$$

⟨2⟩1. For a separate route, identify $I_0^3=T$, $I_1=M$, $I_5=N$
in [Grozin, Smirnov and Smirnov, Eqs. (2.22) and (3.1)–(3.3)](https://arxiv.org/pdf/hep-ph/0609280#page=8).
Their gamma product for M follows from ⟨1⟩5 by canceling $\Gamma(D-f)$
and using $\Gamma(2-D)=(1-D)\Gamma(1-D)$. With
$F=(3d-10)(3d-8)$ the second expression is

$$
 \bar N=-\frac{4(d-2)^2(3d-11)}{(d-3)F}\bar T
        -\frac{7(d-4)}{2d-7}\bar M
        +\frac{64(d-4)^2}{(d-2)(d-3)F}B_4(e).
$$

⟨2⟩2. Use [Broadhurst, Eqs. (18), (40), (43)](https://arxiv.org/pdf/hep-th/9604128#page=17)
with $L=\log 2$, $a_k=\operatorname{Li}_k(1/2)$. In this definition
the factor $(1-e)(1-2e)/2$ on the difference of two normalised
tetrahedra is **included**. It affects the linear term.

$$
\begin{aligned}
 B_4(e)={}&16a_4+\tfrac23L^4-\tfrac23\pi^2L^2-\tfrac{13}{180}\pi^4\\
 &+e\left(96a_5-\tfrac45L^5+\tfrac43\pi^2L^3+
       \tfrac{17}{15}\pi^4L-\tfrac{239}{2}\zeta(5)\right)+O(e^2).
\end{aligned}
$$

The prefactor in $N/T$ starts at $e^5$. Thus ⟨2⟩2 checks the full
producer table through degree six. The test inserts $e^{-3}$ times
each of M,N so the finite coefficient of the result examines degree
six. Both routes require analytic input about the same underlying
master. Their agreement checks the translation and expansion, without
proving the analytic theorem.

**⟨1⟩4. Check the six-line integral.** The recursion of ⟨1⟩3
of the reduction proof gives, at unit powers,

$$
 J(1,1)=
 \frac{(d-2)^2(5d-18)}{8(d-4)^2(d-3)}T+
 \frac{F}{4(d-4)(2d-7)}M+\frac{F}{16(d-4)^2}N.
$$

⟨2⟩1. [Schröder and Vuorinen, Eq. (6.26)](https://arxiv.org/pdf/hep-ph/0503209#page=16)
give the same identity. The two four-line diagrams share a prefactor,

$$
 \frac{F}{16(d-4)^2}\left(N+\frac{4(d-4)}{2d-7}M\right).
$$

Distributing the prefactor gives the coefficient of $M$ above.
The test `check_masters` also drops the prefactor from $M$ alone
and verifies that this transcription error introduces a spurious
$+1/(3e^4)$ pole after division by $G^3$.

⟨2⟩2. A separate check is [Broadhurst's $V_{4N}$, Eqs. (3), (11),
(14)](https://arxiv.org/pdf/hep-th/9803091#page=3), with four massive
lines and opposite massless lines. The pole is $2\zeta(3)/e$.
Using $V_{3T}$ and $2B_4(0)$ for the finite difference gives

$$
 \bar J(1,1)=\frac{2\zeta(3)}e+6\zeta(3)-\frac{11}{45}\pi^4
   +\frac43(L^4-\pi^2L^2)+32a_4+O(e).
$$

Both this and the adjacent example
$\bar X(1,1)=-2/(3e^3)-11/(3e^2)-14/e-139/3+8\zeta(3)/3+O(e)$
are executable checks.

**⟨1⟩5. Count the necessary orders.** For the six saved sums the
coefficient of M is regular and those of T,N have at most simple poles.
Consequently $e^4\bar I$ is regular. It equals the sum of the three
coefficients multiplied by e, times $(1,M/T,N/T)$, divided by
$(e-1)^3$. To degree four this needs M/T through degree three,
N/T through degree four and no $B_4$ value. For the crossed rows
the leading coefficients of N are $-597/(640e)$, $5245/(5376e)$ and
$-57949/(65536e)$
respectively. Expanding one order less would miss a finite term.

⟨2⟩1. [Finite.lean](Finite.lean) checks precisely these bounds,
requires every leading denominator to be nonzero, and cross-multiplies
the two channels $1,\zeta(3)$ in $\mathbb Z[e]/(e^5)$ after clearing
integer denominators. The coefficients of the master ratios are
scaled by 48. A denominator with one zero at $d=4$ is divided by e,
which requires its coefficient through degree five. Horner substitution
implements $d=4-2e$. The triangular convolution has nonzero diagonal,
so successive cancellation proves `cancel` and `check_unique`.

⟨2⟩2. [finite.py](finite.py) generates six closed theorems from the
integers in the saved JSON, one per skeleton and order. The kernel checks
them in `check.sh`. This formal step starts at the saved rational
coefficients with the master numbers above. JSON translation and
deriving the rational coefficients from the original terms are
separate engineering obligations.

**QED.**

## How to reproduce the independent replay

**Claim and premises.** With the same dimensional continuation, the
following checks give a second finite-part route from the signed
terms. Its identities are generated in momentum components. Its
two-mass integrals are evaluated without shifting dimension.

**⟨1⟩1. Reconstruct the pivots.** Generate each Cartesian divergence by
the first formula of step ⟨1⟩2 in the reduction proof. The code
`cartesian` emits the constant and linear coefficients in $\epsilon$.
Generate the orbit by closing the two generators and prefer the
smallest dotted power available. Move all target occurrences
to one side of the combined equation. For example, when all massive
powers are one, four copies of the q Euler row at $w$ plus the sum of
the three Euler rows at $w-1$ remove all raised massive lines. A zero
pivot, a cycle or insufficient precision fails the run.

**⟨1⟩2. Compute the mixed moments directly.** Hold
$y=p+q,z=p+r,k=y-z,K=k^2$ fixed. The two polynomial insertions
are generated by

$$
 \exp(sA+tH)=\exp(sB+tC+(s+t)U+2l\cdot q),\qquad l=tz-sy .
$$

⟨2⟩1. The factor $U^j$ simply changes $u$ to $u-j$.
After that replacement, complete the square in the two photon
Schwinger parameters. For their sum $S$ and second fraction $x$,
the shift by $xk$ contributes
$\exp(2x l\cdot k+l^2/S-Sx(1-x)K)$. Integrate each coefficient
with the same gamma and beta steps as in the two-mass proof. The
coefficient multiplying $(2l\cdot k)^n(l^2)^m/(n!m!)$ is

$$
 K^{D-u-v+m}
 \frac{\Gamma(u+v-D-m)\Gamma(D-v+m)\Gamma(D-u+m+n)}
 {\Gamma(u)\Gamma(v)\Gamma(2D-u-v+2m+n)} .
$$

⟨2⟩2. Substitute
$2l\cdot k=(t-s)(B-C)-(s+t)K$ and
$l^2=s^2(B-1)+t^2(C-1)-st(B+C-2-K)$.
Extract $i!j![s^i t^j]$ for $A^iH^j$. The dictionary in
`generators` computes this coefficient by differentiating the
exponential in one source at a time. A further factor $B^g C^h K^r$
calls $E_D(b-g,c-h,u+v-D-m-r)$ in the original dimension. Terms
with a remaining nonpositive propagator are scaleless. Dividing by the
unit M value cancels all noninteger gamma parts. This proves the
alternative ratio used by `tensor_ratio`.

**⟨1⟩3. Keep the error orders.** A Laurent jet with lower bound $l$
and known coefficients through $h$ has unknown remainder $O(e^{h+1})$.
Addition takes the lesser precision. For multiplication the known
order is $\min(h_x+l_y,h_y+l_x)$. For division by a known leading
term at $l_y$, successive cancellation gives known order
$\min(h_x-l_y,h_y+l_x-2l_y)$. These follow by multiplying out both
remainders. The initial precision cap is ten. Replay requires the
three master coefficients through degree three and observes the
same order limits in the alternate gamma and $B_4$ evaluation.
This checks the claimed finite part, including all poles.

**⟨1⟩4. Use small independent controls.** In one dimension, the Fourier
transform of $(1+p^2)^{-n}$ with unnormalised $dp$ is
$\pi e^{-|x|}P_n(|x|)$ with
$[x^k]P_n=\binom{2n-k-2}{n-1}/(2^{2n-2-k}k!)$ for $0\le k<n$.
This follows by differentiating the transform of $(p^2+m^2)^{-1}$
in $m^2$. The four-line integral divided by T is then
$\int_0^\infty e^{-4x}\prod P_{n_i}(x)\,dx$. It gives $N/T=1/4$
and four further rational checks with dots. Separately, `oracle.py`
tests all nine exact Cartesian identities at twelve signed seeds,
bad powers, a misrouted numerator, wrong multiplicities, plausible
coefficient changes, truncated master data and zero denominators.

**QED.**

## Coverage and cost of these runs

The recurrence covers every integer power vector in this equal-mass
six-line family. It accepts a scalar expansion at any multiplicity.
It does not generate numerators, establish a recurrence in photon
number or carry subtraction forests. The input must already have the
correct trace, regulator and tensor factors. A bare answer alone is
not an on-shell amplitude.

These are individual diagnostic runs on a shared Intel Core i7-1365U
with Python 3.12.3, the default interpreter flags, one Python process
per route and the digests above. Other calculations ran concurrently.
The producer used the arithmetic in `9c25efc`. The replay used
`ecdbfd8`. The output is the complete saved JSON, including the Laurent
result. Each command included JSON I/O. Wall and user times are seconds.
A dash indicates an unrecorded sample.

| workload | route | cached states | cache hits | output bytes | wall | user | max RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| four photons | evaluate | 4,910 | 15,432 | 4,036 | 8.116 | 7.660 | — |
| four photons | replay | 6,509 | 20,044 | — | 17.66 | 17.41 | 36,896 |
| six photons | evaluate | 20,699 | 78,026 | 5,565 | 48.65 | 47.94 | 121,012 |
| six photons | replay | 30,818 | 109,036 | — | 94.36 | 92.27 | 136,408 |

Counts are the reported final cache sizes and hits of the main
recurrences over both skeletons together. Auxiliary moment caches
are excluded from the counts and included in process memory.
The earlier full-gcd route at `412cac2` took 159.106 wall and 158.014
user seconds for the same six-photon output. Both outputs matched
byte for byte. The combined four-photon `check.sh` run, including
the default small controls, Lean 4.37.1 with two threads, the full
producer and independent replay, took 34.67 wall seconds, 36.56 user
seconds and 594,088 KiB maximum RSS reported by GNU time. These single
samples document the run conditions and do not estimate timing variance.
