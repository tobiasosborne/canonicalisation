# How large are the loop corrections?

[ratios.csv](ratios.csv) gives rigorous numerical enclosures **conditional
on the supplied on-shell coefficients**. Each row has $N=2n$ external
photons in the local, all-plus, single-electron-loop sector. The endpoints
are rational numbers printed in decimal notation. Their distance bounds
the numerical error from evaluating the constants and rounding. It has
no bearing on systematic errors in the calculation or the extrapolation
to infinite photon number.

In the notation of [matching](../matching/README.md) the two ratios are

$$
 \rho_2=\frac{c_n^{(2)}}{\alpha\pi\,c_n^{(1)}}=\frac{F}{U_0\pi^2},
 \qquad
 \rho_3=\frac{c_n^{(3)}}{(\alpha\pi)^2 c_n^{(1)}}=\frac{D_n}{U_0\pi^4}.
$$

[Dunne and Schubert, §6](https://arxiv.org/pdf/hep-th/0409021#page=7)
motivate the respective limits $1$ and $1/2$ by a conjectural extension
of a dispersion argument. The first [follows](#13-the-two-loop-limit) from
the closed two-loop formula. The three-loop ratio increases at every order
and reaches $0.47197$ at $N=100$. If it has an expansion in powers of $1/n$,
the 49 rows put its limit at $0.487334852\ldots$, which agrees with
$1/2-1/(8\pi^2)$ and differs from $1/2$ by $0.0127$.
**This is numerical evidence for the ratio in this sector, not a proof.**
[Below](#what-the-rows-say-about-the-limit) we say what it rests on.

The mass must be on shell. In particular,
a finite shift $\delta$ in the second mass correction adds
$(4-4n)\delta/\pi^4$ to $\rho_3$ by
[`mass_mutation`](../matching/Matching.lean). It can spoil a limit
even with exact pole cancellation. No fit or assumed limit enters a row.

Run `bash research/qed/growth/check.sh`. To print the table use
`python3 -B research/qed/growth/ratios.py`. Add `--limits` for the
extrapolation. The separate [audit.py](audit.py) reads only the
[sequence](../matching/sequence.csv) and repeats the calculation with
other series for the constants and a different extrapolation.

## ⟨1⟩1. Enclose the constants

**⟨2⟩1.** Put $a=\arctan(1/5)$. The tangent doubling rule gives
$\tan(2a)=5/12$ and $\tan(4a)=120/119$. Thus
$\tan(4a-\pi/4)=1/239$, with $4a$ in the first quadrant.
Use $\pi=16a-4\arctan(1/239)$. The even and following odd partial sums
of [the alternating series](https://dlmf.nist.gov/4.24#E3) bracket each
arctangent. Use 40 and 14 terms respectively for the lower endpoints.

**⟨2⟩2.** For $\log 2$, use the first 64 terms of
[the odd-power series](https://dlmf.nist.gov/4.6#E4) in $1/3$. The
remaining positive terms decrease by a factor at most $1/9$.
The tail is bounded by $9/(4\cdot129\cdot3^{129})$.

**⟨2⟩3.** Let $t=xyz$ in the unit cube. The integral of $1/(1+t)$
is $3\zeta(3)/4$ by expanding in powers of $-t$. The integrals of
the absolute terms sum to $\sum_{j\ge1}1/j^3<\infty$.
For rapid convergence expand instead in powers of $(1-t)/2$.
The remainder after $m$ terms is $((1-t)/2)^m/(1+t)\le2^{-m}$
by `cube_tail`. Use $m=180$.

**⟨2⟩4.** Write $d_{j,k}$ for the integral of
$(1-x_1\cdots x_k)^j$ over the unit $k$-cube. Then $d_{j,1}=1/(j+1)$.
Integrating the last variable for $k\ge2$ gives

$$
 (j+1)d_{j,k}=\sum_{i=0}^j d_{i,k-1}.
$$

Indeed $[1-(1-x)^{j+1}]/x$ extends to the indicated polynomial sum
even at $x=0$ by `integrate_step`. Two cumulative sums therefore suffice
for all $d_{j,3}$ used in ⟨2⟩3. [checks.py](checks.py) also computes
the first 18 moments by the binomial theorem.

## ⟨1⟩2. Enclose each ratio

**⟨2⟩1.** Round each rational interval from ⟨1⟩1 outward to 40 decimal
places after squaring the positive bounds for $\pi$. Call the intervals
for $\pi^2,\zeta(3),\log 2$ respectively $[a,b],[s,t],[l,u]$.
Divide the four exact coefficients of $D_n$ by $U_0$ **first**, obtaining
$r,z,p,h$ in the order $1,\zeta(3),\pi^2,\pi^2\log 2$.

**⟨2⟩2.** Check $z,p\ge0$ and $h\le0$ on this row. Then

$$
 r+zs+pa+hbu\ \le\ D_n/U_0\ \le\ r+zt+pb+hal .
$$

Check positivity and divide by $b^2$ on the left and $a^2$ on the
right. Similarly bracket the positive $(F/U_0)/\pi^2$. Round outward
again, keeping 24 decimal places. Reject any interval wider than
$2\cdot10^{-24}$.

**⟨2⟩3.** [Bounds.lean](Bounds.lean) proves `product`, `quotient` and
`three` for linearly ordered fields. [ratios.py](ratios.py) emits closed
rational checks for the finite sums, the outward bounds, the signed
normalisation of every coefficient and both pairs of endpoint
inequalities. The Lean kernel checks these by `decide +kernel`. The
analytic identities, convergence and the link from data to generated
statements remain outside the kernel. **QED.**

## What the rows say about the limit

The three-loop statements concern 49 exact rows. They prove nothing about
$n\to\infty$. Conditions under which they would are stated.

### ⟨1⟩3. The two-loop limit

**Claim.** $\rho_2=1-\frac{3}{2(2n-1)}+O(n^{-3})$. In particular $\rho_2\to1$.

**⟨2⟩1.** Put $\xi_j=\mathcal B_{2j}/(2j)$ with Bernoulli numbers $\mathcal B$.
The published [one- and two-loop formulas](../selfdual/README.md) give

$$
 U_0=-\frac{\mathcal B_{2n}}{2n(2n-2)},\qquad
 F=\frac14\Bigl[3\sum_{j=1}^{n-1}\xi_j\xi_{n-j}+(2n-3)\xi_{n-1}\Bigr].
$$

`audit.py` compares both with all 49 stored rows.

**⟨2⟩2.** Use $|\mathcal B_{2j}|=2(2j)!\,\zeta(2j)/(2\pi)^{2j}$. The last term of
$F$ and the two terms of the sum with $j=1$ or $n-1$ contribute
$\bigl[\frac{2n-3}{2n-1}+\frac1{2(2n-1)}\bigr]\zeta(2n-2)/\zeta(2n)$ to $\rho_2$.
The quotient of zeta values is $1+O(4^{-n})$.

**⟨2⟩3.** The terms with $j=2$ and $n-2$ are $O(n^{-3})$ relative to
$U_0$. Any other term is $O(n^{-5})$ uniformly in $j$, and there are fewer
than $n$ of them. Add the contributions. **QED.**

So the two-loop column is a control whose answer is known. This argument
is on paper only and has no Lean proof.

### ⟨1⟩4. Extrapolate in two ways

**⟨2⟩1. Claim.** Put $x_i=n-k+i$ and $w_i=(-1)^{k-i}x_i^k/[i!\,(k-i)!]$ for
$0\le i\le k$. Then $\sum_i w_i x_i^{-j}$ is 1 for $j=0$ and 0 for
$1\le j\le k$. Indeed this is the $k$-th finite difference of the monomial
$x^{k-j}$ divided by $k!$. Hence if

$$
 \rho(x)=\rho_\infty+\sum_{j=1}^k \frac{c_j}{x^j}+r(x),
 \qquad |r(x_i)|\le\eta,
$$

then $|\sum_i w_i\rho(x_i)-\rho_\infty|\le\eta\sum_i|w_i|$.

**⟨2⟩2.** At $n=50$ the combinations are as follows. Every entry has an
exact rational enclosure, from the endpoints in [ratios.csv](ratios.csv)
chosen by the sign of $w_i$ (`weighted`).

| Powers removed | $\rho_2$ combination $-\,1$ | $\rho_3$ combination $-\,[\frac12-\frac1{8\pi^2}]$ |
| ---: | ---: | ---: |
| 0 | $-1.5\cdot10^{-2}$ | $-1.5\cdot10^{-2}$ |
| 2 | $1.1\cdot10^{-6}$ | $1.9\cdot10^{-6}$ |
| 4 | $2.6\cdot10^{-8}$ | $4.3\cdot10^{-8}$ |
| 6 | $5.1\cdot10^{-10}$ | $9.1\cdot10^{-10}$ |
| 8 | $2.3\cdot10^{-11}$ | $4.2\cdot10^{-11}$ |

Each further power up to the eighth reduces both distances by at least a
factor four. Lean replays the last row and its weights with the other
generated statements. These are inequalities between rational
combinations of nine rows. **Lean proves nothing about a limit.**

**⟨2⟩3.** Alternatively pass a rational function of degree $(k,k)$ through
$2k+1$ rows and take its value at infinity (`at_infinity`). This needs no
choice of powers. The remaining distances are

| $k$ | Rows $n$ | $\rho_2$ value $-\,1$ | $\rho_3$ value $-\,[\frac12-\frac1{8\pi^2}]$ |
| ---: | --- | ---: | ---: |
| 4 | 42 to 50 | $4\cdot10^{-13}$ | $1\cdot10^{-12}$ |
| 6 | 38 to 50 | $1\cdot10^{-15}$ | $1\cdot10^{-15}$ |
| 8 | 34 to 50 | $2\cdot10^{-18}$ | $-9\cdot10^{-17}$ |
| 6 | 30 to 42 | $4\cdot10^{-13}$ | $6\cdot10^{-13}$ |
| 6 | 25 to 49, odd | $2\cdot10^{-13}$ | $3\cdot10^{-13}$ |
| 8 | 18 to 50, even | $6\cdot10^{-14}$ | $1\cdot10^{-13}$ |

The distances at three loops have the size of those at two loops, where
the limit is known. Higher degrees fluctuate around $10^{-15}$.
We take $10^{-12}$ as a cautious scale for the numerical uncertainty.
It is an estimate from the spread, not an error bound.

**⟨2⟩4. How distinctive is the closed form?** We recognised it from its
decimal value, so it was no blind prediction. Among the 19 million sums of
a fraction in $[-1,2]$ and a fraction in $[-2,2]$ times $1/\pi^2$, both with
denominators up to 64, it is the only one within $10^{-11}$ of the
extrapolated number. About $10^{-4}$ would be expected by chance. Replacing
$1/\pi^2$ by $1/\pi^4$, $\pi^2$, $\zeta(3)$, $\log2$, $\zeta(3)/\pi^2$,
$\zeta(3)/\pi^4$ or $\log2/\pi^2$ gives no candidate. This was a manual search.

**⟨2⟩5. What is assumed.** Reading these numbers as a limit requires an
expansion in powers of $1/n$ with a small remainder. At two loops ⟨1⟩3
supplies the first terms. At three loops we have not proved one. A
contribution such as $1/\log n$ beyond these orders is not excluded.

**⟨2⟩6. Which errors this excludes.** A wrong finite shift $\delta$ in the
second mass coefficient would add $(4-4n)\delta/\pi^4$. The checks confirm
that $\delta=10^{-9}$, or a relative error of $10^{-12}$ in a single late
$X_r$ or $R_0$, spoils the last row of ⟨2⟩2 visibly. The second method notices
$\delta=10^{-14}$. An error in $D_n$ proportional to $U_0$ at every order
would move the limit without spoiling the convergence. Beyond 22 photons
the [adjacent part](../adjacent/README.md#a-second-calculation-of-the-rational-part)
of $R_0$ has no second integration that could reveal one.

**⟨2⟩7. What this says about the prediction.** Dunne and Schubert
[conjecture](https://arxiv.org/pdf/hep-th/0409021#page=7) the limit
$(\alpha\pi)^{l-1}/(l-1)!$ of $c^{(l)}(n)/c^{(1)}(n)$ in the self-dual case, their
Eq. (6.1). They assume that a dispersion relation tested at two loops
and an exponentiated weak-field formula hold at every loop order. For
$l=3$ this gives $(\alpha\pi)^2/2$, which they expect of the quenched
on-shell coefficients. We read this as the same
sector, and the normalisation agrees with theirs through two loops.
The rows do not extrapolate to that value. We regard the
question as open until the three-loop coefficients are confirmed
elsewhere or the large-order behaviour is derived. Additional electron
loops and reducible contributions do not enter our ratio. **QED** for
⟨2⟩1 and the finite tables.

### ⟨1⟩5. A possible origin of the extra term

**This is a heuristic, not a derivation from the three-loop integral.**
Suppose the large-order behaviour comes from long electron
loops, with period near $i\pi/f$ in proper time. Assume that at this length
the remaining effect of the photons beyond the exponent $\alpha\pi$ is the
static moment of the electron, $a=\alpha/2\pi+O(\alpha^2)$.
Then $\rho_3\to\frac12-\frac1{8\pi^2}$, and $\rho_2\to1$ is unchanged.

**⟨2⟩1.** Let $S=\frac12 e\sigma F$ and add the Pauli term $\kappa S$ to the
mass. Since $(m+\kappa S)^2=m^2+2m\kappa S+\kappa^2S^2$ multiplies the
field-dependent spin term, the moment is $a=2m\kappa$.

**⟨2⟩2.** In a self-dual field $S$ vanishes on one chirality and has
eigenvalues $\pm2f$ on the other. The Dirac operator exchanges them, so its
determinant is that of $-D^2+S+m(m+\kappa S)$ on the second chirality, up to
a constant. Only **one** factor of the mass is shifted, and the spin term
becomes $(1+a/2)S$ (`pauli`). The loop is thus proportional to

$$
 \int_0^\infty\frac{dT}{T^3}\,e^{-m^2T}\,
 \frac{(fT)^2\cosh[(2+a)fT]}{\sinh^2 fT} .
$$

At $a=0$ this is the usual spinor loop for $n\ge2$. The test compares it with
all 49 values of $U_0$.

**⟨2⟩3.** At large $n$ the coefficient of $f^{2n}$ is governed by the double
poles at $fT=\pm i\pi$. Their strength changes by
$\cosh[(2+a)i\pi]/\cosh(2i\pi)=\cos\pi a$. The derivative at the pole is
suppressed by $1/n$. There is no term linear in $a$, so $\rho_2$ keeps
its limit and the second-order part of $a$ does not enter here.
At second order, $-\pi^2a^2/2=-\alpha^2/8$. Divide by $(\alpha\pi)^2$
(`moment_shift`). Adding the square of the exponent, $(\alpha\pi)^2/2$,
gives the stated value.

`test_pauli` expands the integrand exactly and recovers $-\pi^2/2$ for the
coefficient of $a^2$ by the same removal of powers. In a purely electric
field the corresponding factor is the [known $\cos(\pi g/2)$](https://arxiv.org/abs/1805.03622)
of Schwinger's formula. It has the same second-order term. In
[Bounds.lean](Bounds.lean) `pauli` and `moment_shift` check the algebra of
⟨2⟩2 and ⟨2⟩3 only. The physical assumptions are outside any proof.

If this picture is right, a proof would need the large-order behaviour of
the integrals themselves. We have not searched the literature
systematically for this correction.
