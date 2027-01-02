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
of a dispersion argument. Through 100 photons the two-loop ratio behaves
as predicted. The three-loop ratio increases at every order and reaches
$0.47197$ at $N=100$, but a smooth extrapolation leads to
$1/2-1/(8\pi^2)=0.48733\ldots$ and **not to $1/2$**. [Below](#what-the-rows-say-about-the-limit)
we say what this rests on, and give a heuristic reason.

The mass must be on shell. In particular,
a finite shift $\delta$ in the second mass correction adds
$(4-4n)\delta/\pi^4$ to $\rho_3$ by
[`mass_mutation`](../matching/Matching.lean). It can spoil a limit
even with exact pole cancellation. No fit or assumed limit enters a row.

Run `bash research/qed/growth/check.sh`. To print the table use
`python3 -B research/qed/growth/ratios.py`. Add `--limits` for the
extrapolation.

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

These statements concern 49 exact rows. They prove nothing about
$n\to\infty$. Conditions under which they would are stated.

### ⟨1⟩3. Remove powers of $1/n$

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

Each further power reduces both distances by at least a factor four.
The number $1/2$ is $0.0127$ away. Lean replays the last row
and its weights with the other generated statements.

**⟨2⟩3. What is assumed.** Reading the last row as a limit requires an
expansion in powers of $1/n$ with a small remainder. We have not proved
one. A contribution such as $1/\log n$ beyond these orders is not excluded.
We recognised the closed form from its decimal value. It was no blind
prediction. **QED** for ⟨2⟩1 and the finite table.

**⟨2⟩4. Which errors this excludes.** A wrong finite shift $\delta$ in the
second mass coefficient would add $(4-4n)\delta/\pi^4$. The checks confirm
that $\delta=10^{-9}$, or a relative error of $10^{-12}$ in a single late
$X_r$, spoils the last row visibly. An error in $D_n$ proportional to
$U_0$ at every order would move the limit without spoiling the convergence.

### ⟨1⟩4. A possible origin of the extra term

**Hypotheses.** Suppose the large-order behaviour comes from long electron
loops, with period near $i\pi/f$ in proper time. Assume that at this length
the remaining effect of the photons beyond the exponent $\alpha\pi$ is the
static moment of the electron, $a=\alpha/2\pi+O(\alpha^2)$.
This is a heuristic hypothesis, not something derived from the three-loop
integral.

**Claim.** Then $\rho_3\to\frac12-\frac1{8\pi^2}$, and $\rho_2\to1$ is
unchanged.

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
gives the claim. **QED.**

`test_pauli` expands the integrand exactly and recovers $-\pi^2/2$ for the
coefficient of $a^2$ by the same removal of powers. In a purely electric
field the corresponding factor is the [known $\cos(\pi g/2)$](https://arxiv.org/abs/1805.03622)
of Schwinger's formula. It has the same second-order term.
Together the two parts suggest the limit
$c_n^{(3)}/c_n^{(1)}\to(\alpha\pi)^2/2-\alpha^2/8$ for this sector.
A proof would need the large-order behaviour of the integrals themselves.
We have not searched the literature systematically for this correction.
