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
of a dispersion argument. The mass must be on shell. In particular,
a finite shift $\delta$ in the second mass correction adds
$(4-4n)\delta/\pi^4$ to $\rho_3$ by
[`mass_mutation`](../matching/Matching.lean). It can spoil a limit
even with exact pole cancellation. No fit or assumed limit enters a row.

Run `bash research/qed/growth/check.sh`. To print the table use
`python3 -B research/qed/growth/ratios.py`. Only rows with all four
three-loop coefficients enter this calculation.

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
