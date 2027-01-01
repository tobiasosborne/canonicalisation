# Two-loop spinor Euler–Heisenberg coefficients

This directory computes the local 1PI weak-field series from a single
massive electron loop with one exchanged photon. All fields are constant.
The regulator is $d=4-2\epsilon$ with four physical external dimensions
and $\operatorname{tr}1=4$. The renormalized parameters are the pole mass
and the Thomson charge. The calculation drops the vacuum and Maxwell terms.

Run [check.sh](check.sh) from any directory. The Python part needs only
the standard library. Run `python3 -B sunset.py 3 --depth 1` here for
six photons. [sunset.py](sunset.py) is the producer and [checks.py](checks.py)
holds the comparison values. [oracle.py](oracle.py) independently evaluates
the raw propagator factors by Clifford multiplication and interpolation.
For [100 photons in equal fields](#equal-fields-through-100-photons),
run `python3 -B diagonal.py 50`.

## Interface for mass insertions

For Euclidean planes $F_{12}=B,F_{34}=C$, set
$x=(eB/m^2)^2, y=(eC/m^2)^2, a=\alpha/\pi$ and
$R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon)$.
Multiply every returned loop-$L$ coefficient by
$-m^4 a^{L-1}R^L/(8\pi^2)$.
At fixed $eF$ and scales, $m\partial_m$ multiplies the bare coefficient of
degree $n$ including its prefactor by $4-4n-2L\epsilon$.
The API uses exact fractions and tuples in **increasing** powers of
$\epsilon$, with inclusive bounds.

| Function | Term | Powers |
| --- | --- | --- |
| `one(i,j,k)` | one-loop $x^i y^j$ | 0 to k |
| `bare(i,j,k)` | sunset | −1 to k |
| `insertion(i,j,k)` | one-loop on-shell mass insertion | −1 to k |
| `total(i,j,k)` | their sum, with a pole check | −1 to k |
| `self_dual(n,k)` | pair of one-loop and bare sunset coefficients of $z^n$, $z=4x=4y$ | 0 to k+1, −1 to k |

For a range of equal-field degrees use `diagonal.batch(N)[n]` for these
two triples and the finite renormalized coefficient, with $2\le n\le N$.
For example, `self_dual(n,1)` gives the following triples.

| n | One loop | Bare two loops |
| --- | --- | --- |
| 2 | 1/240, 1/240, 0 | −1/80, −3/320, 671/25920 |
| 3 | −1/1008, −11/6048, −1/1008 | 1/168, 263/20160, 827/115200 |

For a general field the finite answers for $(x^2,xy,y^2)$ are
$(-1/45,1/9,-1/45)$ at one loop and $(-8/81,199/324,-8/81)$ at two.
They agree with [Körs and Schmidt, eq. (58)](https://arxiv.org/pdf/hep-th/9803144#page=12).
The self-dual comparison uses [Dunne and Schubert, eq. (1.5)](https://arxiv.org/pdf/hep-th/0205004).

## Claim and assumptions

**Claim.** With $\widetilde F^{\mu\nu}=\tfrac12\varepsilon^{\mu\nu\rho\sigma}
F_{\rho\sigma}$ in Minkowski signature, the quartic Lagrangian in this sector is

$$
\boxed{\displaystyle
\mathcal L_4=\frac{\alpha^2}{90m^4}
 \left[\left(1+\frac{40}9a\right)(F_{\mu\nu}F^{\mu\nu})^2
 +\frac74\left(1+\frac{1315}{252}a\right)
 (F_{\mu\nu}\widetilde F^{\mu\nu})^2\right]+O(a^2\alpha^2).}
$$

The method also gives a finite rational expression in $\epsilon$ at
**every** degree $n=i+j\ge2$ in $x,y$, once the common factors above are
removed. Weak-field series are formal. No convergence in field strength
or claim about an absorptive part is required.

**Analytic assumptions.** Use ordinary massive spinor QED, the Euclidean
continuation of its perturbative background effective action and the
proper-time representation of the inverse and log determinant. Continue
Gaussian and beta integrals dimensionally, including the $d-4$ spectator
directions. Use a translation-invariant regulator with a cyclic trace,
the vector Ward identity and consistent contact terms. Define the local
coefficients by weak-field expansion at fixed order and analytic
continuation of the resulting integrals. These inputs, and the identification
of the pole of the two-point function with the physical mass, are the
physics boundary of the proof. [Sunset.lean](Sunset.lean) handles rational
algebra and the conditional passage from moments to answers.

## Derivation

### ⟨1⟩1. Fix the two projections and the graph

**⟨2⟩1.** A real Euclidean antisymmetric four-by-four matrix admits two
orthogonal skew blocks. Reflections, parity and interchange of the blocks
leave a symmetric polynomial in $x,y$. Continuing $C$ to an imaginary
electric field gives

$$
 X=e^2 F_{\mu\nu}F^{\mu\nu}/m^4=2(x+y),\qquad
 Y^2=(e^2 F_{\mu\nu}\widetilde F^{\mu\nu}/m^4)^2=-16xy .
$$

Thus $(x^2+y^2,xy)$ spans the two required projections. A single magnetic
field sees only the first. The Euclidean self-dual slice has $y=x$ and
$z=X=4x$. Both specializations are taken **after** forming the two
coefficients.

**⟨2⟩2.** Use $\{\gamma_\mu,\gamma_\nu\}=2\delta_{\mu\nu}$,
$D_\mu=\partial_\mu+ie A_\mu$, $K=m+\gamma\cdot D$, $S=K^{-1}$.
Our continued Lagrangian is minus the Euclidean effective action per
volume. Hence the electron determinant contributes $+\operatorname{Tr}\log K$.
The quadratic term of $\operatorname{Tr}\log(1+ieS\gamma\cdot A_{\rm q})$
has two factors of $i$ and a Taylor factor $-1/2$. Contract the two
quantum photons. Write $\int_\ell=\int d^d\ell/(2\pi)^d$ and attach
$\mu^{2\epsilon}$ to each loop to keep a four-dimensional density.
The two constant-field phases in $S(X_1,X_2)S(X_2,X_1)$ cancel, so the
translation-invariant Fourier parts give in Feynman gauge

$$
 {\cal L}_{2,\rm bare} =
 \frac{e^2\mu^{4\epsilon}}2
 \int_\ell\int_q
 \frac{\operatorname{tr}[\gamma_\mu S(\ell)\gamma_\mu S(q)]}
 {(\ell-q)^2}.
 \tag{1}
$$

This is the graph of [Dunne and Schubert, eq. (4.10)](https://arxiv.org/pdf/hep-th/0205004#page=13).
A product of two first variations would have two electron loops and a
photon bridge. The restriction to a single 1PI loop excludes that graph.
See [Edwards, Huet and Schubert](https://arxiv.org/abs/1807.10697) for
its role in the connected amplitudes.

**⟨2⟩3.** A longitudinal photon insertion at one vertex replaces it,
up to a scalar, by $[K,\chi]$ for a plane wave $\chi$. The other vertex
$V$ is a multiplication operator commuting with $\chi$. The two terms
of $\operatorname{Tr}(S[K,\chi]SV)$ reduce to
$\operatorname{Tr}(\chi SV)-\operatorname{Tr}(S\chi V)=0$ by cyclicity
and both inverse identities (`internal_ward`). Thus the longitudinal
propagator drops out before integration. Cyclicity here applies to the
full regulated trace including the two contact terms, without assigning
separate finite values to unregulated divergent integrals.

### ⟨1⟩2. Obtain the determinant and propagator from the same heat kernel

**⟨2⟩1.** Label the two planes by $b=eB,eC$, with generators
$K_b=i\gamma_1\gamma_2,i\gamma_3\gamma_4$, respectively. These commute
and square to one. Write $H(t)=t\coth t=\sum_{l\ge0} h_l t^{2l}$ and
$D(t)=H(t)-t H'(t)=H(t)^2-t^2$. The symbol $D(t)$ denotes a scalar.
The kernel of $\exp(s(\gamma\cdot D)^2)$ at separation $r$, up to the
parallel transporter, is

$$
 (4\pi s)^{-d/2} e^{-r_\perp^2/(4s)}
 \prod_b \frac{bs}{\sinh(bs)}
 \exp\left(-\frac{H(bs)r_b^2}{4s}\right)
 \exp(bs K_b).
 \tag{2}
$$

Here $\perp$ denotes spectators. Indeed $(\gamma\cdot D)^2=D_\mu D_\mu+
\sum_b b K_b$. In radial gauge about the source,
$A_\mu=-F_{\mu\nu}r_\nu/2$. The rotation term annihilates each radial
Gaussian. For a block $N(s)e^{-\lambda(s)r_b^2/4}$, the remaining heat
equation gives $\lambda'=b^2-\lambda^2$ and $N'/N=-\lambda$.
The short-time free kernel fixes $\lambda=b\coth(bs)$ and
$N=b/(4\pi\sinh(bs))$. This proves (2) with the spectator free kernel.

**⟨2⟩2.** Pairing the opposite Dirac eigenvalues gives the log
determinant as half the log of $m^2-(\gamma\cdot D)^2$. Take the
coincident spin trace of (2) and integrate $-e^{-m^2s}ds/(2s)$.
The result is $-2\mu^{2\epsilon}(4\pi)^{-d/2}$ times
$\int_0^\infty ds\,s^{-1-d/2} e^{-m^2s} \prod_b H(bs)$.
Let $p=2n-2$, $h=h_i h_j$ and $(a)_r=\prod_{l=0}^{r-1}(a+l)$.
Removing the common one-loop factor, the coefficient is

$$
 L_{ij}=h\,\frac{\Gamma(p+\epsilon)}{\Gamma(1+\epsilon)}
       =h(1+\epsilon)_{p-1}. \tag{3}
$$

The division $H(t)(\sinh t/t)=\cosh t$ fixes $h_0=1$ and
$h_l=1/(2l)!-\sum_{s<l}h_s/(2l-2s+1)!$. In particular
$h_1=1/3,\ h_2=-1/45,\ h_3=2/945$ (`coth_coefficients`).

**⟨2⟩3.** Fourier transformation of (2) in each block supplies
$\exp(-A_b(s)\ell_b^2)$ with $A_b(s)=\tanh(bs)/b=s/H(bs)$ and
a factor $1/\cosh(bs)$ multiplying the spin exponential. Put
$t_b(s)=\tanh(bs)$. Apply $m-\gamma\cdot D$ to obtain

$$
 S(\ell)=\int_0^\infty ds\,e^{-s(m^2+\ell_\perp^2)-\sum_b A_b(s)\ell_b^2}
 \left[(m-i\gamma\cdot\ell_\perp)\prod_b(1+K_b t_b(s))
 -i\sum_b(\gamma\cdot\ell_b)(1-t_b(s)^2)
 \prod_{c\ne b}(1+K_c t_c(s))\right]. \tag{4}
$$

For the vector term, $D_\mu$ on the Fourier kernel gives
$i\ell_\mu+(e/2)F_{\mu\nu}\partial_{\ell_\nu}$.
Thus $-\gamma\cdot D$ in plane $b$ contributes
$-i(\gamma\cdot\ell_b)(1-K_b t_b(s))$. Its product with the plane spin
factor gives the displayed $1-t_b^2$. The zero-field limit of (4) is
$(m-i\gamma\cdot\ell)/(m^2+\ell^2)$.

### ⟨1⟩3. Perform the two Gaussian integrals

**⟨2⟩1.** From here use mass units for momenta, inverse mass squared for
proper times, and write $b=\sqrt{x},\sqrt y$ in those units. Give the
two lines in (4) times $s,t$ and exponentiate the photon denominator
with $\lambda$. In a plane $b$ the quadratic form on a pair of components
has diagonal entries $A_b(s)+\lambda,A_b(t)+\lambda$ and off-diagonal
entry $-\lambda$. Its determinant and the covariance per component are

$$
 \Delta_b=A_b(s)A_b(t)+\lambda(A_b(s)+A_b(t)),\qquad
 \langle\ell_\nu q_\nu\rangle=\lambda/(2\Delta_b).
$$

For spectators replace $A_b(s)$ by $s$ and write
$\Delta_0=st+\lambda(s+t)$. The Gaussian measure yields
$(4\pi)^{-d}\Delta_0^{-d/2}\prod_b(\Delta_0/\Delta_b)$.

**⟨2⟩2.** Put $s=Tu,\ t=Tv,\ v=1-u,\ k=uv$ and
$\lambda=Tk\,w/(1-w)$, with $0<u,w<1$. Then
$\Delta_0=T^2k/(1-w)$, $\lambda/\Delta_0=w/T$ and the measure is

$$
 ds\,dt\,d\lambda\,\Delta_0^{-d/2}
 = dT\,du\,dw\,T^{2-d} k^{-1+\epsilon}(1-w)^{-\epsilon}.
 \tag{5}
$$

In a plane put $q_b=bT$ (a scalar), $H_u=H(uq_b), H_v=H(vq_b)$ and
$J=1+w(vH_u+uH_v-1)$. The factors needed below are

$$
 P=\frac{H_uH_v}{J},\qquad
 Q=\frac{kq_b^2}{J},\qquad
 U=\frac{D(uq_b)D(vq_b)}{J^2}. \tag{6}
$$

Indeed $P=\Delta_0/\Delta_b$, $Q=P t_b(s)t_b(t)$ and
$U=P^2(1-t_b(s)^2)(1-t_b(t)^2)$. The second power of $P$ in $U$
comes from the covariance. The Lean field `Plane.r` and the last
output of `plane` denote $U$.

**⟨2⟩3.** A product $G$ of $r$ distinct gamma matrices satisfies
$\sum_\mu \gamma_\mu G\gamma_\mu=(-1)^r(d-2r)G$ by commuting the
last gamma through the blade, with $r$ coincident directions. Mixed
blades vanish in the scalar trace. The two vector factors supply
$(-i)^2$, reversing the odd-rank sign. A mass pair with zero, one or
two matching spin factors therefore has weights $d,d-4,d-8$. A
spectator vector pair has weights $d-2,d-6,d-10$ and multiplicity
$d-4$. In an active plane the vector allows only the other spin factor
and has multiplicity two. Use (6), and abbreviate $PP=P_x P_y$,
$PQ=P_xQ_y+Q_xP_y$, $QQ=Q_xQ_y$, $UP=U_xP_y+P_xU_y$ and
$UQ=U_xQ_y+Q_xU_y$. Dividing the spin trace by four gives, including
the determinant ratios, $M+(w/T)V$ where

$$
 \begin{aligned}
 M&=d\,PP+(d-4)PQ+(d-8)QQ,\\
 V&=\tfrac{d-4}{2}\big[(d-2)PP+(d-6)PQ+(d-10)QQ\big]
       +(d-2)UP+(d-6)UQ .
 \end{aligned} \tag{7}
$$

By (1) the prefactor before the dimensionless integration is
$+2e^2m^4(4\pi)^{-4}(4\pi\mu^2/m^2)^{2\epsilon}$.
Division by the common two-loop factor gives
$-1/(4\Gamma(1+\epsilon)^2)$.


### ⟨1⟩4. Reduce every field order to rational moments

**⟨2⟩1.** Treat the two arguments $q_b^2$ in (6) as independent variables.
At orders $i,j$, (7) supplies $x^i y^j T^{2n}$. Define

$$
 f_{ij}(k,w,\epsilon)=[q_x^{2i}q_y^{2j}]((p+2\epsilon)M+wV).
$$

All its coefficients are rational. To see the degree bounds, let
$S_l=u^l+v^l$. Since $u,v$ solve $X^2-X+k=0$, one has
$S_0=2$, $S_1=1$ and $S_{l+2}=S_{l+1}-k S_l$ (`powerSum_spec`).
The order-$l$ coefficient of $J$ for $l>0$ is $wk\,h_l S_{2l-1}$.
Pairing the two orders $b<l-b$ in $H_uH_v$ contributes
$h_b h_{l-b} k^{2b} S_{2l-4b}$. For $2b=l$ use $h_b^2k^{2b}$ once.
Replace $h_l$ by $(1-2l)h_l$ for $D$. Thus each order has degree at
most $l$ in $k$. Dividing a numerator $A$ by $J$ means solving
$B_l=A_l-\sum_{b=1}^l J_b B_{l-b}$, twice for $U$. The recurrence is
triangular and unique by induction on $l$ (`quotient_solves`,
`quotient_unique`, over rational coefficients). It preserves the
degree bound and gives $w$ degree at most $l$. Therefore $f_{ij}$
has degrees at most $(n,n+1,2)$ in $(k,w,\epsilon)$. All lower orders
in each plane can be cached and reused. Exchange of the planes preserves
(7) (`exchange`).

**⟨2⟩2.** Integrate $T$ in (5) with $e^{-T}$. The two terms give
$\Gamma(p+1+2\epsilon)$ and $\Gamma(p+2\epsilon)$, respectively.
This explains the relative $p+2\epsilon$ in $f_{ij}$. For the remaining
variables, $(k^r,w^l)$ contributes
$\mathrm B(r+\epsilon,r+\epsilon)\mathrm B(l+1,1-\epsilon)$.
The fixed-order integral converges for $0<\Re\epsilon<1$ since $p\ge2$.
The two $u$ endpoints are ultraviolet regions where one electron time
and the photon time shrink together. The soft-photon endpoint $w=1$
is integrable there. After removing the gamma factors, the exact bare
coefficient is

$$
 \boxed{B_{ij}=-\frac14(1+2\epsilon)_{p-1}
 \sum_{r,l}[k^r w^l]f_{ij}\; A_r W_l,}
 \tag{8}
$$

$$
 A_0=\frac2\epsilon,\qquad
 A_r=\frac{(1+\epsilon)_{r-1}^2}{(1+2\epsilon)_{2r-1}}\quad(r\ge1),
 \qquad W_l=\frac{l!}{(1-\epsilon)_{l+1}} .
$$

Indeed $A_r=\mathrm B(r+\epsilon,r+\epsilon)
\Gamma(1+2\epsilon)/\Gamma(1+\epsilon)^2$. All gamma functions have
cancelled. At any finite requested depth the remaining unit-denominator
divisions can be made by the recurrence of ⟨2⟩1 after dividing by the
constant term. Multiply by $\epsilon$ first, then retain one extra
Taylor order. In Lean `Jet` stores orders $0,1,2$ of the shifted series,
so its three components return orders $-1,0,1$ of (8).
`Jet.ratio_correct` and `Jet.ratio_unique` check the division rule.
`Moments p` assumes linearity and this monomial integral, including the
factor $\epsilon(1+2\epsilon)_{p-1}$. The proof `row_correct`,
`integrate_correct`, `bare_correct` extends it to a whole table by
induction on its Horner representation.

**⟨2⟩3.** Only $A_0$ can generate a pole. At $k=0$, the plane
coefficients of $(P,Q,U)$ become $(h_i,0,(1-2i)h_i)$, as $J=1$
and one of $u,v$ vanishes. Thus (7) gives

$$
 M_0=d h,\qquad V_0=(d-2)(-p-\epsilon)h .
$$

Here subscripts 0 mean evaluation at $k=0$. Since $W_0(0)=1$ and
$W_1(0)=1/2$, the residue of (8) is
$-\tfrac12(p-1)!(4p-p)h=-\tfrac32p!h$.
`endpoint_kernel` proves the full $\epsilon$ identity and
`positive_integral` proves that every remaining row has zero residue.

### ⟨1⟩5. Fix the finite subtraction from the pole mass

**⟨2⟩1.** Take $m_0=m(1+a z_1+a^2 z_2+\cdots)$ and write the
Minkowski inverse electron propagator as $\not p_{\rm ext}-m_0-\Sigma$.
At one loop, factor out $e^2\mu^{2\epsilon}$ in the self-energy and
combine the denominators with electron weight $t$ and photon weight
$1-t$. On shell the shift $q\mapsto q+t p_{\rm ext}$ gives the
denominator $(q^2-t^2m^2+i0)^2$. The scalar loop integral after Wick
rotation contributes $(4\pi)^{-d/2}\Gamma(\epsilon)(t^2m^2)^{-\epsilon}$.
The numerator $\gamma_\mu(\not p_{\rm ext}-\not q_{\rm old}+m)\gamma^\mu$
on the spinor, dropping odd shifted momentum, is
$m[d+(2-d)(1-t)]=m[2+(d-2)t]$. Consequently

$$
 \frac{\Sigma_{\rm OS}}{m} =
 \frac{a R}{4\epsilon}
 \int_0^1dt\, t^{-2\epsilon}[2+(d-2)t]
 =\frac{aR}{4\epsilon}\left(\frac2{1-2\epsilon}+1\right).
$$

The longitudinal numerator has $\not q$ on both sides of the
intermediate propagator. Replace each by the difference of the two
free inverse propagators. The external inverse annihilates the spinors,
leaving the intermediate inverse, which on shell projects to an odd
term in $q$ over $(q^2)^2$. Its regulated integral vanishes.

**⟨2⟩2.** Setting the inverse propagator to zero therefore gives

$$
 \frac{z_1}{R}=-\frac{3-2\epsilon}{4\epsilon(1-2\epsilon)}
 =-\frac{3}{4\epsilon}-1-2\epsilon+O(\epsilon^2). \tag{9}
$$

See `self_energy`, `z1_series` and the independent convention check in
[Melnikov and van Ritbergen, eqs. (62)–(63)](https://arxiv.org/pdf/hep-ph/0005131#page=17).
The vector Ward identity identifies the vertex and electron wave-function
constants. Factoring the common electron constant out of $K$ changes
only a field-independent determinant. In the background coupling the
charge and photon wave-function constants cancel, so $eF$ is held fixed.
The Thomson condition removes the remaining local Maxwell term.
The exchange charge in (1) first needs a higher-order conversion beyond
this calculation. No independent quartic counterterm occurs in QED.

**⟨2⟩3.** Apply $z_1 m\partial_m$ to the one-loop coefficient **including**
its prefactor. The derivative gives $-2(p+\epsilon)$ at fixed $eF$.
By (3) and (9) the insertion with the two-loop prefactor removed is

$$
 C_{ij}=\frac{3-2\epsilon}{2\epsilon(1-2\epsilon)}
 (1+\epsilon)_p h . \tag{10}
$$

Its residue $+\tfrac32p!h$ cancels ⟨1⟩4.3 for every $i,j$.
Hence the finite limit is independent of $\mu$ and of the common
first-order expansion of $R^2$. The proof `mass_derivative` checks
the product through the order needed by a further simple pole.
`all_orders_pole` handles any remainder $k$ times a polynomial of
degree at most two in $\epsilon$. The endpoint split in ⟨1⟩4 ensures
this hypothesis. A finite shift $\delta$ in $z_1/R$ would change
the result by $-2p\delta L_{ij}(0)$ with the very same pole.
This is why the on-shell input is essential, as also illustrated in
[Dunne and Schubert's large-order analysis](https://arxiv.org/abs/hep-th/9907190).

### ⟨1⟩6. Evaluate both quartic coefficients

**⟨2⟩1.** Here $p=2$. For hand recomputation the following table
gives the rows of $45 f_{20}$ and $9 f_{11}$, each row a polynomial
in $w$. Only the endpoint needs its first $\epsilon$ correction for
the finite answer. The complete rows including all $\epsilon^2$
terms appear as `pure4` and `mixed4` in [Sunset.lean](Sunset.lean).
`pure4_kernel` and `mixed4_kernel` prove those rows identically from
the plane formulas for symbolic $k,w,\epsilon$.

| Power of $k$ | $45 f_{20}$ | $9 f_{11}$ |
| --- | --- | --- |
| 0 | $-8+4w+\epsilon(-4-2w)+O(\epsilon^2)$ | $8-4w+\epsilon(4+2w)+O(\epsilon^2)$ |
| 1 at $\epsilon=0$ | $32-48w+16w^2$ | $-32+12w-4w^2$ |
| 2 at $\epsilon=0$ | $24+84w+32w^2+40w^3$ | $-40-8w+40w^2+8w^3$ |

For example, the pure endpoint after $w$ integration uses
$W_0=1+\epsilon+\cdots$, $W_1=1/2+3\epsilon/4+\cdots$.
It gives $-6-10\epsilon+\cdots$ before the factor
$-(1+2\epsilon)2/(4\cdot45\epsilon)$. At $r=1,2$ use $A_1(0)=1$,
$A_2(0)=1/6$ and $W_l(0)=1/(l+1)$. Applying (8) and (10) gives

| Contribution | $x^2$ or $y^2$ | $xy$ |
| --- | ---: | ---: |
| One loop | $-(1+\epsilon)/45$ | $(1+\epsilon)/9$ |
| Bare pole residue | $1/15$ | $-1/3$ |
| Bare finite, $r=0$ | $11/45$ | $-11/9$ |
| Bare finite, $r=1$ | $-2/27$ | $41/54$ |
| Bare finite, $r=2$ | $-13/162$ | $43/324$ |
| Bare finite sum | $73/810$ | $-107/324$ |
| Insertion pole residue | $-1/15$ | $1/3$ |
| Insertion finite | $-17/90$ | $17/18$ |
| **Renormalized finite** | **$-8/81$** | **$199/324$** |

The insertion's finite part is $(4+3/2+3)h$. The summands come
respectively from the finite mass, the $-2\epsilon$ derivative correction
and the $O(\epsilon)$ term of (3). The table and one more order are
checked by `four_photon_sunset` and `four_photon_renormalized`.

**⟨2⟩2.** By ⟨1⟩1, for any coefficients $A,B$,

$$
 A(x^2+y^2)+Bxy=\frac A4 X^2+\frac{2A-B}{16}Y^2 .
$$

Taking ratios to the one-loop row gives $\rho_X=40/9$ and
$\rho_Y=1315/252$. Thus $\rho_Y-\rho_X=65/84$ and the self-dual
ratio $(7\rho_Y-4\rho_X)/3=25/4$ (`project`, `wilson_shifts`).
Restoring $e^2=4\pi\alpha$ and the common factors proves the claimed
Lagrangian. For example $-m^4 X^2(-1/45)/(8\pi^2\cdot4)$ gives the
first coefficient $\alpha^2/(90m^4)$.

**⟨2⟩3.** To get the labelled vertex use
$f_i^{\mu\nu}=k_i^\mu e_i^\nu-k_i^\nu e_i^\mu$ for each photon and
take the coefficient of $\lambda_1\cdots\lambda_4$ at
$F=\sum_i\lambda_i f_i$. Each squared invariant $b(F,F)^2$ gives
$8\sum b(f_i,f_j)b(f_l,f_s)$ over the three unordered pair partitions.
There are two orders within each pair and two orders of the pairs.
Here $b$ is contraction, with one dual in the second channel.
Replacing any $e_i$ by $k_i$ annihilates the corresponding $f_i$ and
all three products (`field_longitudinal`, `external_ward`). The common
Fourier and vertex phases do not affect this identity. **QED.**


## Independent checks and proof boundary

**⟨1⟩1. Bare integrand.** [oracle.py](oracle.py) takes the same
regulated propagator (4) and evaluates the numerator without the
grade formula (7). It expands $\tanh$ by the differential equation
$t'=1-t^2$ and inverts the raw Gaussian determinant. For each contracted
axis and spin subset, it anticommutes a word of gamma matrices and keeps
its scalar part. Off-diagonal spin subsets give zero by the trace.
After stripping the common scalar measure, dependence on $d$ is at
most quadratic by the two summed indices, so $d=4,6,8$ determine the
three coefficients. The oracle uses the normalized trace at each $d$.
By the bounds of ⟨1⟩4, interpolation at $n+1$ distinct $k$ nodes and
$n+2$ distinct $w$ nodes determines the two angular polynomials. It
integrates the Lagrange basis by logarithmic derivatives of the original
gamma functions. In detail, for $t=p+1,p$ multiply $A_r W_l$ by
$(1+2\epsilon)_{t-1}$. With $H_m^{(b)}=\sum_{i=1}^m i^{-b}$ its leading
coefficient is $(t-1)!/(l+1)$ times $2$ for the pole or
$(r-1)!^2/(2r-1)!$ for regular rows. The log derivative after stripping
that power is $2H_{t-1}^{(1)}+H_{l+1}^{(1)}$ plus
$2H_{r-1}^{(1)}-2H_{2r-1}^{(1)}$ when $r>0$. Only the pole needs the
second log derivative $-4H_{t-1}^{(2)}+H_{l+1}^{(2)}$. This verifies
orders $-1,0,1$ at $n=2,3$ on $(x,y)$ rays $(1,0),(1,4),(1,1)$.
For example the unequal ray at $n=2$ gives $(-1/5,19/90,6337/3240)$.
The two implementations share the starting field theory and the choice
of Schwinger variables. Neither calls the other.

**⟨1⟩2. External comparisons.** [checks.py](checks.py) performs the
following comparisons after computing the coefficients.

* [Körs and Schmidt, eq. (58)](https://arxiv.org/pdf/hep-th/9803144#page=12)
  gives the seven independent general-field numbers through $n=4$.
  For their positive magnitudes $c_{nr}$ multiplying powers of the
  two physical invariants, the conversion is
  $(-1)^{n+1}2^{3-2n}\sum_r c_{nr}(x+y)^{n-2r}(-xy)^r$.
  This check uses their final expansion. The derivation above is
  independent of their worldline subtraction formula.
* [Ajjath, Chaubey and Shao, eqs. (2.4), (2.22)–(2.23)](https://arxiv.org/pdf/2604.00099#page=10)
  give a check from momentum-space amplitudes. Take unit charge, replace
  $\alpha_s C_F$ by $\alpha$ in the common prefactor, and account for
  the change from $-i{\cal M}$ to $i{\cal M}$ between their formulas.
  The leading equal-helicity coefficient changes from $-1/15$ to
  $-5/12$ and the two-minus coefficient from $11/45$ to $391/324$,
  with the extra $a$ removed. The local ratios are respectively
  $(7\rho_Y-4\rho_X)/3$ and $(7\rho_Y+4\rho_X)/11$. The opposite signs
  arise because the two dual eigenvalues on definite helicities are
  $\pm i$. Higher-derivative and infrared propagation terms lie outside
  the constant-field calculation.
* On $z=4x=4y$, put $b_j=B_{2j}/(2j)$ for Bernoulli numbers. Expanding
  the digamma function in [Dunne and Schubert, eq. (1.5)](https://arxiv.org/pdf/hep-th/0205004)
  with $\kappa^{-2}=z$ gives the normalized two-loop coefficient
  $\big[(2n-3)b_{n-1}+3\sum_{j=1}^{n-1} b_j b_{n-j}\big]/4$.
  Its one-loop partner is $(1-2n)B_{2n}(2n-3)!/(2n)!$ from
  $H(t)^2=D(t)+t^2$. The general-field code sums all orientations
  and divides by $4^n$ for $2\le n\le8$. The test generates the
  Bernoulli numbers separately by their binomial recurrence.

**⟨1⟩3. Failure cases.** The checks deliberately add $1/8$ to the
finite mass, set $d=4$ in the trace alone, and omit the linear
$\epsilon$ term of (3). These three errors leave the poles cancelled
and change both shifts by $-1/2,-3/2,-3$, respectively. Even their
difference cannot detect these errors (`finite_mass_ambiguity`).
Doubling the mixed coefficient alone passes the magnetic projection
and fails the independent one. Negative indices and field degrees below
two are rejected. A failure to cancel a pole raises an error. Each
finite recurrence terminates mathematically by decreasing degree.
An exhausted interpreter stack, time or memory produces no certificate
of a complete answer.

**⟨1⟩4. What is formalized.** [check.sh](check.sh) loads the pinned Lean
toolchain directly, without a library build. In addition to the results
above, `lower_self_dual`, `self_dual_four_sunset`, `equal6_kernel` and
`self_dual_six_sunset` check the interface triples including the $1/64$
projection at six photons. The symbolic polynomial identities are
unconditional. The link to the integrals uses `Moments` and the
explicit plane inputs (6)–(7). The trace proof assumes a cyclic regularized
trace, locality and inverse identities. The analytic input, the derivation
of the QED kernel, the all-order translation to the polynomial remainder,
the implementation of the Python programs and the independent comparisons
remain outside Lean. The high-order checks are finite evidence.

## Equal fields through 100 photons

[diagonal.py](diagonal.py) computes every degree $2$ through $N$ in
one call to `batch(N)`. Each entry, indexed by $n$, contains the one-loop
Taylor triple, bare Laurent triple and finite renormalized two-loop
coefficient of $z^n$, with the factors given at the top removed. For the
hundred-photon case run `python3 -B diagonal.py 50`. This section
specializes the regulated integral before expanding. It uses no
self-dual answer as input.

**Claim.** With the hypotheses of the derivation, the following two
single-variable divisions and convolutions compute all three outputs
at every $n\ge2$.

### ⟨1⟩1. Sum the plane factors exactly

Set $q=q_x=q_y$, $H=H(q)$, $D=D(q)$, $\tau=kq^2$,
$\sigma=vH(uq)+uH(vq)$ and $J=1+w(\sigma-1)$. The hyperbolic addition
formulas give

$$
 H(uq)H(vq)+\tau=H\sigma,\qquad
 D(uq)D(vq)=D\sigma^2 .
$$

Indeed $\sigma=kq(\coth(uq)+\coth(vq))$, and multiplication by
$\coth((u+v)q)$ produces the first identity. Squaring and using
$\coth^2 t-1=\operatorname{csch}^2 t$ gives the second
(`coth_addition`). Thus $P+Q=H\sigma/J$, $Q=\tau/J$ and
$U=D\sigma^2/J^2$. Substitute into (7) to get (`diagonal_kernel`)

$$
 \begin{aligned}
 f={}&(p+2\epsilon)(d H^2\sigma-8H\tau)\frac{\sigma}{J^2}
 -\epsilon((d-2)H^2\sigma-8H\tau)\frac{\sigma w}{J^2}\\
 &+D((d-2)H\sigma-4\tau)\frac{2\sigma^2w}{J^3}.
 \end{aligned}
$$

Here $p$ is fixed by the requested order and $[q^{2n}]f$ sums all
orientations at that order. Divide by $4^n$ for $z^n$.

### ⟨1⟩2. Integrate the photon parameter before expanding the field

**⟨2⟩1.** Put $L=\log(\sigma)/(\sigma-1)$ and
$G=(\sigma L-1)/(\sigma-1)$, with values $1,1/2$ at $\sigma=1$.
For the three displayed fractions in order, integration against
$(1-w)^{-\epsilon}dw$ on the unit interval yields

$$
 1+\epsilon L+O(\epsilon^2),\qquad G+O(\epsilon),\qquad
 1+\epsilon(L+G)+O(\epsilon^2).
$$

For the first, $r=\sigma w/J$ has $dr=\sigma dw/J^2$ and
$1-w=(1-r)/(1-(1-1/\sigma)r)$. Integrating $-\log(1-w)$ in $r$
gives $L$. For the second, integrate $w/J^2$ by setting
$J=1+(\sigma-1)w$. For the third, apply
$-\sigma^2\partial_\sigma$ to the first integral divided by $\sigma$,
using $-\sigma L'=G$.

**⟨2⟩2.** By ⟨1⟩1 and `diagonal_first_order`, the integrated result
through first order is $f_0+\epsilon f_1$ with

$$
 \begin{aligned}
 f_0&=(4pH^2+2DH)\sigma-(8pH+4D)\tau,\\
 f_1&=((8-2p)H^2-2DH)\sigma-16H\tau+f_0 L\\
    &\quad+((2DH-2H^2)\sigma+(8H-4D)\tau)G.
 \end{aligned}
$$

This is enough away from the pole. At $k=0$ use the exact endpoint
of ⟨1⟩4 in the main derivation. The $w$ integral there, divided by
$c=[q^{2n}]H^2$, is
$(p+2\epsilon)(4-2\epsilon)/(1-\epsilon)-2(p+\epsilon)/(2-\epsilon)$.
Its first three coefficients are
$3p,\ 7+3p/2,\ 7/2+7p/4$ (`integrated_endpoint`).

### ⟨1⟩3. Reduce the remaining averages to two divisions

**⟨2⟩1.** Let $S_l=u^l+v^l$ as before. Since
$\sigma=kq\sinh q/(\sinh(uq)\sinh(vq))$, integration of the logarithmic
derivative of $\sinh q/q$ gives

$$
 \log\sigma=\sum_{i\ge1} \frac{h_i}{2i}(1-S_{2i})q^{2i},\qquad
 V_*=\frac{\sigma-1}{\tau}=\sum_{i\ge0} h_{i+1} S_{2i+1} q^{2i}.
$$

Now $V_*(0)=1/3$. Thus `solve` can divide first $\log\sigma/\tau$
and then $(L-1)/\tau$ by $V_*$, obtaining $L$ and $G-L$.
Both numerators before division by $\tau$ vanish for $k=0$ and for
$q=0$, so no negative powers are needed. Forming $G$ through order $N$
uses $L$ through $N+1$ and the input through $N+2$. Multiplication by
the common denominator of each row only changes the representation of
the rational recurrence. The two triangular solves have at most
$O(N^4)$ scalar multiply-adds and $O(N^2)$ stored coefficients, counting
arithmetic operations without a bit-cost bound.

**⟨2⟩2.** Write $[A]=\int_0^1(A-A|_{k=0})du/k$ and
$\langle A\rangle=\int_0^1 A\,du$. Compute these linear forms on
polynomial rows by $\langle k^j\rangle=j!^2/(2j+1)!$. In particular
$[\sigma L]=[L]+[\log\sigma]$, $[\sigma G]=[G]+[\sigma L]$
(`diagonal_averages`), and $[\tau A]=q^2\langle A\rangle$.
For the log-weighted version of $[\sigma]$ insert $\log k$ in the
integrand. At $i\ge1$, the ordinary weight gives $h_i/i$, and the
log-weight gives $-(h_i/i)(H_{2i}^{(1)}+1/(2i))$. This follows by
integrating $u^{2i-1}+v^{2i-1}$ against $1$ and $\log(uv)$,
respectively. The log weight for $\tau$ is $-2q^2$.
Use $[q^{2i}]H^2=(1-2i)h_i+\mathbf1_{i=1}$ and
$[q^{2i}]DH=(1-i)[q^{2i}]H^2$ by differentiating $H^2$.
These identities give all averages used in `batch`.

**⟨2⟩3.** Set $r_0=[q^{2n}][f_0]$ and let $r_1$ be
$[q^{2n}][f_1]$ plus the log-weighted $[q^{2n}][f_0]$, which comes
from $k^\epsilon$. By ⟨1⟩2 and $A_0=2/\epsilon$, the bare triple is
the first three coefficients of

$$
 -\frac{(1+2\epsilon)_{p-1}}{4^{n+1}}
 \left(6pc+\epsilon((14+3p)c+r_0)
 +\epsilon^2((7+7p/2)c+r_1)\right).
$$

For $c=(1-2n)h_n$, use (3) and (10) with $h=c/4^n$ for the one-loop
and insertion terms. **QED.**

## A second check on all 49 bare triples

The mass insertion at the next loop probes the $O(\epsilon)$ term.
A comparison of finite Lagrangians cannot check that term.
[powers.py](powers.py) keeps the unintegrated kernel from ⟨1⟩1 above
and expands in the opposite order to `diagonal.py`.

**⟨1⟩1. Expand in geometric powers.** Write $P_*=\sigma-1$ and
expand each of the six terms after grouping by $H^2,H,DH,D$.
For $a=2,3$ the coefficient of $P_*^r$ in $w^j\sigma^b/J^a$ is

$$
 \sum_{i=0}^{\min(b,r)}
 {b\choose i}(-1)^{r-i}{a+r-i-1\choose r-i}w^{j+r-i}.
$$

Indeed $J=1+wP_*$, and multiplying by $J$ takes first differences
of the coefficients in $-wP_*$. This reduces the cubic denominator
to the quadratic, then to the geometric series and finally to one
(`geometric_powers`). The numerator is a binomial. The six cases
$(a,b,j,t)$, with $t$ counting an extra $\tau^t$, are $(2,2,0,0)$,
$(2,1,0,1)$, $(2,2,1,0)$, $(2,1,1,1)$, $(3,3,1,0)$, $(3,2,1,1)$.

**⟨1⟩2. Construct the powers.** Use Bernoulli input
$h_n=4^n B_{2n}/(2n)!$. For $m>0$ the coefficient of $k^a$ in
$S_m$ is $(-1)^a m\binom{m-a}{a}/(m-a)$ for $0\le 2a\le m$,
by expanding $-\log(1-z+kz^2)=\sum_{m\ge1} S_m z^m/m$.
This gives the rows of $P_*$ directly. Multiply the previous power
by $P_*$ to obtain the next. At degree $n$ only $r\le n$ contribute
and the row starts at $k^r$. The integer scale at degree $n$ is
the least common multiple of the denominator of $h_n$ and all
products of scales at $i,n-i$ with $0<i<n$. Hence the row products
are integral by induction.

**⟨1⟩3. Integrate.** For each row and each of the six cases, integrate
$k^{a+t}$ and $w^{j+r-i}$ separately with the beta derivatives of
[the raw oracle](oracle.py). Restore the polynomial in $d$, the
ordinary products with $H$ and $D$, the rising factorial and $4^{-n}$
after these sums. This route uses neither $L,G$ nor the separate
endpoint formula. Its equality to the same regulated coefficient
follows by finite expansion and (8). **QED.**

The checks compare all 49 finite pairs through $n=50$ against the
independently generated Bernoulli formula, all 49 bare triples against
the geometric expansion, and both full triples through $n=8$ against
the general two-plane integral. The two large-order routes share the
equal-field kernel. The extra Lean lemmas cover its algebra, with the
three photon moments supplied as input for the integrated version.
They do not prove the integration or the Python batch implementations.
