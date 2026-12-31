# An arc regulator in exactly four dimensions

Use the [local subtraction hypotheses and normalisations](README.md).
Here the middle electron time is $b$, the field is $w$ and
$T_0=a+b+c+t$. Define $x=(a+b)/T_0$, $y=(b+c)/T_0$ and
$W=x(1-x)y(1-y)$. Form $B_n(\rho)$ from $K$ with $\epsilon=0$ by
multiplying the unintegrated density by $W^\rho$. Equivalently set
$T_0=1$, use the usual positive simplex with both photon variables
rescaled by $T_0$, and multiply the rank-$k$ integrand by
$\Gamma(2n-k) W^\rho$. The gamma argument is independent of $\rho$.

## Conversion rule

Put $j=2n-2$, $M_0=2 C_n j!$, $H_s=\sum_{i=1}^s1/i$,
$S_s=H_s^2-\sum_{i=1}^s 1/i^2$ and $Z=\zeta(2)$. For $u+v=1$,
$q=uv$ define two finite polynomials
$$
 \sum_l a_{i,l}q^l =
 [w^{2n}]\begin{cases}
 16 H(w) [H(uw)H(vw)-q w^2] & i=0,\\
 8 D(w) [H(uw)H(vw)-q w^2] & i=1,
 \end{cases}
 \quad H(w)=w\coth w,\quad D(w)=H(w)-wH'(w).
$$
The indices on $H_s$ distinguish harmonic numbers from the field function.
Write $s_i=j-i$ and
$$
 A_i=\sum_{l\ge1}a_{i,l}\mathrm B(l,l),\qquad
 A'_i=2\sum_{l\ge1}a_{i,l}\mathrm B(l,l)(H_{l-1}-H_{2l-1}).
$$

**Claim.** The poles of $B_n$ in descending order are
$-24M_0$ and $-4(M_0+\sum_i s_i! A_i)$. For the true dimensionally
regulated **finite** part, use
$$
\begin{aligned}
 [\epsilon^0]X_n ={}& [\rho^0]B_n + 4\left\{
  4^n(16V_1-24V_0+4V_{-1}) \right.\\
 &+ M_0(22-26Z-13S_j+4S_{j-1}-15H_j+6H_{j-1})\\
 &\left.+\sum_{i=0}^1 s_i!\left[
   a_{i,0}S_{s_i}+A'_i-H_{s_i}A_i\right]\right\}.
\end{aligned}
$$

[arcs.py](arcs.py) prints the arc double pole, simple pole, rational
shift and coefficient of $Z$ in the shift. It needs only the one- and
two-loop data, with no numerical integration or three-loop reduction.
For example at four photons the shift is $72896/405-416Z/15$.
The [Lean algebra](Corner.lean) treats $Z$ as a formal symbol.

## 1. Compare two local forests

⟨1⟩1. Use the same local terms as in [§1](README.md) with **different
extensions for both regulators**. For the parent use
$e^{-t-\max(a+b,b+c)}$. For the nested term use $e^{-T_0}$.
Leave the triangle exponential unchanged. They agree on the same
required faces, e.g. as $a,b,u_{\rm photon}\to0$ the parent damping
tends to $e^{-t-c}$. The undamped photons are integrable by the
bounds of §1, since $\max(a+b,b+c)$ controls each short electron.
At a triangle the maximum can be factored on either side of $a=c$.
The error bound only uses the Lipschitz property of the maximum.

⟨1⟩2. In the $\rho$ prescription set $\epsilon=0$ in every local term.
Multiply them respectively by the leading values of $W^\rho$,
$$
 \left(\frac{(a+b)ct}{(c+t)^3}\right)^\rho,\qquad
 \left(\frac{(a+b)(b+c)}{t^2}\right)^\rho,\qquad
 \left(\frac{(a+b)c}{t^2}\right)^\rho
$$
for the triangle, parent and nested term. These follow from
$W=(a+b)(c+t)(b+c)(a+t)/T_0^4$. On the intersection both orders give
the last expression. Every marginal scale has a positive multiple of
$\rho$ in the exponent, with shifts at other faces harmless for small
$\rho$. In particular, extra small electron times alone need no new
subtraction. The sector argument of §1 applies to the ratios of
positive sums too. Thus the two convergent remainders agree at zero.
It suffices to subtract the arc forest from the dimensional forest.

⟨1⟩3. **Triangle.** At zero regulator integrate the remaining sunset photon.
For electron times $c,t$ let $s_c=\sinh(wc)/w$ and similarly for $t,c+t$.
The photon determinant is $s_c s_t+v_{\rm photon}s_{c+t}$.
The spin traces give $8(\cosh(2wc)+\cosh(2wt))$ and
$16\cosh(w(c-t))v_{\rm photon}$ over its second and third powers.
After integrating the photon, set $c+t=1,\ (c,t)=(u,v)$.
The identity $\cosh(2wc)+\cosh(2wt)=2\cosh(w(c+t))\cosh(w(c-t))$
gives exactly the displayed polynomials divided by $q$.
In particular $s_0!a_{0,0}=8M_0$, $s_1!a_{1,0}=-2M_0$.
The triangle photon gives $-1/(a+b)^2$, hence the arc triangle is
$$
 -\Gamma(\rho)\sum_i \Gamma(s_i+1-\rho)
       \sum_l a_{i,l}\mathrm B(l+\rho,l+\rho).
$$
Using $\mathrm B(\rho,\rho)=2/\rho-2Z\rho+O(\rho^2)$ gives the regular
beta moments $A_i,A'_i$ above. The product
$\Gamma(1+\rho)\Gamma(s_i+1-\rho)/s_i!$ has jet
$(1,-H_{s_i},S_{s_i}/2+Z)$. Thus the finite part is the negative
of the last sum inside the braces by `triangle`. The dimensional
triangle is already evaluated in [§2](README.md).

## 2. Integrate the parent at fixed short arc ratio

⟨1⟩1. Work with unnormalised short arcs $x=a+b$, $y=b+c$ in this section.
By reflection take $0<x<y$ and double. Write $r=x/y$, set $y=1$ by
homogeneity, and let $X=x+u_{\rm photon},Y=y+v_{\rm photon}$. Thus
$0<b<x$, $X>x$, $Y>y$, $D=XY-b^2$. The common factor from integrating
the long edge at dimension $d$ is
$M=2 C_n\Gamma(j+1+\epsilon)/\Gamma(1+\epsilon)$.
Under it use the two short numerators
$$
 F_1=-d[m^2(X+Y-2b)+fb],\quad
 F_2=m^3(CP+AQ)-mg bR
$$
over $D^{h+1},D^{h+2}$, in the notation of [§1](README.md).
Here $m=d-2,\ A=X-b,\ C=Y-b,\ P=X(Y-y)+(x-b)b$,
$Q=Y(X-x)+(y-b)b$ and $R=(x-b)(y-b)-(X-x)(Y-y)$.
In the arc prescription evaluate these numerators at $\epsilon=0$,
but keep the long integrals separate. The scale of $y$, including
the measure, contributes $y^{2\epsilon}dy/y$ or $y^{2\rho}dy/y$.

⟨1⟩2. **All Mellin indices.** Write $e=\epsilon$. For $i=1,2$,
$H=h+i$, the integral in $X,Y,b$ has series
$$
 r^{-1+e}\sum_{l\ge0} r^l (1-e)_l D_{i,l}(e)/l! .
$$
For each monomial $X^p Y^q b^k x^z y^w$ in $F_i$ use
$N=l-(3-H|_{e=0}+p+z+k)$. Its contribution before factoring
$(1-e)_l/l!$ is zero for $N<0$ and otherwise
$$
 \frac{(H)_N}{N!}
 \frac1{(N+H-1-p)(N+H-1-q)(2N+k+1)}.
$$
Indeed expand $(XY-b^2)^{-H}$, integrate both upper tails and then
$b$. The series is absolutely convergent at fixed $0<r<1$.
At $l=0$ this gives
$D_{1,0}=8(e-1),\ D_{2,0}=8(e-1)^2/(e-2)^2$.
For $l\ge1$, put $L=l-e$, $a=2l-1$, $b'=2l+1$, $w'=2e-1$.
Cancellation of the factorials gives
$$
\begin{aligned}
D_{1,l}={}&\frac{8e(e-1)}{Lw'}+\frac{8(e-1)}{b'}
 -\frac{8(e-1)}{w'a}
 -\frac{4(e^2-3e+3)}{(e-1)(L+1)},\\
D_{2,l}={}&\frac1{e-2}\left[
 -\frac{8e(e-1)^2}{Lw'}+\frac{4(3e-2)}{b'}
 +\frac{4(e^2-3e+4)}{L+1}
 -\frac8{L+2}-\frac{4(3e-2)}{w'a}\right].
\end{aligned}
$$

* ⟨2⟩1. To check the cancellation before these partial fractions,
  the first row multiplied by $(1-e)(2-e)$ is
  $-dm^2(l/(La)+1/b')+d(2m^2-f)/(2(L+1))$.
  The second row multiplied by $(1-e)(2-e)(3-e)$ is, with
  $M'=m^3,\ G'=mg$,
  $$
  \begin{aligned}
  M'&\left[(3-e)(l/(La)+1/b')-\frac{l(L+2)}{(L+1)a}
              -\frac{(L+3)(L+1)}{(L+2)b'}\right]\\
   &+(G'-2M')\frac{1-l-L}{2(L+1)}
   +(G'-M')l\left[\frac{l-1}{(L+1)a}
                     +\frac{L+1}{(L+2)b'}\right].
  \end{aligned}
  $$
  Terms with $N=l-2$ at $l=1$ contain a zero factor $l-1$.
  These identities use `numerator`. Theorems `first` and `second`
  verify the partial fractions after clearing units for arbitrary
  $l,e$. The denominators are nonzero near zero for $l\ge1$.
* ⟨2⟩2. In a sufficiently small complex neighbourhood the rows are
  $O(1/l)$, and $(1-e)_l/l!=O(l^{|e|})$ from its finite product.
  Integrating in $r$ adds another inverse $l$ on the tail, even
  with logarithms from any fixed derivative. Thus the integrated
  tail is analytic near zero and can be differentiated termwise.

⟨1⟩3. Define $D_l=D_{1,l}(0)+D_{2,l}(0)$ and
$E_l=D'_{1,l}(0)+D'_{2,l}(0)$. For $l\ge1$ the first two rows at
zero are $-8/a-8/b'+12/(l+1)$ and
$4/a+4/b'+4/(l+2)-8/(l+1)$. Their sums after division by $l$
are $-4,3$. Also
$$
 \sum_{l\ge1}\frac{E_l-H_l D_l}{l}=\frac{43}2-8Z.
$$

* ⟨2⟩1. For the sums of the two rows use
  $1/(la)+1/(lb')=2(1/a-1/b')$ and telescope.
  The derivative of the Pochhammer factor contributes $-H_l$.
  For $E_l/l$ the decomposition from `slope` and `sums` is
  $$
    -8/a-8/b'+16/l-2/(l+2)-6/(l+1)
        +4/l^2-2/(l+2)^2-4/(l+1)^2 .
  $$
  It sums to $47/2-16\log 2-2Z$ by separating even and odd partial
  harmonic sums before taking the limit.
* ⟨2⟩2. The corresponding terms of $D_l/l$ are
  $8/b'-8/a+6/l-2/(l+2)-4/(l+1)$. Multiply by $H_l$.
  Summing differences by parts gives $-16\log 2$ from the odd terms,
  since $\sum 1/(l(2l-1))=2\log 2$. For the integer shifts use
  $\sum H_l(1/l-1/(l+1))=Z$ and
  $\sum H_l(1/l-1/(l+2))=Z+1$, again shifting the partial sums.
  Thus the answer is $2-16\log 2+6Z$. Subtraction gives the claim
  (`harmonicDifference`).

## 3. Cancel the common angular moment

Let $C_*=\sum_{l\ge1}D_l/l^2$, which need never be evaluated.
The following are jets in ascending powers after extracting the
displayed double poles. Write $L_0=(-6,6,-1/2)$.

⟨1⟩1. In the dimensional prescription the parent is
$$
 \frac{M}{e^2}\frac{\Gamma(1+2e)}{\Gamma(1+e)^2}
 \left[L_0+(0,-1,43/2-8Z-C_*)\right].
$$
The scale $2\Gamma(2e)$ counts both orientations and the integral
in $r$ divides by $l+e$. This proves the formula by §2 and `leading`.
Each nested term is $M L_0/e^2$, since the endpoint photon integral
with $e^{-c}$ gives
$-m^2(d-m/h)/(h(h-1))=D_{1,0}+D_{2,0}$.
The ratio of gammas is $(1,0,Z)$, and $M/M_0=(1,H_j,S_j/2)$.

⟨1⟩2. In the arc prescription define
$$
 G_s=\Gamma(1+2\rho)\Gamma(1+s-2\rho)/s!,\qquad
 K_s=\Gamma(1+\rho)^2\Gamma(1+s-2\rho)/s!.
$$
The parent and each nested term, respectively, in units $M_0/\rho^2$
are
$$
 G_j(-8-4\rho)+G_{j-1}(2+3\rho)-C_*\rho^2,\qquad
 -8K_j+2K_{j-1}.
$$
Indeed the long edge carries $t^{-2\rho}$ in both, while the
parent uses $r^\rho$ and the nested term has separate $a+b$ and $c$
integrals. The jets of $G_s,K_s$ both start $(1,-2H_s)$, followed
by $2S_s+4Z$ and $2S_s+3Z$, respectively.

⟨1⟩3. Take parent minus twice the nested term in each prescription.
The angular constants $C_*$ cancel in the difference. Combining with
§1 ⟨1⟩3 and multiplying by four gives the claim
(`projectivePoles`, `conversion`, `harmonicStep`). QED.

**Scope.** The multivariable asymptotics, integration, expansions of
special functions and algebraic translation to the finite rational
inputs of the Lean theorems are paper arguments. The analytic result
determines a conversion for every $n\ge2$. Evaluating $B_n$ is separate.
A failed endpoint, jet or range check gives no converted value.
