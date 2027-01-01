# The crossed diagram in four dimensions, through 100 photons

Two electron-loop photons cross. Their finite part is the hardest number
in this calculation, and the [scalar stream](../../exchange/simplex.md)
obtains it in $4-2\epsilon$ dimensions. Here we integrate the same diagram
in **exactly four dimensions** with a different regulator, and convert
at the end. At 100 photons the answer is a 254-digit integer divided by
a 144-digit one. The two calculations agree at every order where the
repository stores both.

```bash
python3 -B research/qed/crossed/bulk/compare.py          # the comparison
python3 -B research/qed/crossed/bulk/compare.py --rows   # n and X_r
python3 -B research/qed/crossed/bulk/table.py --check    # integrate all rows
```

The first two take two seconds and read the saved table. The third
repeats all 49 integrations in about three minutes and 600 MB, on one
core of the development machine. Python 3.10+ suffices.

## What is being compared

Order $n$ means $2n$ external photons at three loops. Everything refers
to one raw ABAB pairing with its full spin trace, in the units of
[the local subtraction](../../subtraction/README.md).
[coefficients.csv](coefficients.csv) holds the Laurent coefficients of
the arc-regulated integral $B_n(\rho)$ for $2\le n\le50$.

| Field | Meaning | Tested against |
| --- | --- | --- |
| `double`, `simple` | Coefficients of $\rho^{-2},\rho^{-1}$ | One- and two-loop prediction in [arcs.py](../../subtraction/arcs.py) |
| `rational` | Rational part of the finite term | The stream, after conversion |
| `zeta2` | Multiplier of $\zeta(2)$ | Must cancel the shift in [arcs.md](../../subtraction/arcs.md) |
| `zeta3` | Multiplier of $\zeta(3)$ | The [two cut projections](../banana.md) |

If $a_n$ is the rational shift of [arcs.md](../../subtraction/arcs.md),
the dimensional finite part has rational term $X_r=$ `rational` $+a_n$.
[compare.py](compare.py) checks the last column at all 49 orders. It then
compares $X_r$ and both dimensional poles with **every** row in
[streamed.csv](../../matching/streamed.csv) and
[hundred.txt](../../exchange/hundred.txt). New stream rows are picked up
without any change to the script. At present these are $n=2$ to $34$
and $n=50$. The direct fixed-dimension rows through $n=8$ already have
to equal the stream in the matching checks.

**A blind test for later.** [frozen.txt](frozen.txt) lists the 49 values
of $X_r$ as written at 23:26:42 UTC on 1 January 2027, with SHA-256
`bbe35fb94f880079764a8f749b3687cb403e1aa2a0eeb76460f2db367322d474`.
The table it came from is unchanged since commit `ed1653a` of the
previous day. The stream had produced no row for $n=41$ to $49$ by then.
The script insists on this digest, so those rows will test a prediction
fixed in advance.

## What the agreement does and does not establish

The two routes have different regulators, integration variables and
subtractions, and different sources for the last rational number. This
one uses no three-loop master integral, no reduction in $\epsilon$,
no fitted recurrence and no stream data. The stored comparison values
can reject a row. They never enter one. Three inputs are common to both.

- The heat kernel, Wick contractions and spin trace for the crossed
  circuit, from [kernel.py](../../series/kernel.py). An error there
  would move both answers. The [momentum calculation](../../background/README.md)
  avoids this kernel and agrees through eight photons.
- The finite two-loop jet $V_1$. An error $\delta$ in it changes
  both values of $X_r$ by exactly $64\cdot4^n\delta$ (`shared_sunset`),
  so the comparison is blind to it. A test demonstrates this.
  The [worldline calculation](../../worldline/README.md) checks $V_1$
  separately at all 49 orders.
- The projective form and physical assumptions listed below.

The [odds-ratio integral](../../subtraction/bulk.md) evaluates the same
$B_n(0)$ by yet another sequence of integrations, starting from expanded
Schwinger moments. Its checks now compare all three period channels with
this table, at $n=2$ by default and through $n=5$ with `--extended`.

These are exact comparisons at finitely many orders. There is no theorem
here that the algorithm succeeds for all $n$, and no formal proof that
the Python computes the integral.

## 1. Reduce to logistic moments

**Hypotheses.** Use the kernel, gauge, sector and continuation of
[series](../../series/README.md), the arc regulator and conversion of
[arcs.md](../../subtraction/arcs.md), and ordinary beta integrals. All
statements concern the coefficient of $b^{2n}$ at fixed $n\ge2$.
Notation for $p_b,q_b,R_b,T,X,Y,K,\delta,\eta,w$ is that of
[banana.md §4](../banana.md). Names in parentheses below are theorems of
[Bulk.lean](Bulk.lean) or [Banana.lean](../Banana.lean).

**Claim.** For $k\in\{0,1,2\}$ Wick pairs, the rank-$k$ part of $B_n(\rho)$
is $\Gamma(2n-k)$ times a finite sum over 232 modes of

$$
 \sum_{i\ge0} \frac{f_{kac}(i)}{2\lambda}\,
 J_{\alpha+\rho,\,\beta+\rho}(\lambda),\qquad
 J_{\alpha\beta}(\lambda)=\int_0^\infty e^{-\lambda d}
   (P^\alpha * P^\beta)(d)\,dd,\qquad \lambda=L+i,
$$

and of its odd partner in ⟨1⟩5, with rational weights. Here
$P(\sigma)=e^\sigma/(1+e^\sigma)^2$, and
$f_{kac}(i)=a!\,c!\,(k+i-a)!\,(k+i-c)!/[(k+1)!\,i!\,(k+i+1)!]$.

⟨1⟩1. **Photons.** At $\epsilon=0$ the modes of [modes.py](../modes.py)
multiply $u^a v^c/(S_1[(u+q_b)(v+p_b)-R_b])^{k+2}$. Scale $u$ by $q_b$
and $v$ by $p_b$, put $R_b=p_bq_bt^2$ and expand in $t^2<1$. Two beta
integrals give $q_b^{a-k-1}p_b^{c-k-1}S_1^{-k-2}\sum_i f_{kac}(i)t^{2i}$.
`test_spectrum` checks the partial fractions of $f/2\lambda$ in $\lambda$.

⟨1⟩2. **The range of the centre.** On the face $s_2=0$ one has
$C_b=S_xS_yS_{1-x-y}$. Since $S_{1-x}S_{1-y}-S_xS_y=S_1S_{1-x-y}$,
this gives $t^2=S_xS_y/(S_{1-x}S_{1-y})$ there (`face`). Set
$e^{\sigma}=S_{1-x}/S_x$, $e^{\tau}=S_{1-y}/S_y$. The other faces
follow by reflection. The centre therefore runs over
$$
 -e^{-|\sigma+\tau|/2}<t<e^{-|\sigma-\tau|/2},
$$
with the sign of $t$ that of $r'$. Also
$S_{1-x}/S_x=(1+X)/(1-X)$, so $X=\tanh(\sigma/2)$,
$P(\sigma)=(1-X^2)/4$ and $dX=2P\,d\sigma$.

⟨1⟩3. **The centre integral at fixed order in the field.** Change from
$r$ to $t$ coefficientwise in $b$. The expansion has negative powers of
$t$, although the integrand in $r$ is analytic at zero.

* ⟨2⟩1. Each field coefficient is a polynomial in $r$ times derivatives
  at $r^2$ of a function analytic for $|t|<1$. Deform the real segment
  around $r=0$. On the deformed path $r'=\sqrt{R_b}$ is an invertible
  formal substitution, so the change of variable is valid there and its
  endpoints are those of ⟨1⟩2.
* ⟨2⟩2. Split $e^{\nu w}$ into even and odd parts in $t$. The even part
  times $dr/dt$ has even powers only, see [banana.md §4](../banana.md).
  The odd part at $|\nu|=1,2$ is
  $\operatorname{sgn}(\nu)\,\delta^2 t/(2b)$ times $1/(1-\delta^2)$ or
  $(2-\delta^2+\delta^2t^2)/(1-\delta^2)^2$, including the centre
  factor $(1-\delta^2)^{-|\nu|/2}$ (`odd_one`, `odd_two`). It has no
  negative power of $t$.
* ⟨2⟩3. Hence $t^{-1}$ never occurs, and integration yields
  $t_\pm^{2\lambda}/2\lambda$ at the two ends with no residue from the
  path. In the even part $\lambda$ is a half-integer of either sign.

⟨1⟩4. **Fold the two ends.** A mode carries the phase
$\exp[\tfrac b2(o+lA+mB+\nu Z)]$. The trace is invariant under
$(l,\nu)\mapsto(-l,-\nu)$ and $(m,\nu)\mapsto(-m,-\nu)$. Each maps
the negative range of $t$ to the positive one.
`validate` checks this for every mode. The sum is twice the positive
range. There $t_+^{2\lambda}=e^{-\lambda|\sigma-\tau|}$, and the convolution
$P^\alpha*P^\beta$ is even, which gives another factor two and the
half-line in $J$.

⟨1⟩5. **Arc weights.** Write every phase as
$(1\pm TX)^{|\cdot|}/(1-T^2X^2)^{|\cdot|/2}$ and likewise for $Y$,
$TXY$ and $T$. Simultaneous reversal of $X,Y$ leaves only
$X^{\text{even}}Y^{\text{even}}$ and $XY$ times these. With
$P_X=4P/(1-T^2X^2)$ the exponents start at
$\alpha=c-k+\tfrac12$, $\beta=a-k+\tfrac12$, increased by $\tfrac12$ in
the odd part and by $j$ at order $\delta^{2j}$. The remaining prefactor
is $2^{k-1-a-c}\,T^{a+c-3k-1}\,b^{k+1}$ (`powers`). The numerators
raise the power of $T$, always to the parity of $k+1$. `modes4` checks
this parity and that the $XY$ terms are those odd in $t$. For $XY$ use
$XP^\alpha=-(P^\alpha)'/\alpha$ and integrate by parts:
$$
 \int_0^\infty\! e^{-\lambda d}(XP^\alpha * YP^\beta)\,dd
  =\frac{\lambda C-\lambda^2J}{\alpha\beta},\qquad
 C=\mathrm B(\alpha+\beta,\alpha+\beta).
$$
The code stores minus this and absorbs the sign in `modes4`.

⟨1⟩6. **The regulator.** It is $[x(1-x)y(1-y)]^\rho$ in the original
durations, so
$x(1-x)=P\,Z_X$ with
$Z_X=[1-(\operatorname{artanh}TX/\operatorname{artanh}T)^2]/(1-X^2)$.
This is a power series in $T^2$ with polynomial coefficients in $P$.
Expand $Z_X^\rho Z_Y^\rho$ through $\rho^2$, because ⟨1⟩7 produces at
most double poles. The powers $P^\rho$ stay in $J$.

⟨1⟩7. **Continue in $\rho$.** For large $\operatorname{Re}\rho$ every
term with $\lambda\ne0$ converges. For $\lambda<0$ the whole line gives
$$
 J(\lambda)+J(-\lambda)=\prod_{s=\alpha+\rho,\,\beta+\rho}
   \frac{\Gamma(s+\lambda)\Gamma(s-\lambda)}{\Gamma(2s)} .
$$
Both sides are meromorphic, so the identity persists to $\rho=0$.
For $\lambda>0$ the recurrence of §2 continues $J$.
Normalise $C$ and the product by $\Gamma(1+2\rho)^2/\Gamma(1+4\rho)$
and $\Gamma(1+\rho)^4/\Gamma(1+2\rho)^2$. Their expansions
$1-4\zeta(2)\rho^2$ and $1-2\zeta(2)\rho^2$ are the only effect of
these factors on a double pole.

⟨1⟩8. **The sum over $i$.** At large $\lambda$ one has $J=C/\lambda+O(\lambda^{-3})$.
Since $f_{kac}(i)=O(i^{k-a-c-1})$, only $(k,a,c)=(2,0,0)$ gives a
logarithmically divergent sum. It comes from $d=0$, where $s_1=s_3=0$.
There the phase is $(o+\nu)+(l+m)A$ or its reflection, and the
coefficients sum to zero at every frequency (`validate` again). The total
thus converges and a common cutoff may be taken in every mode. The code keeps
the harmonic cutoff as a separate channel and requires it to vanish. QED.

## 2. Evaluate the moments exactly

**Claim.** For positive $\lambda$ the needed $J$, and its sums against
$1$ or $1/(\lambda-p)$, are rational combinations of $1,\zeta(2),\zeta(3)$,
$\log 2$ and the cutoff. The seeds and two recurrences below determine them.

⟨1⟩1. $(P^\alpha)''=\alpha^2P^\alpha-2\alpha(2\alpha+1)P^{\alpha+1}$
(`logistic`). Integrate by parts twice, using that $P^\alpha*P^\beta$ is even:
$$
 2\alpha(2\alpha+1)J_{\alpha+1,\beta}
  =(\alpha^2-\lambda^2)J_{\alpha\beta}+\lambda C_{\alpha\beta}.
$$
[arc.py](arc.py) uses it in both directions, retaining $\rho$. The seeds
are $J_{\frac12\frac12}=\psi'(\lambda+\tfrac12)$ and
$J_{11}=\lambda^2\psi'(\lambda+1)-\lambda+\tfrac12$ at $\rho=0$.
Their coefficients are required to be regular in $\rho$, so no
correction to a seed is needed. For $\alpha<0<\alpha+\beta$ the power
$P^\alpha$ is a finite sum of exponentials and $J$ is rational.

⟨1⟩2. Summation by parts reduces every sum to
$\psi'$ at one endpoint, $\sum 1/(i+h)^j$ and $\sum\psi'(i+h)/(i+h')$
(`parts_total`, `shift_aux`, `difference`, `inverse_step`). The seeds
of the last family are $2\zeta(3)$ and $7\zeta(3)/2$. This is
[sums.py](sums.py). QED.

## 3. Batch the orders

[bulk.py](bulk.py) applies §§1–2 literally in powers of $T^2$.
[fast.py](fast.py) computes **the same sum** after one exact change of
expansion variable, and [fastsum.py](fastsum.py) telescopes the moments.

⟨1⟩1. Put $z=\sinh^2(b/2)=T^2/(1-T^2)$. Then
$1-T^2X^2=(1+4zP)/(1+z)$ (`switch`). Each power of $z$ raises the arc
exponent by at most one, and the accompanying power of $1+z$ is integral
(`outer`). Transform $\log Z$ by the same substitution. Return to $b$
with $z/b^2=(\cosh b-1)/2b^2$ and $b/T=b\sinh b/2z$.

⟨1⟩2. Arc exponents now start at $-3+2j+2i$ in doubled units, with
$\lambda\ge\tfrac12-j$. A pole in $\rho$ needs an index $i\le1$, and a
double pole only meets indices up to three (`reflected_support`,
`boundary_support`). The program raises an error if a pole appears
elsewhere. Truncation in $z$ loses nothing below order $n$ (`precision`),
and the poles mix into the finite term as in `mix`.

⟨1⟩3. For positive arcs set $v=\lambda J-C$, $w=\lambda v$. The step
$\lambda\to\lambda+1$ of the Mellin recurrence telescopes $\sum v$ and
$\sum w$ (`shift`, `step`, `telescope`, `curvature`, `endpoint`), which
closes the recurrence of §2 on $\sum J$ and $\sum J/(\lambda-p)$
(`raise_pole`, `raised_tail`). One integer denominator serves all entries,
and every division must be exact. QED.

## 4. Checks and their limits

**At every order.** Each row may contain only the five channels of the
table. A surviving $\log 2$, harmonic cutoff or pole times period stops
the calculation. The accelerated moments refuse to drop any channel of
a scalar seed. The mode inventory, both reflections and the collinear
cancellation are checked once, since they do not depend on $n$.
These are **sufficient conditions at the orders computed**. We have not
proved that the cancellations or denominator bounds hold for all $n$.

**Between the two expansions.** [fast_checks.py](fast_checks.py) compares
all channels of both evaluators through twelve photons by default and
through 24 with `--extended`. Passing 16 extends this to 32 photons in
about three minutes. It also compares moments at indices far
from the seeds, the elementary negative powers with their continuation,
and the two forms of the regulator.

**Mutations.** [compare_checks.py](compare_checks.py) requires rejection of
a changed rational term with correct poles and periods, a conversion taken
from the wrong order, a dropped $\zeta(2)$, shifted, missing, swapped
or altered rows and an edited prediction.

Run `bash research/qed/crossed/check.sh` for the saved-table checks.
Its `--full` and `--extended` levels integrate all 49 rows again.

**Proof boundary.** Lean checks the cited algebraic identities, the finite
telescoping sums and the index bounds. The integrals, path deformation,
continuation, interchange of sums, trigamma seeds and the match between
these formulas and the Python are paper arguments or tests. The
[conversion](../../subtraction/arcs.md) and its local analysis are
separate hypotheses, and so are the physical inputs.
