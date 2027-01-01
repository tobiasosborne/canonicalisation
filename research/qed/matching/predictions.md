# A blind pole test for the three-loop calculation

These predictions use only the one- and two-loop results at `3d11cd9`
and a published on-shell electron mass counterterm. They were recorded
before receiving integrated three-loop values. A successful pole test
leaves the finite part unconstrained.

Use one closed electron loop, a four-dimensional external self-dual field
and $d=4-2\epsilon$ internal dimensions. For the coefficient of $z^n$
in the local 1PI Lagrangian, strip the following factor from loop $L$.

$$
-\frac{m^4}{8\pi^2} a^{L-1}R^L,
\qquad a=\alpha/\pi,
\quad R=(4\pi\mu^2/m^2)^\epsilon\Gamma(1+\epsilon),
\quad z=4(ef/m^2)^2.
$$

| Photon pairs $n$ | Bare three-loop double pole | Bare three-loop simple pole |
| --- | ---: | ---: |
| 2 | $3/160$ | $7/256$ |
| 3 | $-1/56$ | $-727/13440$ |

**Assume** background-field charge cancellation at fixed $eF$, unchanged
kinetic and vertex normalisation in the closed loop, and no further
local counterterm at these field degrees. Take the part of the electron
mass renormalisation with no extra closed fermion loop. Write
$m_0/m=1+aR u+a^2 R^2 v+O(a^3)$. In
[Melnikov and van Ritbergen, eqs. 39–40 and the Abelian coefficient](https://arxiv.org/pdf/hep-ph/0005131#page=10)
this gives $u=-3/(4\epsilon)-1/(1-2\epsilon)$ and
$v=9/(32\epsilon^2)+45/(64\epsilon)+O(1)$.

**Claim.** If the renormalised result is finite under those assumptions,
the bare three-loop poles must equal the table.

**⟨1⟩1.** At fixed $eF$ and $\mu$, the bare loop-$L$ term scales as
$m^{p_L}$ with $p_L=4-4n-2L\epsilon$ by the stripped factor and $z^n$.

**⟨1⟩2.** Let $U,V$ denote the stripped one-loop and bare two-loop
coefficients from [the two-plane sunset](../twoloop/README.md).
Expanding $(m_0/m)^{p_L}$ in ⟨1⟩1 through total order $a^2$ gives the
three-loop addition

$$
p_2 u V + \bigl(p_1 v + p_1(p_1-1)u^2/2\bigr)U.
$$

**⟨1⟩3.** For $n=2$ use $U=(1+\epsilon)/240$ and
$V=-1/(80\epsilon)-3/320+O(\epsilon)$. For $n=3$ use
$U=-1/1008-11\epsilon/6048+O(\epsilon^2)$ and
$V=1/(168\epsilon)+263/20160+O(\epsilon)$. The polar parts from
⟨1⟩2 are the negatives of the two rows. Finiteness forces cancellation
at each power separately. **QED.**
