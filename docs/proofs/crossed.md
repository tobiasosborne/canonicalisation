# Duality defects of the toric code satisfy every crossed coherence law

**Modules** [Canon.CrossedNumber](../../lean/Canon/CrossedNumber.lean) ·
[Canon.Crossed](../../lean/Canon/Crossed.lean) ·
[Canon.CrossedGauge](../../lean/Canon/CrossedGauge.lean) ·
[Canon.CrossedGauging](../../lean/Canon/CrossedGauging.lean).
**Rust** [crossed](../../src/crossed.rs) · [example](../../examples/crossed.rs) ·
[tests](../../tests/crossed.rs).

A $\mathbb Z_2$ symmetry of the toric code can exchange the anyons $e$ and
$m$. Its defects $\sigma^\pm$ are not invertible. Fusing two of them gives
$1+\psi$ or $e+m$. The defects fuse, braid and carry a symmetry action, and
all three structures must be compatible. This page proves the finite list of
equations for the solutions of
[Barkeshli, Bonderson, Cheng and Wang](https://arxiv.org/abs/1410.4540)
(Section XI, equations 610–632). It then derives their twists, torus sectors
and gauged theories.

## The data

Write an anyon as a pair of bits $p=(p_e,p_m)$, so $e=(1,0)$, $m=(0,1)$ and
$\psi=(1,1)$. The symmetry swaps the bits, $\bar p=(p_m,p_e)$, and fixes both
defects. Let $s=\pm1$ label $\sigma^s$. Put $|p|=p_e+p_m$ mod 2 and
$s\cdot p=s(-1)^{|p|}$. The fusion rules are

$$p\times q=p+q,\qquad p\times\sigma^s=\sigma^s\times p=\sigma^{s\cdot p},
\qquad \sigma^s\times\sigma^{s\cdot p}=p+(p+\psi).$$

There are three signs $\kappa,s_e,s_\psi$. Let $\zeta=e^{2\pi i/16}$,
$\omega=\zeta^2$, $x=s\,s_\psi$, $t=\sqrt\kappa\,\zeta^{s_\psi}$ with
$\sqrt\kappa\in\{1,i\}$, $\lambda_p=i^{p_ep_m}$ and $\theta_p=\lambda_p^2$.
Set $\chi(p,q)=(-1)^{p_mq_m}$. Bits in an exponent are the integers 0 or 1.
The entries are

| Symbol | Value |
|---|---|
| $F^{p\sigma q}$ | $\chi(p,q)$ |
| $F^{\sigma p\sigma}_d$ | $\chi(p,d)$ |
| $F^{\sigma\sigma\sigma}[c,d]$ | $\kappa\,\chi(c,d)/\sqrt2$ |
| Other admissible $F$ | $1$ |
| $R^{pq}$ | $(-1)^{p_eq_m}$ |
| $R^{p\sigma}$ | $\lambda_p$ |
| $R^{\sigma^sp}$ | $s_e^{\lvert p\rvert}(ix)^{p_m}$ |
| $R^{\sigma^s\sigma^{s'}}_c$ | $s_e^{\lvert c\rvert}\,t^s(-ix)^{c_m}$ |
| $U(p,q)$ | $\lambda_p\lambda_q\lambda_{p+q}^{-1}(-1)^{p_mq_e}$ |
| $U(\sigma^s,p),\ U(p,\sigma^s),\ U(\sigma^s,\sigma^{s'};c)$ | $u_s(p),\ u_s(\bar p),\ u_s(\bar c)$ |
| $\eta$ | $1$ |

Here $U$ is the action of the nontrivial group element, the identity acts by
one, and

$$u_s(p)=(\kappa s_e\,\omega^{-x})^{|p|}\,(ix)^{p_m}\,\lambda_p^{-1},
\qquad u_s(1,e,m,\psi)=(1,\ \kappa s_e\omega^{-x},\ \kappa s_e\omega^{x},\ x).$$

The Rust constructor `models::toric_duality` and the Lean table `solution`
store these values. Labels $a,b\to c$ name the vertices, and
$F^{abc}_d[y,f]$ goes from the channel $y$ of $a\times b$ to the channel $f$
of $b\times c$.

## Which equations

Let $k$ be the grade of $c$ and write $\bar a$ for the action of $k^{-1}$ on
$a$. All sums run over admissible channels.

- **Pentagon** $\;F^{fcd}_t[g,l]\,F^{abl}_t[f,k]=\sum_h
  F^{abc}_g[f,h]\,F^{ahd}_t[g,k]\,F^{bcd}_k[h,l]$
- **Counterclockwise heptagon** $\;R^{ac}_yF^{ac\bar b}_d[y,g]R^{bc}_g=
  \sum_fF^{c\bar a\bar b}_d[y,\bar f]\,U_k(a,b;f)\,R^{fc}_d\,F^{abc}_d[f,g]$
- **Clockwise heptagon** $\;(R^{ca}_y)^{-1}F^{ac'b}_d[y,g]\,(R^{c'b}_g)^{-1}=
  \sum_fF^{cab}_d[y,f]\,\eta_c(g_a,g_b)\,(R^{cf}_d)^{-1}F^{abc''}_d[f,g]$,
  where $c'$ is $c$ after passing $a$ and $c''$ is $c'$ after passing $b$
- **Action** $\;\eta_a\eta_bU_l(\bar a,\bar b;\bar c)U_k(a,b;c)=U_{kl}(a,b;c)\eta_c$
  at $(k,l)$, with the cocycle law for $\eta$
- **Invariance of F and R** under $U$ and $\eta$

F blocks must also be unitary, and symbols with a vacuum line or the identity
group element must be one. The Rust method `CrossedData::verify` compares
these nine families on every admissible label. Its input can have any finite
group, action and multiplicity-free fusion rule. For the duality defects it
compares 4088 scalar equations for each sign choice.

| Units | Unitarity | Pentagon | Heptagons | Action | Cocycle | F invariance | R invariance |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 184 | 288 | 2176 | 288 + 288 | 160 | 48 | 576 | 80 |

A label counts even if one side vanishes for lack of a channel. For the
pentagon this matters in 64 cases, where the long path must cancel.

## A. Coherence

**Assume** the data above, for any of the eight sign choices.

**Prove** all nine families (`coherent`).

**⟨1⟩1. Four rules for the phases.**

> **⟨2⟩1.** $U(p,q)U(q,p)=1$, $U(\bar p,\bar q)=U(q,p)$ and
> $U(p+q,q)=U(p,q)^{-1}$. The exponent $p_ep_m$ is a quadratic form, so
> $\theta_p\theta_q\theta_{p+q}=(-1)^{p_eq_m+p_mq_e}$. Substitute.
>
> **⟨2⟩2.** $u_s(p)\,u_{s\cdot p}(q)=U(p,q)\,u_s(p+q)$. The powers of
> $\kappa s_e$ agree. The powers of $\omega$ are
> $-x|p|-x(-1)^{|p|}|q|$, which is $-x|p+q|$ in all four cases. On the
> left the remaining sign is $(-1)^{|p|q_m}$ from replacing $x$ by
> $x(-1)^{|p|}$. Collecting $(ix)^{p_m+q_m}$ gives another
> $(-1)^{p_mq_m}$. Their product is $(-1)^{p_eq_m}$. On the right the
> $\lambda$ factors and the sign in $U$ give
> $\theta_p\theta_q\theta_{p+q}(-1)^{p_mq_e}=(-1)^{p_eq_m}$ by ⟨2⟩1.
>
> **⟨2⟩3.** $u_s(p)u_s(\bar p)=1$ and $u_s(p)=u_{s\cdot p}(\bar p)$. The
> first is read from the four values. Put $q=p$ in ⟨2⟩2. Then
> $u_{s\cdot p}(p)=u_s(p)^{-1}$, and the first part gives the second.
>
> **⟨2⟩4.** $u_s(p)^2=(ix)^{p_m-p_e}$, from the four values.

**⟨1⟩2. Units and unitarity.** Every formula is one when a vacuum enters.
The block $F^{\sigma\sigma\sigma}$ has rows and columns in cosets of
$\{1,\psi\}$. Two rows $c,c'$ have inner product
$\frac12\sum_d\chi(c+c',d)$. Here $c+c'\in\{1,\psi\}$, and $\chi(\psi,d)$
takes both signs on a coset. The sum is one if $c=c'$ and zero otherwise.

**⟨1⟩3. Pentagon.** Count the defects among the four leaves.

> **⟨2⟩1. At most two.** No internal sum has two terms. Every factor is a
> value of the bicharacter $\chi$. For one defect at position 2 or 3, and for
> two at positions 13, 14 or 24, the equation is bilinearity. In every other
> position both sides are one. For example, leaves $\sigma,b,\sigma,d$ give
> $\chi(b,t)=\chi(b,g)\chi(b,d)$ with $t=g+d$.
>
> **⟨2⟩2. Three.** Both sides contain one factor $\kappa/\sqrt2$. Bilinearity
> gives the rest. With the anyon first the equation is
> $\chi(g,l)\chi(a,l)=\chi(g+a,l)$. The other positions are
> $\chi(g,l)=\chi(b,g)\chi(g,b+l)$, $\chi(f,k)=\chi(f+c,k)\chi(c,k)$ and
> $\chi(f,d)\chi(f,k)=\chi(f,k+d)$.
>
> **⟨2⟩3. Four.** The short path is one if $f+l=t$ and zero otherwise.
> The long path is $\frac12\sum_h\chi(h,f+l+t)$ over a coset of
> $\{1,\psi\}$. The element $f+l+t$ lies in $\{1,\psi\}$ by the parity of
> the fusion rules, so the sum agrees by ⟨1⟩2.

**⟨1⟩4. Counterclockwise heptagon.**

> **⟨2⟩1. $c$ is an anyon.** Then $U_k=1$. With no defect the law is
> bilinearity of $R^{pq}$. With $a=\sigma^s$ it is
> $R^{\sigma^sc}(-1)^{b_ec_m}=\chi(b,c)R^{\sigma^{s\cdot b}c}$, which holds
> since the ratio of the two $R$ symbols is $(-1)^{|b|c_m}$. With
> $b=\sigma^s$ the same identity appears with $a$ in place of $b$.
> With two defects the law is
> $\chi(c,d)(-ss')^{c_m}=(-1)^{(c_e+d_e)c_m}$, where
> $ss'=(-1)^{|c|+|d|}$. Check $c_m=0,1$.
>
> **⟨2⟩2. $c$ is a defect and at most one of $a,b$ is.** The sum has one
> term, so the equation gives the value of $U$. For two anyons it is the
> definition of $U(a,b)$. For $a=\sigma^s$ it reads
> $U(\sigma^s,b)=\lambda_b\,\chi(b,d)\,
> R^{\sigma^s\sigma}_{d+\bar b}/R^{\sigma^{s\cdot b}\sigma}_d$. Substitute
> $t^2=\kappa\omega^{s_\psi}$. For $b=e$ the value is
> $\kappa s_e\omega^x(-ix)=\kappa s_e\omega^{-x}$. For $b=m$ the powers of
> $-ix$ and $ix$ cancel $\chi(m,d)$, leaving $\kappa s_e\omega^x$. For
> $b=\psi$ it is $i(-ix)=x$. None depends on $d$, as required. For
> $b=\sigma^s$ the same computation gives $U(a,\sigma^s)=u_s(\bar a)$.
>
> **⟨2⟩3. Three defects.** Take defects with signs $s_1,s_2,s_3$ and
> $x=s_1s_\psi$. The factors $s_e$ cancel by parity. The remaining equation is
> $$\tfrac{\kappa}{\sqrt2}\,\chi(y,g)\,t^{s_1+s_2}(-ix)^{y_m}(-is_2s_\psi)^{g_m}
> =\tfrac12\sum_f\chi(y,\bar f)\chi(f,g)\,u'_{s_1}(\bar f)\lambda_f,$$
> where $u'$ is $u$ without $s_e$. If $s_1=s_2$, then $f\in\{1,\psi\}$. The
> right side is $\frac12(1+ix(-1)^{y_m+g_m})=\omega^{x(-1)^{y_m+g_m}}/\sqrt2$.
> The left side is $\omega^x\chi(y,g)(-ix)^{y_m+g_m}/\sqrt2$, equal for
> $y_m+g_m=0,1,2$. If $s_1=-s_2$, then $f\in\{e,m\}$. The right side is
> $\frac\kappa2((-1)^{y_m}\omega^x+(-1)^{g_m}\omega^{-x})$. At
> $(y_m,g_m)=(0,0),(1,0),(0,1),(1,1)$ both sides equal
> $\frac{\kappa}{\sqrt2}$ times $1,-ix,ix,-1$.

**⟨1⟩5. Clockwise heptagon.** Here $\eta=1$ and $U$ does not enter.

> **⟨2⟩1. $c$ is an anyon.** With no defect use bilinearity in the second
> argument. With one defect use $(-1)^{\bar c_eb_m}=\chi(c,b)$ or
> $(-1)^{c_ea_m}=\chi(a,\bar c)$. With two, use
> $\lambda_c^{-2}=(-1)^{c_ec_m}$ and $f=c+d$.
>
> **⟨2⟩2. $c=\sigma^s$ and one of $a,b$ is a defect.** Both orders give
> $R^{\sigma^s\sigma}_{d+b}R^{\sigma^sb}=\chi(b,d)R^{\sigma^s\sigma}_d$. The
> powers of $t^s$ and $s_e$ agree. The rest is
> $(-ix)^{(d+b)_m}(ix)^{b_m}=(-1)^{b_md_m}(-ix)^{d_m}$, checked on two bits.
> For two anyons use $(ix)^{a_m+b_m}\chi(a,b)=(ix)^{(a+b)_m}$.
>
> **⟨2⟩3. Three defects.** The factors $s_e$ cancel by parity. Every
> coset contains one $f$ with $f_m=0$ and one with $f_m=1$. After complex
> conjugation the right side is therefore $\frac12(1+ix(-1)^{y_m+g_m})$, and
> the equation is the case $s_1=s_2=s$ of ⟨1⟩4⟨2⟩3.

**⟨1⟩6. Action.** With $\eta=1$ the only content is
$U(\bar a,\bar b;\bar c)\,U(a,b;c)=1$. This is ⟨1⟩1⟨2⟩1 for anyons and
⟨1⟩1⟨2⟩3 at the other vertices. The cocycle law is $1=1$.

**⟨1⟩7. Invariance of F.** Since every ratio of $F$ to its image is a sign,
the law is
$U(a,b;y)U(y,c;d)\,F^{abc}_d[y,f]=F^{\bar a\bar b\bar c}_{\bar d}[\bar y,\bar f]\,
U(b,c;f)U(a,f;d)$.

> **⟨2⟩1. No defect or one.** For three anyons use the bicharacter in $U$.
> With $\sigma$ first the law is ⟨1⟩1⟨2⟩2. With $\sigma$ last, ⟨1⟩1⟨2⟩2
> and $U(\bar q,\bar p)=U(p,q)$ give it. With leaves $p,\sigma^s,q$, expand
> $u_s(\bar p+q)$ in both orders. The quotient is
> $U(\bar p,q)/U(q,\bar p)=(-1)^{p_eq_e+p_mq_m}$, the ratio of the F entries.
>
> **⟨2⟩2. Two defects.** For $\sigma^s,\sigma^{s'},q$ with $r=\bar y+\bar q$,
> ⟨1⟩1⟨2⟩3 gives $u_{s'}(q)=u_{s\cdot r}(\bar q)$. By ⟨1⟩1⟨2⟩2 the law becomes
> $U(y,q)=U(r,\bar q)$, which follows from ⟨1⟩1⟨2⟩1. For
> $p,\sigma,\sigma$ with $d=p+f$ it becomes $U(\bar p,\bar d)=U(p,f)$, again
> from ⟨1⟩1⟨2⟩1. For $\sigma^s,p,\sigma$ use ⟨1⟩1⟨2⟩2 in both orders. The
> quotient is $U(p,\bar d)^2=(-1)^{p_ed_e+p_md_m}$, the ratio of the F entries.
>
> **⟨2⟩3. Three defects.** Put $s=s_1$. Then $s_2=s\cdot y$ and
> $s_3=s\cdot(y+f)$. By ⟨1⟩1⟨2⟩2 and ⟨1⟩1⟨2⟩3 the quotient of the $U$ factors is
> $$\left(\frac{u_s(y+f)}{u_s(y)u_s(f)}\right)^2=(-1)^{y_ef_e+y_mf_m}.$$
> The last equality is ⟨1⟩1⟨2⟩4. This is the ratio of the F entries.

**⟨1⟩8. Invariance of R.** With $\eta=1$ and $a'$ the image of $a$ on passing
$b$, the law is
$U(\bar b,\overline{a'};\bar c)R^{\bar a\bar b}_{\bar c}=
R^{ab}_cU(\bar a,\bar b;\bar c)$. For two anyons the ratios on both sides are
$(-1)^{a_eb_m+a_mb_e}$. If only $b$ is a defect both sides are
$\lambda_au_s(a)$. If only $a$ is a defect the law is
$u_s(b)^2=(ix)^{b_m-b_e}$, which is ⟨1⟩1⟨2⟩4. For two defects
$U(\sigma^{s'},\sigma^s;\bar c)=u_{s'}(c)=u_s(c)^{-1}$ by ⟨1⟩1⟨2⟩3, and the
same identity finishes.

**⟨1⟩9. QED.** Steps ⟨1⟩2 to ⟨1⟩8 cover the nine families.

The Lean theorem `coherent` proves the same statement by a separate route.
It evaluates every equation on formal sums of powers of $\zeta$ in the
kernel. `Root.same_sound` then transfers equal sums to **every** commutative
ring that has $\zeta$ with $\zeta^8=-1$ and an inverse of
$\zeta^2+\zeta^{14}$. The complex numbers and suitable finite fields are
examples. `seventeen` is one modulo 17.

## B. Two theories, and what F alone cannot decide

**Claim.** The signs $s_e$ and $s_\psi$ are redundant. The sign $\kappa$ is an
invariant. The nontrivial order-two layer exchanges the two values of
$\kappa$. The action cannot be strict, and a solution of the pentagon can fail
to extend to a crossed theory.

**⟨1⟩1.** The vertex gauge listed in `duality_gauge` reverses $s_e$
(`electric_redundant`). Exchanging the names $\sigma^\pm$ followed by the
symmetry gauge $\gamma_\sigma=\kappa$ reverses $s_\psi$
(`fermion_redundant`). Both are entrywise identities.

**⟨1⟩2.** The entry $F^{\sigma\sigma\sigma}_\sigma[1,1]=\kappa/\sqrt2$ changes
under a vertex gauge $G$ by
$G^{\sigma\sigma}_1G^{1\sigma}_\sigma/(G^{\sigma\sigma}_1G^{\sigma1}_\sigma)$,
which is one for strict units. A renaming fixes the vacuum and sends defects
to defects. A symmetry gauge leaves F alone. Thus no combination relates the
two signs (`inequivalent`, over any nonzero ring as above).

**⟨1⟩3.** The layer with $F^{111}=-1$ and $R^{11}=-i$ multiplies
$F^{\sigma\sigma\sigma}$ by $-1$. After the symmetry gauge
$\gamma_{\sigma^\pm}=\mp\kappa$, stacking exchanges the tables with opposite
$\kappa$ at $s_\psi=1$ (`layer_exchanges`). By ⟨1⟩1 the classes at
$s_\psi=-1$ are the same two.

**⟨1⟩4.** Invariance of R at $(e,m)$ gives
$U(e,m)R^{me}=R^{em}U(m,e)$ in every coherent theory (`action_ratio`).
The toric code has $R^{em}=-1$ and $R^{me}=1$. The two U symbols cannot both
be one (`no_strict_action`).

**⟨1⟩5.** The heptagon at $(\sigma,\psi,e)$ contains $R^{\sigma e}$ on both
sides, so F determines $R^{\psi e}$ (`fermion_braiding`). Exchange $e$ and $m$
in F alone. Unitarity and the pentagon survive (`swapped_pentagon`), but the
heptagon now demands $R^{\psi e}=-1$. No R, U or $\eta$ completes this F with
$R^{\psi e}=1$ (`swapped_obstructed`). QED.

This proves that the listed solutions give exactly two classes. It does not
prove that every solution is listed. Completeness is the classification cited
from the paper.

## C. Twists, torus sectors and the gauged theory

Let $d_p=1$ and $d_\sigma=\sqrt2$.

**Claim.** The defect twists are
$\theta_{\sigma^s}=(\sqrt\kappa\,\zeta^{-s_\psi})^s$. Gauging the symmetry gives
nine anyons whose S matrix, twists and fusion multiplicities equal those of an
Ising theory paired with its complex conjugate. The vortex twists are
$\zeta^{\pm1}$ for $\kappa=1$. For $\kappa=-1$ they are $\zeta^{\pm3}$ if
$s_\psi=1$ and $\zeta^{\pm5}$ if $s_\psi=-1$, which gives the same theory up to
names by claim B.

**⟨1⟩1. Twists.** The trace of the exchange of $\sigma^s$ with itself is
$t^s(1-ix)=\sqrt2\,t^s\omega^{-x}$. Divide by $d_\sigma$ (`twist_trace`).

**⟨1⟩2. Ribbon law** (`ribbon`).
$R^{ba'}_cR^{ab}_c\,\theta_a\theta_b=\theta_c\,U_{gh}(a,b;c)$.

> **⟨2⟩1.** For two anyons this is ⟨1⟩1⟨2⟩1 of claim A.
>
> **⟨2⟩2.** For one defect,
> $\theta_{\sigma^{s\cdot p}}/\theta_{\sigma^s}=(\kappa\omega^x)^{|p|}$. This
> cancels the first factor in $u_s$ up to $s_e^{|p|}$. Both sides are
> $\theta_{\sigma^s}s_e^{|p|}(ix)^{p_m}\lambda_p^{-1}$, or the same with
> $\bar p$ in the exponent for the other order.
>
> **⟨2⟩3.** For two defects $U_0=1$, and $t\sqrt\kappa\,\zeta^{-s_\psi}=\kappa$.
> The left side is $(-ss')^{c_m}$, which equals $\theta_c$.

**⟨1⟩3. Links.** Let $S_{ab}$ be the Hopf link divided by the total dimension
two. If both charges survive the passage, then

$$S_{pq}=\tfrac12(-1)^{p_eq_m+p_mq_e},\quad
S_{1\sigma}=\tfrac1{\sqrt2},\quad S_{\psi\sigma^s}=-\tfrac{x}{\sqrt2},\quad
S_{\sigma^s\sigma^s}=0,\quad S_{\sigma^s\sigma^{-s}}=1.$$

Each follows from one or two channels of the $R$ table. The four blocks have
orthonormal rows and satisfy $TSTST=S$ (`sector_orthonormal`, `sector_word`).

**⟨1⟩4. Gauged charges.** They are $1^\pm$, $\psi^\pm$, $\{e,m\}$ and
$(\sigma^s)^\pm$. The sign is the value of a character on the generator. Send

$$1^+\mapsto(1,1),\quad 1^-\mapsto(\psi,\psi),\quad
\psi^{\pm s_\psi}\mapsto(1,\psi),(\psi,1),\quad \{e,m\}\mapsto(\sigma,\sigma),$$
$$(\sigma^+)^\pm\mapsto(1,\sigma),(\psi,\sigma),\qquad
(\sigma^-)^\pm\mapsto(\sigma,1),(\sigma,\psi).$$

> **⟨2⟩1.** This is a bijection onto pairs of Ising charges
> (`layers_bijective`). The vortex twists are $\theta_{\sigma^-}$ on the left
> and $\theta_{\sigma^+}$ on the right. They are inverse. A negative character
> multiplies a defect twist by $-1$, matching an added fermion.
>
> **⟨2⟩2.** The gauged S entry is half the sum of the links over both orbits,
> weighted by each character at the grade of the other charge. By ⟨1⟩3,
> two charges among $1^\pm,\psi^\pm$ give $\frac14$. Against $\{e,m\}$ they give
> $\frac12$ for $1^\pm$ and $-\frac12$ for $\psi^\pm$. The orbit $\{e,m\}$ with
> itself gives $0$. A charge $p^\pm$ and a defect give
> $\pm\frac{\sqrt2}4$, with an extra $-x$ for $p=\psi$. Two defects of
> opposite sign give half the product of their characters, and two of equal
> sign give zero. These are the products of entries of
> $\frac12\left(\begin{smallmatrix}1&\sqrt2&1\\\sqrt2&0&-\sqrt2\\1&-\sqrt2&1\end{smallmatrix}\right)$.
>
> **⟨2⟩3.** The multiplicity of three gauged charges is the dimension of the
> invariant vertices, $\frac12\sum_k\operatorname{tr}U_k$ weighted by the
> characters. The kernel compares all 729 averages with the products of Ising
> multiplicities for each sign choice (`gauged_is_ising_pair`).

**⟨1⟩5. Consequences.** One Ising layer satisfies $S^2=1$, Verlinde's formula
and $TSTST=\zeta^vS$ if its vortex twist is $\zeta^v$ for the values of $v$
above. The two phases cancel. Products of these equations give $S^2=1$,
$TSTST=S$ and Verlinde's formula for the pair (`pair_modular`). With both
characters the vortex twists are $\zeta^{\pm1},\zeta^{\pm7}$ for $\kappa=1$ and
$\zeta^{\pm3},\zeta^{\pm5}$ for $\kappa=-1$ (`vortex_twists`), so the two gauged
theories differ. QED.

Lean avoids division in ⟨2⟩3. It states that twice the multiplicity equals
the sum of traces. In a ring of characteristic $q$ this equation holds modulo
$q$. Over the complex numbers it determines the integer.

## Exactness of the Rust computation

`Number` stores $2^{-n}\sum_{j<8}c_j\zeta^j$ with $c_j$ in `i128`. The powers
$\zeta^0,\dots,\zeta^7$ are independent over $\mathbb Q$ because $X^8+1$ is
irreducible. After common factors of two are removed, equality of coordinates
is equality of complex numbers.

Input entries of F have $|c_j|\le2^{16}$ and $n\le16$. A product of two
numbers bounded by $A$ and $B$ is bounded by $8AB$, so three factors are at
most $2^{54}$. Aligning denominators adds at most 48 bits. A sum over fewer
than $2^{24}$ channels fits in `i128`. This channel bound is automatic on
32-bit and 64-bit targets. For $r$ charges the admissibility table has
$r^3$ entries and the F table includes at least one entry per triple, since
all products are nonempty. No core law multiplies more than three F entries,
and multiplication by a phase only rotates the coordinates. The raw `Number`
operators outside the bounded verifier panic on arithmetic overflow.

R, U and $\eta$ are restricted to sixteenth roots of unity. This loses
nothing for unitary scalars in $\mathbb Z[\frac12,\zeta]$. There is one prime
above two and conjugation fixes it. An element of modulus one therefore has
valuation zero there and is an algebraic integer. All its conjugates have
modulus one, so it is a root of unity by Kronecker's theorem.

## What was checked, and by what

| Statement | Lean kernel | Rust |
|---|---|---|
| Nine coherence families, eight sign choices | `coherent` | exact, with counts above |
| Redundant signs | `electric_redundant`, `fermion_redundant` | exact equality of tables |
| $\kappa$ is an invariant | `inequivalent` | random gauges |
| Layer exchange | `layer_exchanges` at $s_\psi=1$ | $s_\psi=1$, $s_e=1$ |
| Failure of the heptagon with a valid pentagon | `swapped_obstructed` | 92 failures in each direction at $\kappa=1$ |
| Twists, ribbon, sectors, gauged data | claim C | exact |
| Charge conjugation $S^2=C$ on sectors | not proved | exact |
| Symmetries that fix all anyons, nontrivial $\eta$ | not covered | `toric_unpermuted`, tests |
| Other groups | not covered | group layers for $\mathbb Z_3$ and $S_3$ |

For both values of $\kappa$ the Rust tests reject every change of sign in a
single admissible entry of F, R, U or $\eta$. They repeat the laws over prime fields and
compare the tables with a separate transcription in floating point. Random
vertex and symmetry gauges must preserve every law. These are tests on finite
inputs. The proofs are claims A to C and the Lean theorems.

## Limits

- Fusion is multiplicity free, F entries lie in $\mathbb Z[\frac12,\zeta]$ and
  the charge 0 is a strict unit. Other gauges must be brought to this form.
- Lean fixes the duality fusion rules and uses transposes in the unitarity
  law. F is real here, so its blocks are unitary under any embedding of the
  ring into $\mathbb C$ with $\zeta$ on the unit circle.
- The Rust sector code needs an abelian group. Gauging needs a group of order
  two.
- Agreement of the Rust and Lean tables rests on the formulas on this page
  and on both passing the same laws. No theorem relates the two programs.
- The verifier decides whether given data are coherent. It does not search
  for solutions, decide gauge equivalence or compute the obstruction groups.
- Defects are treated algebraically. No lattice model is derived here.

## Reproduce

```sh
cargo run --example crossed
cargo test --test crossed
cd lean && lake build Canon.CrossedGauge Canon.CrossedGauging
```
