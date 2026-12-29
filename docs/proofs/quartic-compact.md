# Certifying compact curvature bases

**Module** [Canon.Quartic.Complete](../../lean/Canon/Quartic/Complete.lean).
Local names below are in `Canon.Quartic.Compact`. The program is
`quartic-compact`, with its loop in
[Replay](../../lean/Canon/Quartic/Replay.lean). Diagrams, moves and labels come
from the [atlas checker](quartic-check.md), whose names are in
`Canon.QuarticCheck`.

A row gives a diagram, its symmetry order $A$, a dimension $d$ and $d$
elements $(r,a,b,h)$. This is the output of `quartic basis N`. The checker
wires up the diagram, finds its symmetries and labels the frequency words. It
then reads the elements off these labels and compares them with the row.

## Statement

**Contractions.** A perfect matching $N$ of the $4n$ slots is a complete
contraction of $n$ curvature tensors. The slots of the tensor at position $v$
are the indices of $R_{abcd}$. A functional $f$ gives a rational number to
every matching. It *respects the curvature relations* (`Curved`) when

- **R1** renaming the tensors does not change $f$,
- **R2** exchanging the first two slots of one tensor changes the sign,
- **R3** exchanging the two pairs of slots of one tensor does not change $f$,
- **R4** at each tensor $R_{abcd}+R_{acdb}+R_{adbc}$ has value zero.

These functionals are the dual of the rational combinations of contractions
modulo the same relations. So statements about all $f$ are statements about
this quotient.

**Elements.** Let $\omega^2+\omega+1=0$ and $\mathrm{Tr}(x+y\omega)=2x-y$. For a
word $r$ put $e_v=-1$ if digit $v$ of $r$ is set and $e_v=1$ otherwise. For
$x\in(\mathbb Z/3)^n$ let $M_x$ be the contraction obtained from $M$ by reading the
slots at $v$ in the order $abcd$, $acdb$ or $adbc$ for $x_v=0,1,2$
(`act (spin x) M`). The element $(r,a,b,h)$ along $M$ is the combination
$$
\frac{1}{3^n2^h}\sum_x \mathrm{Tr}\bigl((a+b\omega)\,\omega^{-\sum_v e_vx_v}\bigr)\,M_x .
$$
This is `Element.on`, and `Element.on_eq` is this formula.

**Prove** that the following hold if every row is accepted and the coverage
test succeeds (`complete_sound`).

- **P1** Row $i$ wires up a diagram $M_i$ with symmetry order $A_i$, and every
  contraction is equivalent to exactly one $M_i$ (`Complete`).
- **P2** For any rational numbers $q_{ij}$ exactly one $f$ that respects the
  relations takes the value $q_{ij}$ on element $j$ of row $i$
  (`Complete.basis`). So the elements are a basis.
- **P3** Every contraction is a unique rational combination of the elements
  modulo the relations (`Complete.reduce`).
- **P4** The dimension of the space is $\sum_i d_i$ (`Complete.dimension`).

The converse is not proved. The checker may reject a correct basis, for
example one with other multipliers or in another order.

## The algorithm

⟨1⟩7 of the [atlas proof](quartic-check.md) gives generators $S$ of
$\mathrm{Aut}(M)$ and its order. ⟨1⟩11 there labels each word $e$ with a root
$\rho(e)$ and an exponent $t(e)$, marks some roots as dead and checks all
arrows. `checkRow` uses these same objects. Visit the roots $r$ that are not
dead in increasing order. Let $\bar r=2^n-1-r$ be the complement and
$p=\rho(\bar r)$ (`block`).

| Case | Elements |
|---|---|
| $p<r$ | none |
| $p=r$, $k=t(\bar r)$, $n$ even | $(r,\lambda,1)$ with $\lambda=\omega^{-k}$ |
| $p=r$, $k=t(\bar r)$, $n$ odd | $(r,\lambda,1)$ with $\lambda=(1+2\omega)\,\omega^{-k}$ |
| $p>r$ | $(r,1,0)$ and $(r,\omega,0)$ |

Accept if the order, the number of roots that are not dead, the length of the
list and the list itself agree with the row.

This pass visits each word once. The older `verifyBasis` scans all $2^n$ words
again for each root.

## One diagram

Fix $M$ and call $f:(\mathbb Z/3)^n\to F$ *signed invariant* (`Riemann`) when its sum
over the three values at any one vertex is zero and
$f(gx)=\mathrm{sgn}(g)f(x)$ for all $g\in\mathrm{Aut}(M)$. Here
$\mathrm{sgn}(g)$ is the product of the signs of the slot permutations
(`parity`, `odd_inversions`). Put $\chi_e(x)=\omega^{\sum_v e_vx_v}$.

**⟨1⟩1. The coefficients are explicit** (`analyse_synth`, `synth_analyse`).
If $f=\sum_e c_e\chi_e$ then $\hat f(e):=\sum_x\omega^{-\sum_v e_vx_v}f(x)=3^nc_e$.
Every $f$ with zero vertex sums has this form.

> **⟨2⟩1.** Induct on $n$. The sum over the last digit of $x$ is $3$ for equal
> last digits of the two words, and $1+\omega+\omega^2=0$ otherwise.
>
> **⟨2⟩2.** Existence of the $c_e$ is ⟨1⟩8 of the atlas proof.
>
> **⟨2⟩3.** For rational $f$, conjugation gives
> $\hat f(\bar e)=\overline{\hat f(e)}$ (`spectrum_conj`).

**⟨1⟩2. The atlas labels also serve signed functions** (`riemann_twist`,
`signed_sound`). Let $|e|$ be the number of set digits of $e$. Then
$\sum_e c_e\chi_e$ is signed invariant iff $\sum_e(-1)^{|e|}c_e\chi_e$ is
invariant without the sign.

> **⟨2⟩1.** A move $g$ takes $\chi_e$ to a power of $\omega$ times
> $\chi_{g^*e}$, and $|g^*e|\equiv|e|+\mathrm{parity}(g)$ modulo two
> (`digits_pull`).
>
> **⟨2⟩2.** Hence the sign in the invariance condition cancels against the
> factors $(-1)^{|e|}$ and $(-1)^{|g^*e|}$ (`synth_signed`).
>
> **⟨2⟩3.** So $c'_e=(-1)^{|e|}c_e$ obeys every label:
> $c'_e=\omega^{t(e)}c'_{\rho(e)}$, and $c'_r=0$ at a dead root. This is ⟨2⟩1
> in ⟨1⟩11 of the atlas proof.

**⟨1⟩3. The signed rational space has dimension $d$** (`riemann_rational`).
By ⟨1⟩2 the change of sign is a linear bijection between both spaces over
$\mathbb Q(\omega)$ (`riemann_dim`, `transfer`). The atlas checker gives the
dimension of the other space. The relations have rational coefficients, so the
dimension over $\mathbb Q$ is the same.

**⟨1⟩4. $d$ functionals with no common zero are coordinates** (`coordinates`).
Let $V$ have dimension $d$, and let $t_1,\dots,t_d$ be linear functionals such
that only $f=0$ in $V$ has all $t_i(f)=0$. Then the values $t_i(f)$ can be
prescribed and determine $f\in V$.

> **⟨2⟩1.** Given values $q$ and a basis $b_j$ of $V$, the $d$ equations
> $a_0q_i+\sum_ja_jt_i(b_j)=0$ in $d+1$ unknowns have a nonzero solution.
>
> **⟨2⟩2.** If $a_0=0$ then $\sum_ja_jb_j$ is a common zero, so all $a_j$
> vanish. This is a contradiction. So $f=-a_0^{-1}\sum_ja_jb_j$ has the values
> $q$. The hypothesis gives uniqueness.

**⟨1⟩5. The listed elements have no common zero** (`elements_free`). Let $f$ be
rational and signed invariant, and let all listed elements vanish on $f$.
Then $f=0$.

> **⟨2⟩1.** An element vanishes on $f$ iff $\mathrm{Tr}((a+b\omega)\hat f(r))=0$
> (`value_spectrum`, `value_zero`).
>
> **⟨2⟩2.** Show $\hat f(r)=0$ for all roots by strong induction on $r$. For
> dead roots use ⟨1⟩2. Otherwise consider the three cases of the table.
>
> > **⟨3⟩1. $p<r$.** By induction $\hat f(p)=0$. By ⟨1⟩2 $\hat f(\bar r)=0$, and
> > by ⟨1⟩1 $\hat f(r)=\overline{\hat f(\bar r)}=0$.
> >
> > **⟨3⟩2. $p=r$.** Put $z=\hat f(r)$. As $|r|+|\bar r|=n$, steps ⟨1⟩1 and
> > ⟨1⟩2 give $\bar z=(-1)^n\omega^kz$. Since
> > $\overline{1+2\omega}=-(1+2\omega)$, the number $\lambda z$ is its own
> > conjugate. So it is rational and $0=\mathrm{Tr}(\lambda z)=2\lambda z$
> > (`multiplier_free`).
> >
> > **⟨3⟩3. $p>r$.** $\mathrm{Tr}(z)=\mathrm{Tr}(\omega z)=0$ gives $z=0$
> > (`pair_free`).
>
> **⟨2⟩3.** By ⟨1⟩2 all other coefficients are multiples of those at the roots.
> So $\hat f=0$, and $f=0$ by ⟨1⟩1.

**⟨1⟩6. An accepted row has a basis along its diagram** (`checkRow_sound`,
`Claim.Holds`). The checker compared the number of elements with $d$. Apply
⟨1⟩4 to the space in ⟨1⟩3 with ⟨1⟩5. The generators and labels in ⟨1⟩3 and
⟨1⟩5 are the ones computed for this row. The same row passes the atlas
checker.

## All contractions

**⟨1⟩7. A functional that respects the relations gives a signed invariant
function on each diagram** (`Curved.riemann`). It is
$f_M(x)=f(M_x)$ (`along`).

> **⟨2⟩1.** Call a move *pair preserving* if it maps the split $ab|cd$ to
> itself at every tensor. Such a move changes $f$ by its sign
> (`Curved.keeps`).
>
> > **⟨3⟩1.** At one tensor there are eight such slot permutations. Each is a
> > product of at most four of the exchanges in R2 and R3. The kernel checks
> > the finite list.
> >
> > **⟨3⟩2.** Induct on the tensors, then split off a renaming and use R1.
>
> **⟨2⟩2.** Let $s_x$ be the move with $M_x=s_xM$, and let
> $g\in\mathrm{Aut}(M)$. Then $h=s_{gx}\,g\,s_x^{-1}$ takes $M_x$ to $M_{gx}$. It is
> pair preserving, since $s_x$ takes the split numbered $x_v$ to $ab|cd$. Its
> sign is $\mathrm{sgn}(g)$, because the slot cycles in $s_x$ are even.
>
> **⟨2⟩3.** The three values at one vertex are related by the slot cycle. Their
> sum is zero by R4.

**⟨1⟩8. Signed invariant functions on representatives extend uniquely**
(`glue_curved`, `glue_along`, `curved_ext`). Let each contraction be equivalent
to exactly one $M_i$, and let $h_i$ be signed invariant on $M_i$.

> **⟨2⟩1.** If $N=gM_i$ put $f(N)=\mathrm{sgn}(g)\,h_i(g^{-1}0)$. Another choice
> of $g$ differs by an element of $\mathrm{Aut}(M_i)$, which changes both
> factors by the same sign (`glue_eq`).
>
> **⟨2⟩2.** A pair preserving move fixes the choice $0$. This gives R1 to R3.
> The slot cycle at $v$ changes the choice at $v$ only. This gives R4, as zero
> vertex sums are preserved by $g^{-1}$ (`Bianchi.carry`).
>
> **⟨2⟩3.** Taking $g=s_x$ gives $f_{M_i}=h_i$.
>
> **⟨2⟩4.** By ⟨2⟩1 of ⟨1⟩7 any $f$ that respects the relations satisfies the
> formula in ⟨2⟩1 (`Curved.transport`). So the $h_i$ determine $f$.

**⟨1⟩9. P1.** The atlas theorem gives representatives $M'_i$ with the edge
counts of the rows. Equal edge counts give equivalent diagrams
(`same_of_triangle`). So the diagrams $M_i$ wired up by the checker also
represent each contraction exactly once. This step is needed because the
elements refer to the slots of $M_i$ and not only to its class.

**⟨1⟩10. P2.** Use ⟨1⟩6 to find the $h_i$ with the prescribed values and extend
them by ⟨1⟩8. For uniqueness use ⟨1⟩7 and the uniqueness in ⟨1⟩6 and ⟨1⟩8.

**⟨1⟩11. P3 and P4** (`Coordinates.expand`, `Coordinates.dim`). By P2 there are
functionals $f_{ij}$ that are one on element $(i,j)$ and zero on the others. A
contraction $N$ has the coefficients $f_{ij}(N)$. The $f_{ij}$ are a basis of
the functionals, and their number is $\sum_id_i$.

**⟨1⟩12. Files** (`checkLines_append`, `accepted`). Checking a list of lines in
batches is the same as checking it at once. If all lines pass, then all lines
parse and the parsed rows satisfy ⟨1⟩6. With the coverage test P1 to P4
follow. QED.

## Checked by the kernel

These cases need no compiled code.

- [CompactSmall](../../lean/Canon/Quartic/CompactSmall.lean). The row
  `1 2 8 1 0 1 2 1` is a basis at degree one (`basis_one`). Seven claims with a
  wrong root, multiplier, factor, length, dimension or order are rejected. So
  are a missing and a repeated diagram.
- [CompactSquares](../../lean/Canon/Quartic/CompactSquares.lean). The three
  squares are a basis at degree two (`basis_two`, `quadratic`).

## Tests

[quartic_compact.py](../../tests/quartic_compact.py) contains an oracle that
uses R1 to R4 only. It has no frequency action, symmetry group or label.

- At degrees 1 to 3 it writes down the relations for all 3, 105 and 10,395
  contractions and solves them over the rationals. It expands each exported
  element by the formula above. The elements are independent modulo the
  relations and their number is the dimension of the quotient.
- It takes up to 60 random contractions of each of these degrees and checks
  that the output of the Rust `reduce` is an identity in the quotient. It also
  checks each printed binary expansion.

It then checks exports through degree 7, also with the rows in random order.
At degrees 1 to 6 it damages single rows with a fixed random seed. The cases
change roots, multipliers, factors, orders, edges and dimensions. They exchange,
repeat and drop elements, use the elements of another diagram of the same
dimension, drop and repeat rows, and break the text. Each case must fail for the
stated reason.

## What a run relies on

An accepted run is evidence for P1 to P4 about its input. Beyond the theorems
it relies on the following.

- Lean's compiler, runtime, C compiler and GMP execute the definitions
  faithfully.
- `stream` reads the file correctly, checks every batch, joins the results and
  prints the totals. It has no proof. The parser `parse` is an ordinary Lean
  definition and `accepted` refers to its result. No theorem says that it reads
  the decimal format as described.
- The operating system and the hardware work.

It does not rely on the Rust producer. The tests above are the only evidence
that Rust's `reduce` and `expand` agree with the elements defined here.

**Outside Lean.** Lean proves P1 to P4 for the formal relations R1 to R4. Two
statements about tensors on a manifold are on paper only.

- *The relations hold.* Contract $n$ copies of an algebraic curvature tensor
  with a metric. Renaming summation indices gives R1. The symmetries of the
  tensor give R2 to R4. So every identity in P3 holds for these scalars in every
  dimension and signature.
- *There are no others in high dimension.* In a fixed dimension further
  identities hold, for example from antisymmetrising over too many indices.
  They are absent when the dimension is large compared with $n$. This is the
  second fundamental theorem for the orthogonal group.

Derivatives, free indices and orientation tensors are not covered.

## Reproduce

```sh
cargo build --release --locked --example quartic
(cd lean && lake build quartic-compact Canon.Quartic.CompactSquares)
target/release/examples/quartic basis 9 > target/bases
LEAN_NUM_THREADS=2 lean/.lake/build/bin/quartic-compact 9 target/bases
python3 tests/quartic_compact.py lean/.lake/build/bin/quartic-compact \
    target/release/examples/quartic
```

The program reads standard input when no file is given. It prints one line on
success. Otherwise it prints the reason with the line number and returns
status 1.

## Completed runs

Each export was accepted in full, with `LEAN_NUM_THREADS=2`.

| Degree | Diagrams | Elements | Wall time (s) | Processor time (s) | Peak memory (MiB) | Runs |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 654 | 2,246 | 0.21 to 0.29 | 0.34 to 0.37 | 14 | 3 |
| 8 | 2,705 | 16,396 | 1.07 to 1.40 | 2.06 to 2.24 | 16 | 3 |
| 9 | 12,587 | 150,728 | 3.27 to 4.67 | 6.15 to 8.94 | 18 to 20 | 3 |
| 10 | 67,902 | 1,677,445 | 37.29 | 71.50 | 21 | 1 |

Degrees 0 to 6 were accepted as well. On the degree 8 file one run of the older
`quartic-basis` took 19.88 s.

Degrees 7 to 9 ran at revision `a141544`. Degree 10 ran at `7fd8c31`. Later
revisions keep `checkRow` and change the loop that reads the file. The input
at degree 10 had 23,693,882 bytes and SHA-256
`63ccdf5d5d3a10d2459ae97d1f86ffc1e79666e4848d5f0f5732bd9aa4234a92`. The producer
wrote it in 1.93 s.

The host was a laptop with an Intel Core i7-1365U, 12 hardware threads, 30 GiB
of memory and Lean 4.37.1. Other jobs kept the load average between 12 and 15.
In a later series of four the same program took between 3.95 and 8.66 s at
degree 9. So these are single observations under load and not benchmarks.
