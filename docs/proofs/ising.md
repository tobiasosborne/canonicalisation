# The Ising pentagon in the kernel

[Canon.Ising](../../lean/Canon/Ising.lean) · [Crossed coherence](../../src/crossed.rs)

**Assume** a skeletal multiplicity-free unitary fusion presentation with
strict unit $1$, $\psi^2=1$, $\psi\sigma=\sigma\psi=\sigma$ and
$\sigma^2=1+\psi$. Use the ordered pair of channels $(1,\psi)$.
Take the fixed-species associator of
[Barkeshli et al., equations 611–617](https://arxiv.org/pdf/1410.4540#page=85).
The $F^{\sigma\sigma\sigma}_\sigma$ block is
$\kappa\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)/\sqrt2$
with $\kappa=\pm1$. The scalar entries for
$(\psi,\sigma,\psi;\sigma)$ and $(\sigma,\psi,\sigma;\psi)$ are $-1$.
Every remaining admissible scalar is $1$. The scalar blocks are unitary
and the two rows in the displayed block have norm one and inner product
zero. We use normalised vertex gauges fixing the unitors.

**Claim** Both tables satisfy exactly 136 scalar pentagon checks. Reversing
the bottom right sign spoils 12. The two tables remain distinct under the
declared gauges. Tensoring by the trivial-associator pointed $\mathbb Z_2$
factor gives 2176 checks. No fibre functor to finite dimensional vector
spaces exists. The multiplicities of any power of $\sigma$ have closed forms.

**⟨1⟩1. Enumerate the matrix elements.** Read the leaves as $a,b,c,d$.
Fix the left path $ab\to e,ec\to f,fd\to t$ and the right path
$cd\to g,bg\to h,ah\to t$. Every such tuple contributes one equation by
multiplicity freeness. The nested lists generate precisely these tuples
by repeated membership in a concatenation followed by the last filter
(*mem_cells*). The kernel evaluates length and distinctness to 136 and
true (*cells_exact*).

**⟨1⟩2. Compare the paths.** Write $F(a,b,c;t;l,r)$ with row $l$ and
column $r$.

> **⟨2⟩1.** The short path passes through $(ab)(cd)$. It gives zero
> unless $eg\to t$, then gives the product
> $F(e,c,d;t;f,g)F(a,b,g;t;e,h)$.
>
> **⟨2⟩2.** On the long path, sum over $bc\to j$ with $aj\to f,jd\to h$.
> The contribution is
> $F(a,b,c;f;e,j)F(a,j,d;t;f,h)F(b,c,d;h;j,g)$.
> These are the only internal choices left by ⟨1⟩1.
>
> **⟨2⟩3.** Store twice each entry as $x+y\sqrt2$ in integer coordinates.
> Multiplication expands with $(\sqrt2)^2=2$. Double the short product
> once more to compare both sides at scale eight. Coordinate equality
> is exact by irrationality of $\sqrt2$.
>
> **⟨2⟩4.** By ⟨2⟩1–3, filtering unequal pairs selects precisely the
> failed cells (*failures_exact*). Kernel reduction proves the empty
> list for both signs (*pentagon*) and length 12 for each mutated list
> (*corruption*). Distinctness follows from ⟨1⟩1.

**⟨1⟩3. Lift the result.** For the product with the pointed factor choose
one extra bit per leaf. The bits on $e,f,g,h,t$ are forced by XOR and
the two expressions for the total coincide (*bits_forced*). The short
intermediate condition then holds automatically in this factor and the
long path has just the bit $b\oplus c$ on $j$ (*intermediate*).
Every entry therefore reduces to its value in ⟨1⟩2, with all sixteen
leaf choices distinct and exhaustive (*extensions_exact*, *product_count*).
This proves the product pentagon. Crossed braiding requires further data.

**⟨1⟩4. Distinguish the gauges.** Write phases additively. A vertex change
contributes $u(a,b,l)+u(l,c,t)-u(b,c,r)-u(a,r,t)$.
Each internal vertex in ⟨1⟩2 cancels with the opposite occurrence,
leaving identical endpoint phases for both paths and every $j$
(*short_shift*, *long_shift*). At $(\sigma,\sigma,\sigma;\sigma;1,1)$
the repeated vertex cancels and the two unit phases vanish
(*indicator_invariant*). With arbitrary nonzero vertex rescalings the
extra factor $F(a,1,a;1;a,a)$ cancels the two remaining unit factors
for any self-dual $a$ (*zigzag*, in additive group notation).
It equals one on both displayed tables. The corrected scalar's phase is $\kappa$ (*distinct*), the
Frobenius–Schur indicator in the
[unitary convention of Teo et al., equation A7](https://arxiv.org/pdf/1503.06812#page=60).
Multiplying the all-odd block by $-1$ interchanges the signs (*stack_exact*).
This is stacking the degree-three parity cocycle. It cannot be a
normalised basis change by the same invariant.

**⟨1⟩5. Count channels and obstruct a fibre functor.** Multiplication by
$\sigma$ sends multiplicities $(a,b,c)$ to $(c,c,a+b)$. Starting with
$(1,0,0)$ gives $(0,0,1)$ at one defect. Two further steps double the
last component of a pure odd power. Thus at $2n+1$ it is $2^n$ and
at $2n+2$ both even components equal $2^n$ (*odd*, *even*, *million*).
A tensor functor as claimed would preserve direct sums, unit and product,
hence assign natural dimensions $p^2=1$ and $s^2=1+p$ to $\psi,\sigma$.
The first forces $p=1$. The second is impossible since $s\le1$ or $s\ge2$
(*no_dimension*). Together with ⟨1⟩1–4 this proves the claims. QED.

The kernel checks the integer model, path coverage and algebraic identities.
The interpretation of the indicator, the functor-to-dimensions implication
and the correspondence between Rust and Lean are mathematical arguments or
implementation tests, outside the kernel computation.

## Deriving the table from the pentagon

[Reduced classification](../../lean/Canon/IsingClass.lean) ·
[Gauge reduction and eleven equations](fusion.md#d-the-ising-fusion-rules)

**Assume** a commutative coefficient ring and the strict-unit, three-symbol
normalisation of claim D in the fusion proof. Write the eleven remaining
coordinates as in *Reduced.Parameters*, with $t,u,v,z$ the matrix entries
in row order and $r,s$ the two values for $\sigma\sigma\psi$.

**Claim** The complete scalar pentagon is equivalent to the table
*solution* at $t$ with $2t^2=1$ (*classification*).

**⟨1⟩1. Necessity.** The kernel instantiates the eleven cells in claim D
directly in the two paths (*forced*). The first six give
$p=w=\gamma=1$, $q=\beta$, $s=r$, $r^2=1$. The next three give
$v=t$, $t=ur$, $z=\beta u$. Thus $u=rt$. The last two give
$1=(1+r)t^2$ and $0=(1+rq)t^2$. Multiply the first by $r-1$ to get
$r=1$ without assuming a domain. Now $2t^2=1$, so $t$ is a unit.
It follows that $q=\beta=-1$. This determines every entry.

**⟨1⟩2. Sufficiency.** Send the integer pair $(x,y)$ of the positive
table to $x+2ty$. This respects multiplication since $(2t)^2=2$,
and addition by distributivity (*eval_times*, *eval_plus*). The image
of each doubled entry is twice its value at $t$ (*eval_entry*).
The image of either path is eight times the corresponding path in
the ring, by induction over the intermediate list on the long side
(*eval_short*, *eval_long*). The integer identity proved above transfers.
Cancel two three times using the inverse $t^2$ (*cancel_two*,
*sufficient*). QED.

The passage from arbitrary invertible F blocks to the reduced presentation
is the analytic gauge argument in claim D. The two directions after fixing
that gauge are kernel theorems.
