# Checking the maps between symmetry data

[Conversions](../../src/category.rs) ·
[Lean](../../lean/Canon/Category.lean) ·
[Integration tests](../../tests/category.rs)

**Assume** skeletal multiplicity-free data in the conventions of the
[fusion proof](fusion.md), [pointed proof](pointed.md) and
[crossed proof](crossed.md). Fix charge labels and a group $G$.
A crossed table uses $\zeta=\exp(2\pi i/16)$ and dyadic coordinates
$c_0,\ldots,c_7$ on its powers. The fusion target uses
$\mathbb Q(\sqrt2,i)$. Rechecking the crossed coherence laws remains a
separate operation.

**Claim** The three forgetful maps preserve the indicated data and the
pullback of a pointed associator preserves the pentagon. Forgetting a
stacked crossed layer gives the same F-symbols as twisting the underlying
fusion system by the layer's associator whenever both conversions succeed.

**⟨1⟩1. Forget to projective transporters.** Let $\rho$ be the action on
charges. Then $xg=\rho(g^{-1})x$ is a right action by the inverse product
identity (*pull*). With this convention the fractionalisation equation on
$x,g,h,k$ is the equation $d_2\eta=0$ of the pointed proof.
The identity slots vanish in turns. A root $\zeta^a$ maps to $a/16$
modulo one, preserving products by addition. A symmetry gauge $\gamma$
adds
$\gamma(x,gh)-\gamma(x,g)-\gamma(xg,h)=d_1(-\gamma)(x,g,h)$
(*symmetry_gauge*). Thus *symmetry_module* gives the action groupoid
and the indicated projective data. Its own rephasings need not preserve
all remaining crossed data.

**⟨1⟩2. Forget to fusion.** Keep every channel and copy the F entries.

> **⟨2⟩1.** The even basis vectors span the target subfield. Indeed
> $\zeta^4=i$, $\zeta^2=(1+i)/\sqrt2$ and $\zeta^6=(-1+i)/\sqrt2$.
> Hence the four even coefficients $a,b,c,d$ give real part
> $a+(b-d)\sqrt2/2$ and imaginary part $c+(b+d)\sqrt2/2$.
> Clearing the factor two gives injective integer coordinates
> (*coordinates_injective*). All share the original dyadic denominator.
>
> **⟨2⟩2.** The eight powers are independent over the rationals by
> irreducibility of $X^8+1$ (translate by one and apply Eisenstein at two).
> Thus any nonzero odd coefficient is outside this target. The conversion
> rejects it. The input bound $|c_i|,2^s\le2^{16}$ for integer numerators
> and denominator leaves room for all displayed sums and shifts.
>
> **⟨2⟩3.** Every retained coordinate is therefore identical in the two
> fields. The same sums and products give the same scalar pentagons.
> The toric-code order $(1,\psi,\sigma_+,e,m,\sigma_-)$ reads crossed
> positions $(0,3,4,1,2,5)$ (*label_bijection*). This conversion preserves
> admissibility by construction. The tests compare every entry and both
> channel tables for all eight supplied sign choices.

**⟨1⟩3. Read a pointed layer.** Require exactly one object per grade.
The product of two objects is nonempty because associating the second
with its dual contains the unit. It has only the charge of the product
grade by grading and multiplicity freeness. Thus both intermediate labels
and the output of a triple are determined. Reading these F entries in
grade order gives the pointed associator. The implementation converts
sixteenth roots exactly and checks normalisation and the whole pentagon.

**⟨1⟩4. Pull back a cocycle.** Require a grade for every simple and
$|c|=|a||b|$ at every vertex $ab\to c$. Multiply each F block by
$\omega(|a|,|b|,|c|)$. This scalar is nonzero, so blocks remain invertible.
In additive notation the short and long phases are respectively

$$
\omega(ab,c,d)+\omega(a,b,cd),\qquad
\omega(a,b,c)+\omega(a,bc,d)+\omega(b,c,d)
$$

where letters now denote grades. Every long-path term has the same
phase since the grade of every channel of $bc$ equals the product.
Equality follows from $d_3\omega=0$ (*twist*). For a product of three
binary characters the equivalent XOR identity is *cup*. Rational turns
in this adapter must have denominator dividing eight, the roots available
in the target. An unsupported phase or failed grading gives an error.

**⟨1⟩5. Compare the routes.** Stacking multiplies the original F entry by
the unique layer entry indexed by the grades. By ⟨1⟩2–4 this is precisely
the pullback value in the fusion field. Both routes use the same channel
table. By ⟨1⟩1–4 the claims follow. QED.

The [tests](../../tests/category.rs) include all eight combinations of the
three Klein cocycles $x^3,s^3,xs^2$. Their restrictions to the three cyclic
subgroups are distinct, since the nonzero generators give the three
independent evaluations $(1,0,1),(0,1,1),(0,0,1)$ on the corresponding
basis cocycles. These values are gauge invariant by the parity obstruction
in the pointed proof. No classification of every graded extension follows
from this test. A corrupted R-symbol passes through the fusion forgetful
map unchanged and fails the crossed verifier.

## Proof coverage for the fusion algorithms

[Diagonal gauge model](../../lean/Canon/FusionGauge.lean) ·
[Space and dimension model](../../lean/Canon/FusionSpace.lean)

**Assume** the hypotheses of claims B, C, H and I in the
[fusion proof](fusion.md). Write the multiplicative group of nonzero
field elements additively. A missing value records a zero F entry.

**Claim** Given the indicated diagonalisation, the gauge and stabiliser
criteria are exact. A positive dimension character is unique. Repeated
squaring counts paths.

**⟨1⟩1.** Nonzero scalings preserve support and have inverse scalings
(*support*, *reversible*). On equal supports, the row operations of
[the torus proof](torus.md) give injective monomial coordinates.
In the new gauge basis the invariant rows must match and every pivot
difference must be divisible by the corresponding degree. Conversely
choose a root at each pivot and use the distinct column owners to
combine them in a single gauge. The transformed equations agree, hence
the original ones do too (*Diagonal.equivalence*). Setting pivot
coordinates to zero yields uniqueness in the orbit (*fixed_unique*).
Setting every difference to zero yields the stabiliser (*stabiliser*).
A monomial with even vertex weights changes by a square by the transpose
identity, proving *square_obstruction* independently of the diagonalisation.

**⟨1⟩2.** For two positive characters $d,m$, take $b$ maximising
$d_b/m_b$. Then
$d_a d_b m_b=\sum_{c\in ab}d_c m_b\le\sum_{c\in ab}m_c d_b=m_a m_b d_b$.
Cancel and interchange $d,m$ to obtain equality (*Character.unique*).
Comparing to the constant vector one in the same inequality gives the
largest-channel bound (*bound*). A proper subsum of positive dimensions
must be strictly below the required product (*prune*). The dual product
formula for invertible summands is *square*.

**⟨1⟩3.** Each new path is a previous path followed by one allowed
channel. Summing these disjoint choices gives multiplication by the
fusion matrix. Distribute two transfers and exchange the finite sums
to obtain its square (*sq_exact*). For $n=2q+r$ perform the first transfer
when $r=1$, then $q$ transfers by the square. Induction on the decreasing
exponent proves *power_exact* and *count_exact*. Moving a common power of
two from every factor into the exponent leaves all values unchanged by
exact division (*strip*). QED by ⟨1⟩1–3.

These Lean results treat the integer gauge diagonalisation as a hypothesis.
Its discovery, the field arithmetic, and the optimisation of dimension
search in Rust are covered by analytic proofs and tests. The pointed
torus solver has a separate constructive elimination proof.
