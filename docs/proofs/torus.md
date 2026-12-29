# Exact phase equations over a torus

[Row operations and certificates](../../lean/Canon/Torus.lean) ·
[Constructive elimination](../../lean/Canon/Elimination.lean) ·
[Rational phases](../../lean/Canon/Turn.lean) ·
[Rust implementation](../../src/pointed/torus.rs)

**Assume** finite row and column types $R,C$ enumerated without repetitions,
an integer matrix $D$, and an additive abelian group $P$. Write
$(Dx)_i=\sum_j D_{ij}x_j$. Solving and projection assume roots, meaning a
function returning $y$ with $qy=p$ for each $q\ne0$ and $p\in P$.
Subtraction, row replay and verification of obstructions require no roots.
Our concrete input phases are rational turns, representing
$\exp(2\pi i p)$. Physical equivalence allows all of $U(1)$.

**Claim** The equation $Dx=b$ has either a solution or an integer witness
$zD=0$, $zb\ne0$, exclusively. Both are directly checkable. Fixing an
elimination trace for $D$ gives a canonical representative of every coset
modulo the image of $D$. A trace can be constructed for every finite matrix.

## Phases

**⟨1⟩1. Realise the coefficient group.** In *Turn.ofRat*, subtract the
integer floor. The result has floor zero because translation by an integer
shifts the floor by that integer. Two values agree precisely when the input
difference is integral (*equal_iff*). Addition, negation and integer
multiplication commute with reduction because each changes the integer
difference by an integer. The additive group identities therefore descend.
For $q\ne0$, dividing the chosen rational representative by $q$ and
reducing gives a root by the same identities (*Turn.roots*).

> **⟨2⟩1. Rust arithmetic.** Store $n/d$ reduced with $0\le n<d$ in
> unsigned 64-bit words. Products of two words fit 128 bits. In adding
> fractions let $D'$ be the product denominator and $x,y<D'$ the scaled
> numerators. Use $x-(D'-y)$ if $x\ge D'-y$ and $x+y$ otherwise. Both
> expressions are representable and give the sum modulo $D'$. Reduce
> numerator and denominator by their gcd before narrowing. Integer scaling
> uses the unsigned magnitude, modular reduction and possible inversion.
> Root extraction multiplies the denominator by the unsigned magnitude
> and inverts for negative $q$. Every step implements ⟨1⟩1 or fails with
> a checked error. The Lean model uses unbounded rational arithmetic.
>
> **⟨2⟩2. Change of coefficients.** Rational turns embed into real turns
> modulo one because the equality test in each group is integral difference.
> Thus solutions remain solutions and a nonzero pairing remains nonzero.
> This last implication rules out even irrational gauges. The real-turn
> interpretation is an analytic argument. Lean quantifies over additive
> groups and constructs rational turns explicitly.

## Elimination and coverage

**⟨1⟩2. Transport equations.** A row swap is its own inverse. Subtracting
$q$ times a distinct row is undone by adding that multiple. A finite list
of such operations defines an injective transformation $U$ preserving
differences (*injective*, *transform_sub*). By distributivity and induction
through the edits, $U(Dx)=(UD)x$ (*row_edits*). Consequently the transformed
equations are equivalent to the original ones.

**⟨1⟩3. Construct a triangular trace.** An ordered pivot list must have
nonzero entries in the selected columns and zero in each such column on
all later pivot rows. Every remaining row must vanish. The proof maintains
this on the active rows and remaining columns, with inactive rows unchanged
and columns zero throughout the active rows kept zero (*Trace*).

> **⟨2⟩1.** With no columns all rows vanish on the remaining columns.
> For a new column with no active nonzero entries, recurse without it.
> Preservation of zero columns restores coverage including this column.
>
> **⟨2⟩2.** With exactly one nonzero entry, freeze its row, remove that
> row and column and recurse. Inactivity preserves its pivot and the
> zero-column property on the smaller active set supplies triangularity.
>
> **⟨2⟩3.** Otherwise choose two distinct nonzero entries $a,b$ with
> $|a|\ge |b|$. Subtract the integer quotient times the second row from
> the first. The new entry has magnitude less than $|b|$. All other
> entries in the column remain unchanged. The edit only uses active rows,
> so it respects both invariants. Repeat on the same column.
>
> **⟨2⟩4.** The lexicographic measure consisting of the remaining column
> count and the sum of absolute active entries in the current column
> decreases by ⟨2⟩1–3. This proves termination. With all rows and columns
> initially active the result is an *Echelon* by coverage (*eliminate*,
> *echelon*).

**⟨1⟩4. Verify the sparse Rust variant.** Process rows in order. Retain one
row per leading column. On a collision swap if the fresh row has smaller
absolute leading coefficient. This puts the smaller divisor in the stored
row. Subtract the quotient times that row from the fresh row, using
truncating division. Its leading entry vanishes or strictly decreases in
absolute value even if a swap occurred. Later columns may change, earlier
columns stay zero. Thus each insertion terminates and preserves the
leading columns of all stored rows. At completion ordering the stored rows
by increasing leading column gives exactly the conditions of ⟨1⟩3.
An inconsistent zero row may be reported immediately by ⟨1⟩6. The sparse
algorithm may pick different pivots from Lean. A canonical table is
relative to one fixed rule depending only on the integer matrix.

## Certificates and normal form

**⟨1⟩5. Solve the pivot equations.** Start with zero variables and process
pivots in reverse. For pivot $(i,j)$ add to variable $j$ a
$(UD)_{ij}$-th root of the residual $(Ub)_i-((UD)x)_i$. This changes
the row evaluation by that residual (*dot_addAt*) and all already solved
rows by zero by ⟨1⟩3. The Rust update directly assigns this root because
the variable was zero. Hence the final vector solves every pivot
(*backsolve_exact*). The other rows are zero, so a solution exists iff
their transformed right sides vanish (*solves*, *complete*, using ⟨1⟩2).

**⟨1⟩6. Prove the alternative.** If transformed row $i$ is zero with
nonzero right side, let $z$ be row $i$ of $U$. Then $zD=0$ and $zb\ne0$
(*witness_exact*, *failed_row*). In Rust start at the coordinate vector
of row $i$ and traverse edits backwards. Swap the two coordinates for a
swap. For row $r$ subtracting $q$ times row $s$, subtract $qz_r$ from
$z_s$. These formulas are right multiplication by each elementary
matrix, so reverse replay computes exactly the required row of $U$.
Conversely if any such $z$ exists then $Dx=b$ implies
$zb=z(Dx)=(zD)x=0$ by finite distributivity (*transpose*, *obstruction*),
a contradiction. This proves exclusivity and exhaustiveness by ⟨1⟩5
(*alternative*).

**⟨1⟩7. Canonicalise.** Put $N(b)=b-Dx_b$ using the pivot solution of
⟨1⟩5 even if a zero row detects an obstruction. The returned gauge is
$-x_b$. In transformed coordinates the pivot rows of $UN(b)$ are zero
and every other row equals the corresponding row of $Ub$. These latter
rows annihilate $D$ by ⟨1⟩6. Thus $b-a$ in the image implies
$UN(a)=UN(b)$, giving equality by ⟨1⟩2. Conversely equal normal forms
give $b-a=D(x_b-x_a)$ by subtraction (*classifies*). This argument
also proves independence of root choices for the fixed trace. QED.

The Rust solver checks coefficient arithmetic in signed 64-bit words and
reports overflow without a verdict. The obstruction verifier uses signed
128-bit boundary sums. The caller must bound storage and time separately.
The Lean theorems use mathematical integers. Neither the sparse data
structure nor the correspondence of compiled Rust to Lean is kernel checked.
