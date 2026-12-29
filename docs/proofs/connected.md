# Recovering the connected part

[Lean](../../lean/Canon/Connected.lean) ·
[Rust](../../src/quartic_counts.rs) ·
[Tables and replay](../quartic-counts.md)

In degree two there are three scalar quartic diagrams. One is a pair of
degree-one diagrams. In degree three there are seven. One consists of
three degree-one diagrams and two more contain a connected pair and a
singleton. That leaves four connected diagrams. We can make this argument
in every degree without listing any diagrams.

**Given** a sequence $a_0,\ldots,a_N$ of natural numbers. A realisation
is a finite list $W$ of positive weights with
$a_n=\#\{e\in\mathbb N^{|W|}:\sum_i W_i e_i=n\}$ for every $n\le N$.
Write $c_n$ for the number of entries of $W$ equal to $n$. Two entries
of equal weight represent two distinct generators. In particular
$c_0=0$ and $a_0=1$.

**Claim** The algorithm `recover` succeeds exactly when a realisation
exists. It returns the unique possible $c_0,\ldots,c_N$. Its subtractions
are nonnegative and its divisions have positive denominators and zero
remainders on every realisable input. Equivalently a proposed connected
column can be checked with a witness of $N+1$ additional integers.

## From multisets to a triangular system

**⟨1⟩1. Adding a generator.** For $W'=w::W$ and $A_n=a_n(W)$,
$A'_n=A_n+A'_{n-w}$, with negative subscripts interpreted as zero.

> **⟨2⟩1.** If the first exponent is zero, deleting it gives an exponent
> vector for $W$ of weight $n$. Prepending zero is the inverse.
>
> **⟨2⟩2.** Otherwise decrease that exponent by one. This is possible
> only if $n\ge w$. Incrementing it gives the inverse on the vectors of
> weight $n-w$ for $W'$.
>
> **⟨2⟩3.** The two images are disjoint by their first exponent. Recursion
> terminates since the list shortens or $n$ decreases. The empty list has
> exactly one vector of weight zero and none of positive weight. QED.
> In Lean see `mem_monomials`, `monomials_nodup` and `totals_cons`.

**⟨1⟩2. Logarithmic derivative.** Define $B_0=0$ and
$B_n=\sum_{d\mid n}d c_d$ for $n>0$. Then

$$
 n A_n=\sum_{k=0}^n B_k A_{n-k}.
$$

> **⟨2⟩1.** Write $*$ for this finite convolution, $T_w$ for the shift
> by $w$ places and $D_w$ for the sequence equal to $w$ at positive
> multiples of $w$ and zero elsewhere. Adding the generator gives
> $B'=B+D_w$ by grouping the weights by degree (`traces_eq`).
>
> **⟨2⟩2.** Either argument of a convolution can absorb a shift. In the
> first argument substitute $k'=k-w$, and in the second keep only
> $k\le n-w$. All removed terms vanish. Since $D_w=T_w(w\delta_0+D_w)$,
> we have $D_w*A'=T_w(w A'+D_w*A')$.
>
> **⟨2⟩3.** Apply ⟨1⟩1 to $B*A'$ and ⟨2⟩2 to $D_w*A'$. Adding gives
>
> $$
> B'*A'= B*A + T_w(w A'+B'*A').
> $$
>
> **⟨2⟩4.** Induct on the list and then on $n$. For the empty list both
> sides vanish. Otherwise the coefficient on the right is $nA_n$ plus,
> when $n\ge w$, the term $wA'_{n-w}+(n-w)A'_{n-w}$. By ⟨1⟩1 this is
> $nA'_n$. QED by `logarithmic_derivative`.

## Exact inversion and certificate

**⟨1⟩3.** For each $n=1,\ldots,N$, compute
$E_n=\sum_{k=1}^{n-1} B_k a_{n-k}$ and
$P_n=\sum_{d\mid n,\,d\le\lfloor n/2\rfloor} d c_d$. Then solve

$$
 n a_n=E_n+B_n,\qquad B_n=P_n+n c_n.
$$

> **⟨2⟩1.** Isolate $k=n$ in ⟨1⟩2 using $a_0=1$. Every proper positive
> divisor has quotient at least two, so $P_n$ includes exactly the
> earlier terms of $B_n$. This gives the two equations (`triangular`).
>
> **⟨2⟩2.** Subtract $E_n$ from $n a_n$, subtract $P_n$ from that
> result, and divide the remainder by $n$. Reject underflow or an
> inexact quotient. These checks pass and yield $(B_n,c_n)$ iff the
> equations hold, by the division algorithm (`extend_iff`).
>
> **⟨2⟩3.** A realisation satisfies every equation by ⟨2⟩1. Induction
> on $n$ now proves success and equality with its multiplicities
> (`recover_realises`). Determinism gives uniqueness (`unique`). QED.

**⟨1⟩4.** Conversely every successful inversion produces a realisation.

> **⟨2⟩1.** The initial row and every subsequent pair satisfy the
> equations by ⟨1⟩3. Appending a pair does not alter any earlier sum
> (`recover_satisfies`).
>
> **⟨2⟩2.** Take $c_d$ copies of weight $d$ for each $1\le d\le N$.
> This is a finite list with the prescribed counts. Its multiset totals
> satisfy the same equations by ⟨1⟩2.
>
> **⟨2⟩3.** With $c$ fixed, the second equation determines $B_n$ and
> the first determines $a_n$ by cancellation of $n>0$. Induction from
> the initial row gives the original totals. QED by `recover_sound`.
> This list occurs only in the proof.

**⟨1⟩5.** The division-free verifier takes columns $a,B,c$ and checks
the initial row and the equations of ⟨1⟩3. Every successful verification
gives a realisation by ⟨1⟩4, and every realisation supplies the witness
of ⟨1⟩2. QED by `certificate_sound` and `has_certificate`. The inverse
without an auxiliary column has the same contract (`check_iff`).

## What the proof certifies

The inversion takes $O(N^2)$ arithmetic operations and stores $O(N)$
integers, with bit costs depending on their sizes. The executable Lean
inverse uses arrays, and the division-free proof uses literal columns.
`make tables-check` generates `target/QuarticTables.lean` from the
[public data](../data/quartic-counts.csv) after byte comparison. Lean
checks the four `Realises` statements by kernel reduction. A generator
error can change which literals are submitted, so the file is retained
for inspection.

The starting model is the free commutative algebra on connected basis
vectors. [Step C in the count derivation](quartic-counts.md#c-connected-counts)
explains why this model applies to these unsigned component exchanges.
Graded exchanges or identities mixing component types require a separate
argument. The proof here relates the two columns. Establishing that the
totals themselves count the intended invariants is a separate theorem.
