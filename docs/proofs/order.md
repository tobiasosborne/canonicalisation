# Exact sizes without a machine-word ceiling

[Representation and carries](../../lean/Canon/Order.lean) ·
[Division, order and full products](../../lean/Canon/OrderOps.lean) ·
[Rust and boundary tests](../../src/order.rs)

The order of a permutation group and a reconstructed number of diagrams
can both grow beyond a machine integer. They use the same Rust type.
`quartic_counts::Natural` re-exports `order::Order`.

**Assume** $B=10^9$ and a list of digits, least significant first.
Write $V([])=0$ and $V(x::X)=x+B V(X)$. A bounded list has every digit
in $[0,B)$. A valid list is bounded and either empty or ending in a
nonzero digit. A limb is stored in a `u32`. Words are at most 64 bits.

**Claim** The following digit operations give the specified natural numbers,
preserve validity at the interface, and fit in the indicated intermediate
widths. Counts are limited by available storage.

## Representation and addition

**⟨1⟩1. Prove uniqueness** (`eq_of_value_eq`). The low digit is the
remainder modulo $B$ and the remaining list represents the quotient.
Only the empty valid list represents zero. Induction proves uniqueness.
Removing high zeros preserves $V$ and makes a bounded list valid by
induction on its tail (`trim_spec`).

**⟨1⟩2. Add** (`addCarry_spec`, `add_spec`). Read a missing digit as
zero. With incoming carry $c\leq1$, the sum $s=x+y+c$ is less than
$2B<2^{32}$. Emit $s\bmod B$ and carry $\lfloor s/B\rfloor\leq1$.
Induction on the remaining lengths gives total value $V(X)+V(Y)+c$
for the two input lists. At exhaustion emit only a nonzero carry.
A positive top digit of either input cannot disappear without a carry.

## Word arithmetic

**⟨1⟩3. Multiply by a word and add a word.**

> **⟨2⟩1.** With $f,c<2^{64}$ the sum $t=xf+c$ satisfies
> $t<B2^{64}<2^{128}$. Therefore the next carry is also below
> $2^{64}$, even when $c\geq f$ (`fused_fits`).
>
> **⟨2⟩2.** Write $t\bmod B$ and continue with $\lfloor t/B\rfloor$.
> At exhaustion split the remaining carry by repeated division by $B$,
> which terminates since $B>1$ (`digits_spec`).
> The same quotient–remainder equation as ⟨1⟩2 now gives
> $f V(X)+c$ (`mulAdd_spec`).
>
> **⟨2⟩3.** A positive multiplier on a nonempty valid input gives a
> positive result, also for the last nonempty suffix. Thus the raw loop
> is valid (`fused_loop_spec`). When $f=0$ discard the old input and
> write $c$. Starting at one and multiplying a sequence of factors
> gives their product (`mulWord_spec`, `product_spec`).

**⟨1⟩4. Divide by a positive word $d$** (`divRem_spec`).

> **⟨2⟩1.** Read the high digits first. Suppose they represent
> $dQ+r$, where $0\leq r<d$. The empty prefix gives $Q=r=0$.
> Bringing down $x$ gives $d B Q + u$, with $u=r B+x<d B<2^{128}$.
>
> **⟨2⟩2.** The new quotient digit $\lfloor u/d\rfloor$ is below $B$.
> The new remainder $u\bmod d$ is below $d$, restoring the invariant.
> Induction and uniqueness of quotient and remainder prove the result.
> Trim high zeros as in ⟨1⟩1. The remainder vanishes exactly for a
> divisor (`exact_division`).

## Full products

**⟨1⟩5. Add one product row** (`row_fits`, `row_spec`). For a digit
$f$, destination digit $z$ and incoming $c<B$, form
$t=xf+z+c\leq(B-1)^2+2(B-1)=B^2-1<2^{64}$. The outgoing carry is
below $B$. As in ⟨1⟩3, emitting remainders and finally one carry digit
gives $fV(X)+V(Z)+c$ when $Z$ is no longer than $X$.

**⟨1⟩6. Finish the product** (`accumulate_spec`, `multiply_spec`).
Take the low digit of the multiplier, apply ⟨1⟩5 with zero initial
carry, and fix the resulting low digit. Every later contribution is
divisible by $B$. The remaining destination has exactly the length of
$X$. Induction on the remaining multiplier digits yields
$V(X)V(Y)+V(Z)$. Initially $Z$ is all zeros. Trim by ⟨1⟩1.

## Comparison, subtraction and conversion

**⟨1⟩7. Compare valid lists** (`less_iff`). A longer representation is
greater because its high digit is positive. For equal lengths compare
the tails first. A difference of at least one in their values outweighs
any possible low digit difference. Equal tails leave just the low digits.
This is lexicographic comparison from the high end.

**⟨1⟩8. Subtract** (`borrow_spec`, `checkedSub_spec`).

> **⟨2⟩1.** Reject exactly when the subtrahend is larger by ⟨1⟩7.
> Given an incoming borrow $c\leq1$, set $b=1$ when $x<y+c$ and
> $b=0$ otherwise. Then $0\leq x+bB-y-c<B$ and $x+bB<2^{32}$.
>
> **⟨2⟩2.** The high suffix of the minuend is large enough to pay
> the high suffix of the subtrahend and $b$. Otherwise the full
> difference would already be negative. Induct with the new borrow,
> then trim. This gives the exact difference, including zero.

**⟨1⟩9. Narrow to a machine integer** (`narrow_spec`). Accumulate
from the high end, checking each multiplication by $B$ and each digit
addition against the same limit. The prefix values never decrease.
Thus any failed step implies that the final value exceeds the limit,
and success returns exactly that value. QED.

The proofs specify natural-valued loops and the bounds needed by the
Rust operations. Allocation, Rust compilation, and decimal text formatting
are outside the Lean statements. Tests include arithmetic around $B$ and
$B^2$, maximal words, the two sides of $2^{128}$, and long carry chains.
