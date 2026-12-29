# Exactly when a scalar vanishes

At a fixed diagram, a loop can multiply its coefficient by a scalar. A
nontrivial multiplier kills the entire line over a field. In the absence
of such a loop, **every** scalar can be recovered uniquely. The converse
prevents an overzealous cancellation test from looking correct.

[Lean proof](../../lean/Canon/ScalarLine.lean) ·
[Coefficient descent](coefficients.md) · [Signs](signed.md)

## Local calculation

**Given** a field $k$, the action groupoid of the descent theorem and
weights satisfying
$w(x,1)=1$ and $w(x,gh)=w(x,g)w(x^g,h)$ on permitted paths.
Use one copy of $k$ at each object. Two lists of scalars in the same
fibre are locally equal if their ordinary sums agree.

**Claim.** After including the loop relations at $x$, two lists agree
if and only if either their sums agree or some loop has weight unequal
to one.

⟨1⟩1. A transport sends $r$ to $w(x,g)r$. The hypotheses prove the two
action laws, and distributivity preserves equality of local sums
(`Line.fibres`, `Line.equations`). In particular $w(x,g)$ times the weight
of the return path is one by `weight_inv`.

⟨1⟩2. **Case** every loop at $x$ has weight one. Summation respects the
local equations, the loop equations, permutation and concatenation. By
induction on a derivation it respects all equalities (`read_equal`).
Equal sums themselves form a defining equation. This proves `survive`.

⟨1⟩3. **Case** a loop has weight $w\ne1$. Write $s$ for the sum in
question and set $d=s/(1-w)$. The following three steps use in order
addition in the fibre, transport of one term, then addition again.

$$
[s]=[d,-wd]=[wd,-wd]=[].
$$

This proves `kill` for every input list. The only division is by a
nonzero element of the coefficient field.

⟨1⟩4. **QED** by the two cases (`block_iff`). By `coordinate_iff` this
also decides equality of arbitrary sums after transporting each term
and summing separately at the surviving representatives (`Line.equal_iff`).

## The result of a signed search

**Given** a signed search with a verified minimum $c$, a witness
$t:x\to c$, and generators of the full stabiliser at $x$. Let the
negative bit $b$ take products to XOR. Use $w(x,g)=(-1)^{b(g)}$.

**Claim.** Over the rationals, the zero flag in `Coset.resultSign` is
equivalent to equality of the unit term at $x$ and the empty sum in
the coefficient quotient. Otherwise the coefficient at $c$ is uniquely
$(-1)^{b(t)}$.

⟨1⟩1. Conjugating a loop by any transport leaves its multiplier fixed
because the transport and its inverse have reciprocal weights
(`conjugate`). Thus the obstruction in the first claim is independent
of the chosen object in the orbit (`blocked_move`).

⟨1⟩2. Send a single term to the representative. By ⟨1⟩1 and the local
calculation it is zero precisely when its scalar is zero or its orbit
is obstructed. In an unobstructed orbit the multiplier on the path is
invertible, so equal transported scalars imply equal original scalars.
These are `Line.zero_iff`, `faithful` and `transport`. For this semantic
argument `has_section` chooses one representative per equivalence class.
The search need only supply the witness and stabiliser at the input.

⟨1⟩3. A signed obstruction is exactly the conjunction of $-1\ne1$ in
the field and a negative stabiliser element (`signed_blocked`). Over
the rationals the first condition holds. By `Coset.Exact.zero_iff` the
second is the checker's zero flag. In characteristic two sign alone
does not kill a coefficient.

⟨1⟩4. **QED** by `coset_zero` and `coset_unique`. A blocked orbit has
lost its scalar contribution. The structural representative and all
its symmetries remain available.
