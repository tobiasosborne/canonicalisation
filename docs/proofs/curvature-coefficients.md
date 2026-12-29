# One coefficient system for all three curvature descriptions

Take a contraction of $n$ commuting algebraic curvature tensors. The
same quantity appears as a mate word, a signed choice of slot splits on
an unlabelled diagram, and a point in a rational space described by
basis coordinates. Which equations hold when we move between them?

[Lean proof](../../lean/Canon/CurvatureCoefficients.lean) ·
[General theorem](coefficients.md) · [Atlas guide](../quartic.md)

## Assumptions and result

**H1.** Pair all $4n$ slots by a fixed-point-free involution $M$. A
move permutes factors and bijects the four slots at each factor.
The [slot action](../../lean/Canon/QuarticCheck/Slots.lean) writes
function composition in the usual right-to-left order. The coefficient
action uses application order, so `group` reverses the product once.

**H2.** At $M$, take generators $(r,x)$ with $r$ rational and
$x$ choosing one of three splits at each vertex. Allow addition of
coefficients on the same split, deletion of a zero coefficient, and
the sum of the three choices at any one vertex with identical coefficient
and all other choices fixed. That sum is zero. A move acts on splits
and multiplies $r$ by the product of the local signs.

**Claim.** The linear readouts of this presentation are precisely the
functionals on mate words satisfying factor exchange, antisymmetry,
pair exchange and the first Bianchi identity. On a single representative
they are the signed invariant functions with the three-choice sum zero.
The two atlas checkers give coordinates for the same space.

## The local equations

⟨1⟩1. **The data form a coefficient system.** The moves on slots and
on splits compose by `act_mul` and `Move.carry_mul`. The parity of
a composite is XOR by `parity_mul`. These establish `action` and `fibres`.

⟨1⟩2. **Each defining equation transports.** The sign distributes over
addition and takes zero to zero. A move sends a choice at $v$ to a
choice at its image, keeping the other transported choices fixed
(`carry_put`). The inverse move recovers the choice, so all three
remain distinct (`turn_injective`). Thus the moved sum is another
defining sum (`moved`). Allowing the three choices in any order matters.

⟨1⟩3. **Identify the readouts at $M$.** Write the value of $(r,x)$
as $r f(x)$. The three-term equation at coefficient one gives Bianchi.
The loop equation at coefficient one gives
$f(gx)=(-1)^{p(g)}f(x)$ for every automorphism. Conversely these two
conditions respect all defining equations. Induct on a derivation by
`read_equal`. This gives `admissible_iff`, with the exact predicate
`Quartic.Compact.Riemann` used in the atlas.

## Actual mate words and complete atlases

⟨1⟩1. **Eliminate split annotations.** The even slot permutation
`spin x` sends the split choice $x$ to the all-zero choice. Applied
to the matching it reads each factor in one of the three cyclic orders.
This is a permitted equation by `forget_split`. Hence a linear readout
is determined by its values on ordinary weighted mate words.

⟨1⟩2. **Go from the physical identities to the presentation.** A
functional $f$ satisfying the four identities gives the local readout
`along f M` by `Curved.riemann`. If $g$ takes $M$ to $N$, combine $g$
with the even spin at the target. By `Curved.transport` the functional
there has the sign of $g$ times its source value. This sign cancels
the sign on the coefficient. Thus every transport equation holds.
Induction on derivations gives `global_of_curved`.

⟨1⟩3. **Recover all four identities.** Restrict a global readout to
one matching by tagging each derivation (`Global.local_read`). Apply
the transport rule to the zero split for factor exchanges, swaps of
the first two slots, and exchanges of pairs. These all preserve the
split. Their signs give the first three identities (`Global.keeps`).
The local Bianchi relation on the zero split reads the three cyclic
orders of the literal factor by `spin_put`. This gives `curved_of_global`.

⟨1⟩4. **Use a verified set of representatives.** Coverage and uniqueness
supply one site per orbit and a path to it by `section_of_coverage`.
By [coefficient descent](coefficients.md), equality of arbitrary sums
is equivalent to separate derivability at those sites (`atlas_descent`).
Evaluating the reduced sums agrees with evaluating the original ones
(`read_after_send`). The choice of paths in this semantic proof need
not be computable.

⟨1⟩5. **QED.** The equivalence `global_iff` identifies the precise
predicate for the readouts. Apply the [directory acceptance
theorem](quartic-index.md) or the [ordinary basis
theorem](quartic-ordinary.md) and substitute this equality. The
resulting `directory` and `ordinary` theorems identify both the dimension
and the actual coordinate functionals. The kernel checks dimensions
one and three in degrees one and two by `low_degrees`.

The quotient here is formal and dimension-independent. Dimension-specific
antisymmetrisations and covariant derivative identities require additional
equations. A change of basis inside one block cannot create them.
