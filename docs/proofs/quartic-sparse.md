# Exact sparse identities and separating coordinates

**Assumptions.** Use the [canonical graphs and signed curvature quotient](quartic.md)
and [ordered compact basis](quartic-index.md). Work over the rationals, with
finite support in the direct sum across graphs and degrees.

**Claim.** Successful [sparse operations](../../src/quartic/sparse.rs)
represent their exact rational linear combinations. Equality is equality
in the quotient. A returned separating coefficient witnesses inequality.
Theorems below refer to [Canon.Quartic.Sparse](../../lean/Canon/Quartic/Sparse.lean).

⟨1⟩1. On a given diagram the free frequency roots separate classes
by `reduction_exact` of the [quotient proof](quartic.md). Relations
preserve the underlying graph, so testing with arbitrary functionals
supported on one diagram suffices. Conversely, if all those tests
agree, summing over the finite support gives agreement for all
functionals. This is `direct_sum`, splitting each coefficient into its
two rational components. For real expressions the conjugate partner
is determined. On a self-conjugate free orbit `self_coordinate` reduces
the two tests to one by the descent equation. This is precisely the
basis of [the local reduction](quartic.md).

⟨1⟩2. The rational arithmetic is exact on success.

- ⟨2⟩1. A denominator must be positive. Taking an unsigned magnitude
  handles even the minimum signed numerator. Replacing `(x,y)` by
  `(y,x mod y)` with `y>0` preserves common divisors and decreases the
  second term. The final divisor divides the original positive denominator,
  hence is representable and positive. Dividing both entries gives the
  unique reduced pair, in particular `(0,1)` for zero.
- ⟨2⟩2. In multiplication cancel opposite common factors before forming
  the two products. This preserves the value by `product`. For addition
  write the denominators as `xg,yg` with `g` their positive gcd. The
  sum has numerator `ay+cx` and denominator `xyg` by `addition`. Cancel
  the common factor of the new numerator and `g` before forming that
  denominator and apply ⟨2⟩1.
- ⟨2⟩3. QED. All potentially overflowing products and additions use
  checked signed 128-bit arithmetic. A representable final answer can
  still fail when an intermediate overflows. Division only uses positive
  factors, so the exceptional minimum divided by minus one cannot occur.

⟨1⟩3. Absent keys stand for zero. Writing a key or erasing it on
cancellation changes only that coordinate by `put_spec`. It follows
by induction on the incoming terms that their scaled contributions
add exactly by `add_scaled` and ⟨1⟩2. In Rust a reduced raw word
enumerates its local indices once, a basis vector supplies a single
index, and the incoming sparse map already has unique keys. Thus
all the updated values can be staged using the unchanged old map
and then applied in any order. Invalid inputs and arithmetic errors
return before the first write. This covers the zero scale too.
Memory exhaustion is outside the error model.

⟨1⟩4. Two finite sums differ only if some key in their combined
support has unequal values, by `absent` and ⟨1⟩1. Conversely such
a key proves inequality by ⟨1⟩1. The two scans in `separate` find
the least discrepancy on each support and return the lesser found
key. This has the existence and verification criteria of `identity`
and `witness`. Testing both values and their inequality prevents a
spurious witness for a missing key. QED by ⟨1⟩1–3.

The checked functions use rational field arithmetic, lists and the
abstract checked frequency tables. They establish the coordinate
equivalence and update laws. The validity of actual graph and label
generation, machine bounds and correspondence of the map and parser
to this model are separate obligations or tests. [The Rust
tests](../../tests/quartic_sparse.rs) include every basis expansion
through degree six in release mode, both extremes of signed arithmetic,
a forged witness and failure late in a multi-key update.

## On the signed space of actual mate words

**Assume** `Compact.Complete cs M`, obtained for example by
[packed replay](quartic-index.md#independent-packed-file-replay). A
position in the following theorem is a row of `cs` together with an
in-range element of that row. **Prove** that comparing sparse sums
at these positions is sound and complete for the four signed curvature
relations of `Compact.Curved`.

⟨1⟩1. By `Compact.Complete.basis` the values of the basis on a rational
functional satisfying those relations can be prescribed arbitrarily.
Prescribe one at position `p` and zero elsewhere. The resulting probe
evaluates every sparse combination to its coefficient at `p`, since
`Compact.indices` contains `p` exactly once by `indices_nodup` and
`mem_indices`. This is `dual_probe`.

⟨1⟩2. By ⟨1⟩1 and `witness` a discrepancy returns a probe taking precisely
the claimed different values on the two expressions, by `separates`.
Conversely if no discrepancy is found, the coefficients agree everywhere
by `identity` and every evaluation agrees term by term. This gives
`equal_iff`.

⟨1⟩3. Every finite rational sum of raw mate words acts linearly by
evaluation. Apply `Coordinates.expand` on this complete basis to obtain
a unique vector in `raw_expansion`. Consequently ⟨1⟩2 tests equality
also for these sums once expressed in the basis. QED.

[Probes.lean](../../lean/Canon/Quartic/Probes.lean) checks this argument.
The existence of a unique expansion does not itself verify the vector
printed by the Rust implementation for a given input.
