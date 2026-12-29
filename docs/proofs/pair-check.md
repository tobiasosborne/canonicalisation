# A complete checker for paired wirings

[Decoding and signs](../../lean/Canon/PairCheck.lean) ·
[Acceptance](../../lean/Canon/PairVerify.lean) ·
[Existence](../../lean/Canon/PairNormal.lean) ·
[Tests](../../tests/paired_replay.py)

**Assume** $n$ pairs at each distinguished boundary. Port $(i,b)$ has
number $2i+b$, with $b$ zero or one. A wiring $w$ maps left ports to right
ports. The left input table $p$ of a move is a pullback, the right table
$q$ a pushforward. Both preserve the pairing. Thus the image at position
$i$ is $q(w(p(i)))$.

**Claim** The checker accepts exactly the valid inputs and true claims
with valid witnesses. Every wiring has such a certificate. Two accepted
images agree exactly when the sources are equivalent.

## The checker

**⟨1⟩1. Decode three tables.** A list decodes to a bijection precisely
when it is a permutation of $0,\ldots,2n-1$. The inverse is the position
of each unique value. Even and odd port numbering is bijective by
division by two (`readRaw_iff`). For $p,q$, test that each port's mate
maps to the mate of its image. This is equivalent to being a boundary
permutation (`readBoundary_iff`).

**⟨1⟩2. Check both the class and the arrow.** Compute the descending
[cycle signature](wiring.md) $s$ of $w$ and compare it with the claim.
Require the claimed image to equal both the chosen table $C(s)$ and
the table of $v=\operatorname{act}(w,p^{-1},q)$. The second equality
makes a separate permutation test of the image redundant.

**⟨1⟩3. Determine all signs** (`reaches_iff`).

> **⟨2⟩1.** The witness sign is the parity of left pair flips. Inversion
> preserves it. If two moves to $v$ have different signs, composing one
> with the inverse of the other gives a negative stabiliser at $w$.
>
> **⟨2⟩2.** Conversely precomposing the witness by a negative stabiliser
> reaches $v$ with the other sign. By the [sign theorem](paired.md)
> such a stabiliser exists exactly when some part is odd. Hence the
> sign report allows precisely the signs of actual transports.

**⟨1⟩4. Determine both sizes.** Compare against the stabiliser product
and the [orbit formula](wiring-orbit.md) for $s$. Finite sizes are
unique by comparing duplicate-free complete lists (`Wiring.size_unique`).
Therefore these numeric tests are equivalent to the two cardinality
claims. Together ⟨1⟩1–4 prove `fields_iff` and `verify_iff`.

## Why this choice of table always works

**⟨1⟩5. Prove $C(s)$ realises $s$** (`representative_exact`).

> **⟨2⟩1.** At a block of $k$ pairs, $C$ sends each even port to itself
> and each odd port to the preceding odd port, wrapping position zero
> to $k-1$ (`representative_get`). Every right port occurs. A list of
> length $2n$ covering all $2n$ ports contains each exactly once
> (`representative_perm`).
>
> **⟨2⟩2.** Pull the right mating back through this table. Starting at
> an odd port, take the left mate then the pulled-back right mate.
> The result is the odd port of the next pair, wrapping at $k$. This
> follows by applying $C$ to the two alleged right mates and using
> ⟨2⟩1. The first return takes exactly $k$ steps, including $k=1$.
>
> **⟨2⟩3.** This tour and its left mates cover all $2k$ ports of the
> block. Repeat on the remaining blocks. The combined lists cover all
> ports and have length $2n$, so give a decomposition. Its half-lengths
> are already sorted. Uniqueness of sorted rearrangement gives $s$.

**⟨1⟩6. Supply a certificate** (`has_certificate`). Apply ⟨1⟩5 to
the signature of $w$. The signature theorem supplies a boundary move
to the resulting wiring. Use its inverse left move and forward right
move as the two tables. Fill the signs and counts by ⟨1⟩3–4. This
satisfies every check, including at $n=0$.

**⟨1⟩7. Compare two accepted images** (`images_iff`). Equal images
give equivalent sources by transport to a common target. Equivalent
sources have equal signatures, hence equal chosen tables by ⟨1⟩2. QED.

The [Rust producer](../../src/paired.rs) may choose any orientation
or order among equal components. The checker verifies the submitted
witness independently. Its theorems concern the typed claim after
[parsing](../../lean/Canon/PairProtocol.lean). The chosen table is a
cycle normal form and has no lexicographic minimality requirement.
