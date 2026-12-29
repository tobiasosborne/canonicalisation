# A reusable certificate for exchangeable components

**Given** a finite subgroup $H$ acting on the right on ordered objects,
a Boolean character $b$, and a checked least image $c=x^t$ with full
input stabiliser $D=H_x$. Take $n$ copies of the same $x$, independent
local actions in $H$, and all occurrence permutations. An exchange of
two occurrences contributes sign bit $e$.

**Claim.** [`Power.check_verified`](../../lean/Canon/Power.lean)
certifies the repeated minimum, transporter and full fibre, orders and
stabiliser generators, and both attainable sign bits, given an accepted
compact base proof. The claim is about the declared component action.

## The action and order

**⟨1⟩1.** A move $(g,p)$ sends input occurrence $i$ to $p(i)$ with
local move $g_i$. Thus applying $(g,p)$ then $(h,q)$ has local move
$g_i h_{p(i)}$ and occurrence permutation $q∘p$.

> **⟨2⟩1.** Associativity at $i$ is associativity of the three local
> factors at $i,p(i),q(p(i))$. The identity acts locally and globally
> as the identity. The inverse uses local move $g_{p^{-1}(j)}^{-1}$
> at $j$, with permutation $p^{-1}$. These give the
> [group laws](../../lean/Canon/Wreath.lean) and subgroup closure
> (`group`, `subgroup`).
>
> **⟨2⟩2.** Output entry $j$ is $x_{p^{-1}(j)}$ acted on by
> $g_{p^{-1}(j)}$. Substitution and the local right action law give the
> product above (`action`). The XOR of local characters is additive on
> products by reindexing the second vector (`xorFin_perm`). Permutation
> inversion parity is additive by `CycleSymmetry.edgeParity_mul`.
> Thus the local XOR plus $e$ times permutation parity is a character
> (`character`). QED.

**⟨1⟩2.** The possible data are exactly $[n]→H$ and a bijection of
$[n]$. Reindex an exhaustive duplicate-free subgroup list by position,
take powers and product, then convert the resulting bijection back into
a list. This gives order $|H|^n n!$ by `order` and
[`permutation_order`](../../lean/Canon/CycleSymmetry.lean).

## The minimum and the complete stabiliser

**⟨1⟩3.** For constant input, each output is at least $c$. Applying
$t$ independently attains $c$ everywhere. The tuple is least even
pointwise, hence also lexicographically. A move fixes the tuple iff
every $g_i$ belongs to $D$, because the occurrence permutation is
surjective (`minimum`, `constant_iff`, `stabiliser_eq`). Apply ⟨1⟩2
to get stabiliser order $|D|^n n!$.

**⟨1⟩4.** Use two generator families. Apply a base fixer generator at
one occurrence, or exchange two occurrences.

> **⟨2⟩1.** Both are in the stabiliser by ⟨1⟩3. For each coordinate
> the one-occurrence inclusion preserves multiplication (`single`),
> so its generators give the entire local subgroup. Multiplying these
> moves over a list of distinct coordinates yields any vector of local
> fixers (`parts_generated`).
>
> **⟨2⟩2.** Given a permutation supported in a list starting at $i$,
> follow it by the transposition of $i$ and $p(i)$. The result fixes
> $i$ and every point outside the previous list, by injectivity.
> Induct on the tail, then apply the same transposition once more to
> recover $p$ (`perm_generated`). The empty support forces identity.
>
> **⟨2⟩3.** Apply the local vector, then the permutation. By ⟨1⟩1
> this is the specified move. Thus the
> [generator scheme](../../lean/Canon/WreathGenerators.lean) is exact
> (`generates`). The entire transporter fibre is this stabiliser times
> the diagonal transport by [`left_torsor`](open.md). QED.

## Sign and execution

**⟨1⟩5.** The diagonal transport has bit $n b(t)\bmod 2$. An odd
fixer exists iff a local odd fixer can be used at some occurrence, or
an odd exchange is enabled and there are at least two occurrences.

> **⟨2⟩1.** Either condition exhibits a witness, using just one local
> fixer or swapping occurrences zero and one (`swap_parity`).
>
> **⟨2⟩2.** Conversely, in the absence of both conditions all local
> contributions vanish, and the exchange contribution vanishes since
> every permutation of at most one element is the identity. Thus odd
> fixers are characterised exactly (`odd_iff`). QED.

**⟨1⟩6.** An odd fixer toggles the diagonal transport sign. Without
one the sign is constant by ⟨1⟩4. Apply this argument for each bit
(`Wreath.signs`). The zero-fold product has one positive move. This
proves `Power.lift`. [Compact replay](coset-replay.md) supplies all
its premises. The executable `Power.check` runs the base checker once
and computes only the sign and the two pairs of parameters for the
order formulas. No induction on $n$ or factorial evaluation occurs
during replay. Rejection of the base proof rejects every multiplicity,
including zero. QED.

## A million slots in one declared power

The base [word](../../examples/contraction.action) is $[1,0,0,1]$.
Its two pairs of slots are independently antisymmetric and the two
dummy names may be exchanged simultaneously. Swapping the first two
slots gives the least word $[0,1,0,1]$. Swapping both pairs and both
names is the only nonidentity fixer. It is positive. Each of the
eight choices is distinguished by its slot and name permutations.

```sh
make power-check
target/debug/examples/power examples/contraction.action 250000 + > target/contraction.coset
lean/.lake/build/bin/canon-power-check examples/contraction.action target/contraction.coset 250000 +
```

This checks a positive representative, group order $8^{250000}250000!$
and stabiliser order $2^{250000}250000!$. The same base proof can check
a different multiplicity or exchange sign. The [Rust API](../../src/power.rs)
also gives local generator queries, pair exchanges and an odd witness.
[Tests](../../tests/power_replay.py) explicitly enumerate all local
tuples and permutations on 40 small instances.

The caller supplies the repeated shape. No flat million-entry string is
read. Every copy owns separate local moves and names. The group retains
the record of each occurrence and each local sign, even if a projection
to a single global sign would identify two moves. To treat components
in a larger unmarked tensor as independent requires a separate
decomposition theorem. Rust, parsing and formatting remain outside
the acceptance theorem.

## Sharing a single sign between components

```sh
lean/.lake/build/bin/canon-power-check --shared examples/contraction.action target/contraction.coset 250000 +
```

**Given** a group with sign character and visible homomorphism
$φ$. Retain each visible move together with its sign. For a subgroup $H$
let $a=|φ(H)|$ and let $u$ indicate an odd element in $H∩\ker φ$.
Write $d(u)=2$ for true and $1$ otherwise.

**Claim.** [`SignedImage.Summary.order`](../../lean/Canon/SignedImage.lean)
counts $a d(u)$ decorated moves. The visible counts multiply in products,
and flags combine by OR. For $r$ interchangeable copies with visible
occurrence permutations the corresponding count is
$a^r r! d(r>0\land u)$.

**⟨1⟩1.** If the kernel is even, sign factors through the image by
[`sign_descends_iff`](open.md). Mapping each image element to its
unique decoration preserves length and distinctness. Otherwise left
multiplication by one odd invisible element toggles the sign of any
lift. Both decorations occur at every visible move. Count the resulting
product with the two Boolean values.

**⟨1⟩2.** The product projection has the product image. A kernel pair
has odd XOR exactly when one component is odd and the other even.
Each odd invisible move can be paired with identity on the other side.
This gives the OR law (`Summary.product`).

**⟨1⟩3.** In a power, independent lifts of the visible local moves
realise every visible vector together with any occurrence permutation.
Apply `Wreath.order`. A kernel move has identity occurrence permutation
and invisible local moves. The exchange sign vanishes there. An odd
XOR requires at least one odd local entry. Conversely one such entry
suffices when a copy exists (`Summary.power`).

**⟨1⟩4.** For signed word actions forget only the sign. The only possible
odd invisible element is the bare negative identity. It fixes the input,
so sifting through the certified stabiliser tests its membership for
both groups. The kernel consists of identity and exactly this optional
second element. Divide each base signed order by $d(u)$, by the
[extension order law](open.md). Apply ⟨1⟩3 to both visible orders,
using `Wreath.stabiliser_eq` for the stabiliser. This gives
[`shared_exact`, `power_order`](../../lean/Canon/SharedSign.lean). QED.

The projected output only changes the counts. The set of attained pairs
of words and global signs is unchanged. For example, with three copies
of the empty word and one bare negative generator, independent signs
give $2^3 3!=48$ moves. A single shared sign gives $2·3!=12$. Both
actions have an odd fixer. The independent small oracle deduplicates
moves by occurrence permutation, local position and label tables, and
one XOR bit to check this distinction.
