# The toric-code twist, in exact arithmetic

Cut a line in the toric code across which electric charges $e$ become magnetic
fluxes $m$. Each end of the cut is a defect $\sigma$. Two such ends fuse to
nothing or to a fermion,

$$
\sigma^2=1+\psi .
$$

A pair of defects thus shares one yes-or-no question. With total charge fixed to the vacuum, a million of them span a
space of dimension $2^{499999}$. This page follows the defect from its
fusion rules to its gauge class with every number held in
$\mathbb Q(\sqrt2)$.

```sh
cargo run --locked --example fusion
```

[Rust API](../src/fusion.rs) · [Example](../examples/fusion.rs) · [Structured proofs](proofs/fusion.md) · [Ising in Lean](proofs/ising.md)

## Two defects and one sign

Regrouping three defects mixes the two channels of a pair. The matrix is

$$
F^{\sigma\sigma\sigma}_\sigma=\frac{\kappa}{\sqrt2}
\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad \kappa=\pm1,
$$

with $F^{\psi\sigma\psi}_\sigma=F^{\sigma\psi\sigma}_\psi=-1$ and all other
symbols one. Four objects can be regrouped by two routes, which must agree.
This gives 136 scalar pentagons.

```rust
use canonicalisation::fusion::models::{Indicator, ising};
use canonicalisation::fusion::ring::Move;
use canonicalisation::fusion::{FusionError, Scalar};

let system = ising(Indicator::Positive);
assert_eq!(system.verify()?.equations(), 136);
assert!(system.verify()?.is_consistent());

let lower_right = Move { a: 2, b: 2, c: 2, d: 2, e: 1, f: 1 };
let value = system.symbol(lower_right).unwrap().negated();
let wrong = system.with_symbol(lower_right, value)?;
assert_eq!(wrong.verify()?.failures().len(), 12);
# Ok::<(), FusionError>(())
```

One reversed sign in the lower right corner breaks 12 pentagons. The tests
reverse each of the 36 symbols in turn. Every reversal is detected.

## Same category, different numbers

The basis vector of every vertex $a\,b\to c$ can be rescaled by a nonzero
number $\Gamma^{ab}_c$. An F-table that looks unfamiliar may be the same
fusion system in another basis.

- `system.canonicalise()` returns the unique table in the gauge class whose
  pivot symbols equal one, and the gauge that reaches it. The table printed above
  is its own normal form.
- `left.equivalence(&right)` returns either a gauge taking `left` to `right` or a
  reason why none exists.
- `left.equivalence_up_to(&right, &relabellings)` also tries a declared list of
  fusion-rule automorphisms.

Every answer can be replayed. Apply a gauge with `transform`. A negative
answer contains a monomial in the F-symbols. `weight` shows
that gauges leave it fixed and `evaluate` gives its two values.

**These gauges are the only identifications made.** They range over all
nonzero elements of the scalar field, at every vertex. Two normal forms agree exactly when
such a gauge relates the inputs. This holds for any multiplicity-free table, consistent or not.
If a normal form would need a square root outside the field, `canonicalise` returns
`MissingSquareRoot`. `equivalence` still decides.

The two signs $\kappa$ belong to different classes. For a self-dual object the product
$F^{aaa}_{a;11}F^{a1a}_{1;aa}$ never changes under a gauge. Here it is
$\kappa/\sqrt2$, with $\kappa$ the Frobenius–Schur indicator. Stacking the nontrivial
$\mathbb Z_2$ symmetry-protected phase multiplies each symbol with three odd legs by $-1$ and
exchanges the two classes.

```rust
use canonicalisation::fusion::FusionError;
use canonicalisation::fusion::models::{Indicator, ising};

let [plus, minus] = [Indicator::Positive, Indicator::Negative].map(ising);
let parity = plus.ring().grading(&[false, false, true])?;
assert_eq!(plus.stack_spt(&parity)?, minus);
assert!(!plus.equivalence(&minus)?.is_equivalent());
# Ok::<(), FusionError>(())
```

These are the only two possibilities. [Claim D](proofs/fusion.md#d-the-ising-fusion-rules) derives every
consistent table on these fusion rules, over any field, as a root of $2\tau^2=1$.

## Both species

Fusing $\sigma_+$ with $e$ or $m$ gives a second species $\sigma_-$. The six
objects $1,\psi,\sigma_+,e,m,\sigma_-$ form `toric_twist`. A label is `3 * x + y`,
where the bit `x` records a factor $e$ and `y` is an Ising label. The table equals the
one printed by [Barkeshli et al., equations 615–617](https://arxiv.org/abs/1410.4540).
All 2176 pentagons hold for either sign.

Two facts emerge from the exact gauge calculation.

**Exchanging $e$ and $m$ needs $\sqrt{-1}$.** The product

$$
F^{aa\sigma_+}F^{\sigma_+aa}F^{a\sigma_+a}F^{\sigma_+1\sigma_+}
$$

changes only by squares. It equals $+1$ for $a=e$ and $-1$ for $a=m$. No real
gauge can exchange them. Extend the scalars with `Complex` and `equivalence`
returns a gauge that does.

**The pentagon alone does not single out these two systems.** Another
consistent table has the same trivial symbols for the charges but opposite
indicators for $\sigma_+$ and $\sigma_-$. Obtain it with `twist_by_cup`. Moving
$e$ consistently past every object [rules it out](proofs/fusion.md#what-the-pentagon-leaves-open).
That is braiding information, which F-symbols do not contain.

## No fibre functor

Could $\sigma$ be an ordinary finite-dimensional vector space, with fusion as the tensor product?
Its dimension would satisfy $n^2=2$. `fibre_obstruction` reports this for
either sign. For an object with $a^2=1$ it also tests the indicator. A
result of `None` means that these two tests found nothing. It does not prove that a
fibre functor exists.

## Counting a million defects

`count_channels` accepts any list of objects and keeps one short vector of integers.
It strips a common power of two after each step. `count_copies` handles one repeated
object by repeated squaring.

```rust
use canonicalisation::fusion::FusionError;
use canonicalisation::fusion::models::{Indicator, toric_label, toric_twist};

let system = toric_twist(Indicator::Positive);
let counts = system.ring().count_copies(toric_label::SIGMA_PLUS, 1_000_000)?;
assert_eq!(counts.get(toric_label::ONE)?.to_string(), "2^499999");
assert_eq!(counts.get(toric_label::E)?.to_string(), "0");
# Ok::<(), FusionError>(())
```

## Replay an answer

Use `canonical.verify(&input)?` to check the gauge and all pivot values.
Use `answer.verify(&left, &right)?` on the result of `left.equivalence(&right)?`.
This checks either a transport or the supplied obstruction, independently
of how the gauge solver found it. For a relabelled answer supply the same
list of allowed relabellings as the third argument.

The [category conversions](proofs/category.md) read the same F table
from a crossed presentation. For the six-object model, apply
`restrict(&TORIC_FUSION_ORDER)` after `category::underlying` to put its
charges in fusion order. Comparing F data after this step cannot recover
the discarded braiding or symmetry action.

## Bring your own system

`FusionRing::new` takes names and a fusion rule. It checks the unit, associativity and duals,
and rejects a repeated channel. `FusionSystem::new` evaluates a function at each admissible
coordinate. Implement `Scalar` to use another exact field. `tambara_yamagami` supplies a family with
$\sigma^2=\sum_{a\in\mathbb Z_2^k}a$. For two bits, its eight real tables fall into four
classes up to relabelling and gauge.

## Checks and limits

```sh
cargo test --locked --test fusion
cargo run --locked --example fusion -- --tables | python3 tests/fusion_oracle.py
```

The Rust tests recompute the pentagon by moving explicit trees. The Python program
rebuilds the fusion rules, printed symbols, pentagons, gauge witnesses, lattice ranks and small counts
with rational arithmetic. It shares no code with Rust.

- Fusion multiplicities are zero or one.
- Rational numerators and denominators have 128 bits. Overflow returns an error and no verdict.
- The gauge solver handles square roots. A root of higher degree returns `UnsupportedTorsion`
  unless its argument is one.
- F-symbols cover fusion only. The crossed braiding $R$, symmetry action $U$ and
  fractionalisation phases $\eta$ of a symmetry-enriched phase have further equations. The
  [scope table](proofs/fusion.md#scope-against-a-full-symmetry-enriched-phase) lists what each claim covers.
