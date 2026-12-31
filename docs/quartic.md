# Quartic diagrams and curvature bases

A single [topology](../src/quartic/graph.rs) represents all the ways of
pairing four flags on each of $n$ identical vertices, up to vertex and
slot permutations. It retains loops, parallel edges, disconnected pieces
and the entire flag stabiliser. The scalar theory contributes one basis
element per topology. The [curvature solver](../src/quartic/curvature.rs)
computes a rational vector space on the same graph. It includes pair
antisymmetry, pair exchange and the algebraic Bianchi identity.

The scope is stable metric contractions of commuting algebraic curvature
tensors. There are no free slots, derivatives, orientation tensors or
dimension-specific identities. Each input flag belongs to exactly one
pair. Dummy names play no role. An ordered quartet denotes $R_{abcd}$.

To cut one diagram into two pieces and reuse its symmetries for scalar,
signed and curvature readings, see [one gluing, three readings](glued.md).
For exact coefficients without building a basis, see [quartic
counts](quartic-counts.md). For an independent check of every graph,
symmetry order, block dimension and completeness of the atlas, see the
[atlas checker](proofs/quartic-check.md).

For sorted scalar and basis ranks, exact sampling and sparse identities,
see [querying the quartic atlas](quartic-index.md). A compact directory
at degree twelve fits in 46,358,921 bytes. An [independent packed
replay](quartic-index.md#independent-replay-of-the-packed-basis)
regenerated the complete signed basis of 309,771,466 elements on
2,897,432 diagrams. A [second complete replay](measurements/atlas-join.md#a-second-basis-of-ordinary-contractions)
checked a basis of **single contractions** of the same dimension. A single
index query needs only the relevant diagram and its local compact basis.

## Start with a contraction

```sh
export CARGO_BUILD_JOBS=3 LEAN_NUM_THREADS=3
cargo build --release --example quartic --locked
target/release/examples/quartic ordinary 4 7 5 6 0 2 3 1
```

The eight numbers are a mate word. Flag 0 is paired with flag 4, flag 1
with flag 7, and so on. The first quartet is $R_{abcd}$ and the second
is $R_{acdb}$. The output gives the canonical matching, a pushforward
from the input to it, and an exact ordinary reduction.

```text
mates [4, 5, 6, 7, 0, 1, 2, 3]
transport [0, 1, 2, 3, 4, 6, 7, 5]
-1/2 * [4, 5, 6, 7, 0, 1, 2, 3]
```

Indeed contracting the cyclic identity $R_{abcd}+R_{acdb}+R_{adbc}=0$
with $R_{abcd}$ gives the square and twice the crossed term, by swapping
the two tensors and renaming dummies. The word `1 0 3 2` vanishes by
antisymmetry. The empty word gives the unit.

Use `reduce` in place of `ordinary` for a compact rational basis valid
through degree 12. Each nonzero term includes a descriptor and its
expansion into binary pairing masks on the canonical matching. In Rust,
`quartic::reduce` gives the whole vector. `Reduction::monomials` additionally
returns ordinary basis masks and signed fractions through degree 9.
`Topology::monomial` converts each mask to a mate word. At a set bit the
slots are read as $acdb$ instead of $abcd$. Vertex zero is the low bit.

## Fast basis replay

The [compact checker](proofs/quartic-compact.md) and
[ordinary checker](proofs/quartic-ordinary.md) reconstruct the basis
of **actual mate words** modulo
factor exchange, antisymmetry, pair exchange and algebraic Bianchi.
Both validate global graph coverage and local rank. Use degree ten
instead of seven in the commands below to replay all 67,902 diagrams
and 1,677,445 elements in each basis.

```sh
export CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=2
cargo build --release --example quartic --locked
(cd lean && lake build quartic-compact quartic-ordinary)
target/release/examples/quartic basis 7 > target/compact7.basis
target/release/examples/quartic ordinary-basis 7 > target/ordinary7.basis
lean/.lake/build/bin/quartic-compact 7 target/compact7.basis
lean/.lake/build/bin/quartic-ordinary 7 target/ordinary7.basis
```

The compact file contains the same rational descriptors as the reference
checker below. The fast ordinary file contains selected binary masks with
an odd determinant. These give a rational basis. The selection takes the
first independent columns modulo two. For instance, on four parallel
edges it picks the crossed term, while the rational lexicographic algorithm
picks the square. A rational basis can therefore fail the new parity test.
Use the checker matching the chosen selection algorithm.

In Rust, `CurvatureBasis::ordinary_masks` just selects masks.
`CurvatureBasis::ordinary_basis` additionally prepares a reusable integer
system and `Reduction::ordinary` returns the masks and exact fractions for
the input. The system uses binary lifting and checks reconstructed fractions
by exact substitution. Its coefficient recovery can return an arithmetic
error independently of the mask selection. These interfaces accept all
explicit degrees through twelve. To test the odd-determinant choice on
a raw mate word, run the following command.

```sh
target/release/examples/quartic ordinary-reduce 4 5 6 7 0 1 2 3
```

It returns the square as minus twice a crossed contraction. The earlier
`ordinary` command still uses the first independent masks over the rationals.

The two literal-relation oracles and the packed directory cross-check
can be run separately after building the preceding examples and checkers.

```sh
cargo build --release --example quartic_index --locked
(cd lean && lake build quartic-index)
python3 tests/quartic_compact.py lean/.lake/build/bin/quartic-compact \
  target/release/examples/quartic --degree 7
python3 tests/quartic_ordinary.py lean/.lake/build/bin/quartic-ordinary \
  target/release/examples/quartic --degree 7
python3 tests/quartic_index.py target/release/examples/quartic_index \
  target/release/examples/quartic lean/.lake/build/bin/quartic-index 7
```

## Enumerate and replay

```sh
target/release/examples/quartic scalar 12
target/release/examples/quartic character 12
target/release/examples/quartic atlas 7
target/release/examples/quartic export 7 > target/graphs
target/release/examples/quartic basis 7 > target/bases
target/release/examples/quartic monomials 7 > target/ordinary
(cd lean && lake build quartic-basis quartic-check)
lean/.lake/build/bin/quartic-check 7 target/graphs
lean/.lake/build/bin/quartic-basis 7 target/bases
lean/.lake/build/bin/quartic-basis --ordinary 7 target/ordinary
```

`scalar` streams only the topologies and accumulates their labelled
orbit sizes. `character` also computes dimensions by [averaging the
remaining vertex symmetries](proofs/quartic-character.md) after imposing
the loop and parallel-edge relations. This is the path used by `export`.
`atlas` also constructs each Fourier basis and reduction
table, then discards it before moving to the next graph. The three
exports use decimal integers separated by spaces, one topology per line.

* `export` writes $n$, the $n(n+1)/2$ upper triangle entries in row order,
  the full flag automorphism order and the curvature dimension $d$.
  Each diagonal counts loops once, so it contributes twice to the degree.
* `basis` appends $d$ quadruples $(x,a,b,h)$. The rational element is
  $\mathrm{Tr}((a+b\omega)E_x)/2^h$ for $h\in\{0,1\}$.
  [The proof](proofs/quartic.md) defines $E_x$ and explains the phase convention.
* `monomials` appends $d$ binary masks. Each selected word represents
  one ordinary contraction with coefficient one.

To reopen an individual exported graph, pass its degree and upper
triangle to `Topology::from_triangle`. It validates every valence and
requires the atlas order so a change of labelling cannot silently
reinterpret basis masks. The resulting `Topology` can regenerate its
basis or turn ordinary masks into explicit mate words without a scan.

Use the producer's exit status. A failed export can leave a partial file.
The Rust entry points reject invalid mates, incomplete quartets and
unsupported degrees. The dense ordinary conversion also reports a rank
failure or an unrepresentable primitive row. System memory and elapsed
time have no internal quota. Run resource-intensive checks separately
from untrusted parsing.

For one end-to-end cross-check, the following harness projects both basis
files to their common graph records, requires equality with `export`, sends
those exact records to the independent atlas checker and replays both
bases. It also supplies malformed, dependent and altered certificates.

```sh
python3 tests/quartic_basis.py target/release/examples/quartic \
    lean/.lake/build/bin/quartic-basis lean/.lake/build/bin/quartic-check 7
cargo test --release --locked --test quartic
cargo test --release --locked --test quartic -- --ignored
```

## Reproduced counts

These are explicit topology and Fourier-basis runs of `atlas N` for each
$N$. The higher degrees require constructing billions of intermediate
frequency states across many graphs. Use the independent
[`quartic_counts` engine](../src/quartic_counts.rs) for exact series
without constructing representatives.

```sh
cargo run --release --example quartic_counts --locked -- scalar 100 3
cargo run --release --example quartic_counts --locked -- riemann 100 3
```

| Degree | Topologies | Connected | Curvature dimension | Connected curvature |
|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 0 |
| 1 | 1 | 1 | 1 | 1 |
| 2 | 3 | 2 | 3 | 2 |
| 3 | 7 | 4 | 8 | 5 |
| 4 | 20 | 10 | 26 | 15 |
| 5 | 56 | 28 | 90 | 54 |
| 6 | 187 | 97 | 409 | 270 |
| 7 | 654 | 359 | 2,246 | 1,639 |
| 8 | 2,705 | 1,635 | 16,396 | 13,140 |
| 9 | 12,587 | 8,296 | 150,728 | 128,527 |
| 10 | 67,902 | 48,432 | 1,677,445 | 1,484,781 |
| 11 | 417,065 | 316,520 | 21,538,402 | 19,487,855 |
| 12 | 2,897,432 | 2,305,104 | 309,771,466 | 284,220,104 |

The orbit sizes add to $(4n-1)!!$ labelled matchings, including
$47!!=1192568192774434123539907640625$ at degree 12.
The groupoid mass $\sum_G 1/|\mathrm{Aut}_{\rm flag}(G)|$ is this
labelled count divided by $24^n n!$.

## What has been checked

* The [Lean library](../lean/Canon/Quartic.lean) proves local and tensor
  inversion, the conditional normal form on a checked phase forest,
  exact comparison of linear combinations and the two-sided inverse
  criterion for ordinary bases. Its small double-loop examples use
  kernel reduction. The [proof](proofs/quartic.md) states the remaining
  analytic identifications.
* `quartic-basis` checks individual rows of a supplied file. It recomputes
  vertex permutations, flag moves, phases and basis descriptors. In
  ordinary mode it additionally checks an exact rational inverse.
  `Certificate.accepted` binds both presentation modes to the same graph
  verifier as `quartic-check`. Both commands check for missing and repeated
  topologies before reporting success. No Rust traversal
  order, graph label or pivot choice is required by the row checker.
  The combined reference harness succeeded through degree 8. Separate
  compiled replays checked topology and dimension exports through degree
  12. Both fast text checkers accepted every supplied element through
  degree 12. The [compact file](measurements/atlas-join.md#checking-the-explicit-compact-file)
  and the [ordinary file](measurements/atlas-join.md#a-second-basis-of-ordinary-contractions)
  each supply 309,771,466 elements at that degree.
* The [packed checker](../lean/Canon/Quartic/Directory.lean) regenerated
  all compact bases and their rank intervals at degrees 10 and 12.
  Its typed theorem gives a basis modulo the four signed relations on
  actual contractions. A successful packed check establishes neither a
  comparison of every Rust descriptor nor a basis of single contractions.
  The two text checkers take those respective lists as explicit input.
* The [Rust tests](../tests/quartic.rs) include labelled totals, flag
  generator closure, transport, pair signs, Bianchi, seeded relabellings,
  expansion followed by reduction, ordinary reconstruction and comparison
  with the Wick and conjugacy-class sums. The release suite checks
  generator edges and expansion at every topology through degree 7,
  ordinary reconstruction through degree 8 and total counts through 9.
  The opt-in `ordinary_degree_nine` test also reconstructed all 6,444,544
  binary inputs from the selected degree-9 monomials.
* The large table records computed values. A successful compiled checker
  run is evidence for its input. Neither the Rust implementation nor
  native evaluation, file I/O or parsing is proved equivalent to a kernel
  computation. The explicit runs through 12 are separate from high-degree
  counting and from row-by-row Lean replay.
