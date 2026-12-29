# Counting quartic diagrams and curvature invariants

The [quartic_counts](../src/quartic_counts.rs) module gives exact numbers
without constructing a single diagram. It covers scalar $\phi^4$ vacuum
diagrams and the stable metric invariants of a curvature tensor, with
separate totals for connected ones. The [proofs](proofs/quartic-counts.md)
derive the method and state what Lean checks. For representatives and
bases use the [quartic atlas](quartic.md).

[Download the complete tables through degree 100](data/quartic-counts.csv).
Each row gives a model, degree, total and connected count, starting with
the empty diagram in degree zero. Read the last two columns as decimal
strings or arbitrary-precision integers. A spreadsheet can silently round
them.

`make tables-check` computes all 404 rows again and compares the bytes.
An independent [multiset expansion](../tools/quartic_tables.py) recovers
each total from the connected column using binomial coefficients. Lean's
kernel then checks a [proof of the relation](proofs/connected.md) for all
four tables. The connected column is the unique solution for those totals.
Inspect the literal inputs in `target/QuarticTables.lean` after the run.
For an independent check
of the totals, `make deep-check` also compares every scalar and Riemann
entry modulo 1,000,003 using a [NumPy implementation](../tests/quartic_residues.py).
The [proof status](proofs/quartic-counts.md) distinguishes these checks from
evaluation in Lean's kernel.

```sh
export CARGO_BUILD_JOBS=3
cargo run --release --locked --example quartic_counts
cargo run --release --locked --example quartic_counts -- riemann 100 > target/riemann.csv
```

The first command prints both tables and the values at 100 vertices. The
second writes `vertices,all,connected` for every degree through 100. An
optional last argument sets the number of threads.

## What is counted

Take $n$ identical vertices with four slots each and pair up the $4n$ slots.
Two pairings are equivalent if permuting vertices, and slots within each
vertex, takes one to the other. Loops, parallel edges and disconnected
diagrams are included. The scalar count is the number of classes.

For other fields the slots of a vertex carry a representation of $S_4$. The
count is then the dimension of the space of contractions, including every
linear relation that follows from the slot symmetry.

| Name | Vertex | Loops | Meaning |
|---|---|---|---|
| `scalar` | trivial | yes | vacuum diagrams of $\phi^4$ |
| `tadpole-free` | trivial | no | the same without an edge from a vertex to itself |
| `riemann` | $(2,2)$ | yes | invariants of $R_{abcd}$, with the Bianchi identity |
| `weyl` | $(2,2)$ | no | invariants of a trace-free curvature tensor |
| five integers | any sum of irreducibles | yes, or no with the suffix `:loopless` | multiplicities of $(4),(3,1),(2,2),(2,1,1),(1^4)$ |

For example `1,3,2,3,1` is the regular representation, which makes the slots
of each vertex distinguishable.

## Small tables

| $n$ | Scalar | Connected | Curvature | Connected | Weyl | Connected |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 0 | 1 | 0 |
| 1 | 1 | 1 | 1 | 1 | 0 | 0 |
| 2 | 3 | 2 | 3 | 2 | 1 | 1 |
| 3 | 7 | 4 | 8 | 5 | 2 | 2 |
| 4 | 20 | 10 | 26 | 15 | 7 | 6 |
| 5 | 56 | 28 | 90 | 54 | 19 | 17 |
| 6 | 187 | 97 | 409 | 270 | 89 | 79 |
| 7 | 654 | 359 | 2,246 | 1,639 | 437 | 406 |
| 8 | 2,705 | 1,635 | 16,396 | 13,140 | 3,187 | 3,043 |
| 9 | 12,587 | 8,296 | 150,728 | 128,527 | 28,885 | 28,184 |
| 10 | 67,902 | 48,432 | 1,677,445 | 1,484,781 | 324,400 | 319,756 |
| 11 | 417,065 | 316,520 | 21,538,402 | 19,487,855 | 4,208,594 | 4,169,751 |
| 12 | 2,897,432 | 2,305,104 | 309,771,466 | 284,220,104 | 61,229,133 | 60,819,543 |

At 100 vertices:

```text
scalar all
21265691064458244663592056794554248753690173876023885792194128191166404412505545938695579097462474974517586474446647281901037101813183815989
scalar connected
20933563321292651564439403695320691178777772155494298181309225770151218907939838496476096368983628726256043767583339672387709705989783924314
curvature all
660033939708873307037349542031191284172814993637108018206939769706193589692601242724343646252338297630220730290138607003451646083507486830408191044395165008241073114122
curvature connected
654955824586816223024052188224408089589544325692295536935212943170556150330674646759824738125943789589930432808885831640089414724220581581082957698549105824645911040166
Weyl all
145333537288984527903242148522172239596475887630098423043041565135035577509492580786407613851142836630702292738031402481289468633115805112473134583855383288156151008267
Weyl connected
145324978721038134481486411427903135849789369564990578694655156458776772610277259363967037148834029431412459742003176576852066159143515229027797972922822742180305676591
```

In `riemann`, $a_2=3$ counts $R^2$, $R_{ab}R^{ab}$ and $R_{abcd}R^{abcd}$. The first is
disconnected.

## From Rust

```rust
use canonicalisation::quartic_counts::{Vertex, counts};

let weyl = counts(&Vertex::WEYL, 30).unwrap();
println!("{} of {} are connected", weyl.connected()[30], weyl.all()[30]);

// A quartic vertex with one marked slot.
let marked = Vertex::from_multiplicities([1, 1, 0, 0, 0]);
assert_eq!(counts(&marked, 1).unwrap().all()[1].to_u128(), Some(1));
```

One call returns every degree from zero to the maximum. `counts_with_threads`
runs independent primes in parallel. The result does not depend on the
number of threads. `count_by_classes` evaluates a single count by a direct
sum over conjugacy classes. It shares neither recurrence nor modular
arithmetic with the main engine, but becomes slow beyond about 15 vertices.

## The method in one formula

$$
\sum_n a_nz^n=E\exp\Bigl(\sum_{r\ge1}\frac{z^r}{r}F(X_r,X_{2r},X_{3r},X_{4r})\Bigr)
$$

$X_j$ is a formal Gaussian variable for the slot cycles of length $j$. It has
variance $j$, and mean one or zero for even or odd $j$. The polynomial $F$ is the
cycle index of the vertex, for example $F=(p_1^4+3p_2^2-4p_1p_3)/12$ for
curvature. The variable $X_j$ meets only $X_{2j}$ and $X_{3j}$ among later ones. The engine
integrates in ascending order modulo several primes and reconstructs the
integer.

The number of primes comes from a proved upper bound on the answer. One more
prime must agree. Degree 100 takes 13 primes for scalar vertices and 15 for
curvature.

## Measured cost

Counts for every degree from zero to $N$, including connected ones, from process
start to exit. Peak memory is the maximum resident size.

| Kind | $N$ | Threads | Wall time | CPU time | Peak memory |
|---|---:|---:|---:|---:|---:|
| curvature | 100 | 1 | 0.19 to 0.25 s | 0.18 to 0.23 s | 3 MB |
| curvature | 200 | 3 | 0.6 s | 1.5 s | 6 MB |
| curvature | 400 | 3 | 8.1 s | 21 s | 15 MB |
| scalar | 50 | 1 | 0.2 s | 0.2 s | 5 MB |
| scalar | 100 | 1 | 8.5 s | 8.2 s | 55 MB |
| scalar | 100 | 3 | 5.2 to 6.9 s | 13 to 16 s | 160 MB |
| scalar | 140 | 3 | 29 s | 83 s | 776 MB |
| tadpole-free | 100 | 3 | 5.3 s | 12 s | 160 MB |
| Weyl | 100 | 1 | 0.23 to 0.25 s | 0.23 s | 3 MB |

Ranges cover three runs and other rows are single runs. The machine is a laptop with an Intel
i7-1365U, rustc 1.99.1 and the default release profile, at revision `b76bc39`. Other
builds were running with a load average near 19 on 12 hardware threads, so
these are pessimistic and noisy. For instance the scalar run in the tour
took 4.0 s.

For curvature the number of operations modulo one prime grows as $O(N^3)$. For
scalar vertices we only prove $N^{O(\log N)}$, because about $\log_2j$ variables stay open.
Each thread holds its own tables, so memory grows with the number of threads.

## What has been checked

| Evidence | Range |
|---|---|
| [Lean](../lean/Canon/QuarticCounts.lean) proof of the formula and its elimination | every $n$, scalar and curvature |
| Kernel evaluation of the proved algorithm | scalar $n\le7$, curvature $n\le8$ |
| Enumeration of the group action in [Python](../tests/quartic_counts.py) | all five irreducibles, with and without loops, $n\le4$ |
| Sum over conjugacy classes | the four named kinds, $n\le9$, and further single values listed below |
| [Second elimination](../tests/quartic_residues.py) modulo unrelated primes | scalar and curvature, every $n\le100$ |
| Published scalar counts, OEIS [A129429](https://oeis.org/A129429) and [A085549](https://oeis.org/A085549) | all 40 terms of each |
| Published loop-free counts, OEIS [A129418](https://oeis.org/A129418) and [A129417](https://oeis.org/A129417) | every term with $1\le n\le25$ |
| Curvature dimensions computed with LiE by [Weingart](https://arxiv.org/abs/2404.16355) | stable entries for $n\le7$, all and connected |

The further class sums are 189930004 for 14 scalar vertices, 31106656655010
for 16 curvature tensors, 4208594 for 11 Weyl tensors and 4701 for 10
vertices without loops.

The residue check shares the generating function with the engine but none of
its code. It omits the engine's line products, parity rule, packed keys and
reconstruction. We ran it with the primes 999983, 1000003 and 7368787 (the
last for scalar vertices only). Three residues do not by themselves determine a
140-digit number. The count is exact by the bound and the reconstruction
argument, for which the implementation is tested and not formally verified.

Run the checks with

```sh
cargo test --locked quartic_counts
cargo test --release --locked quartic_counts -- --ignored
cargo build --release --locked --example quartic_counts
python3 tests/quartic_counts.py target/release/examples/quartic_counts --vertices 4
python3 tests/quartic_residues.py target/release/examples/quartic_counts
python3 tests/quartic_residues.py target/release/examples/quartic_counts --degree 100
(cd lean && lake build Canon.QuarticCounts)
```

The ignored test evaluates scalar vertices at degree 100. The residue check needs
numpy and takes about a minute at degree 100.

## Limits

* The curvature numbers are stable. They equal the dimension of the
  $O(N)$ invariants when the dimension $N$ of the metric is at least $2n$. In a
  lower dimension they are upper bounds. Four-dimensional curvature
  invariants beyond degree two need further identities.
* Invariants with an orientation tensor, derivatives of the curvature, free
  indices and several species of tensor are not covered.
* Vertices are identical and commute. Edges are undirected and carry a
  symmetric metric.
* These are counts. Symmetry factors and basis elements come from the
  [atlas](quartic.md).
* The accepted maximum degree is 10,000. Memory or time runs out long before that for
  scalar vertices. The largest completed runs are the ones in the table.
* Lean proves the mathematics and an executable reference. The Rust code,
  the modular reconstruction, the connected counts and the loop-free kinds have
  paper proofs and tests.

## Context

Counting graphs with given degrees by symmetric functions goes back to
[Read](https://doi.org/10.1112/jlms/s1-34.4.417). The Gaussian integral with one
variable per cycle length is the counting form of Wick's theorem of
[Getzler and Kapranov](https://arxiv.org/abs/dg-ga/9408003).
[De Mello Koch and Ramgoolam](https://doi.org/10.1103/PhysRevD.85.026007) count
scalar Feynman graphs with permutation groups and Burnside's lemma.
[Weingart](https://arxiv.org/abs/2404.16355) describes the algebra of stable
curvature invariants. We make no claim that the individual values are new.
The published tables that we compared stop at 40 scalar vertices and at
degree 7 for curvature.
