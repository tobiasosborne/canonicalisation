# All completed primitive graphs, directly

At thirteen loops $\phi^4$ theory has 755,643 completed primitive graphs. The census
constructs each of them once from the empty graph, in canonical form and with its symmetry
order, in 0.6 seconds and 4 MB of memory. It stores no graphs and compares none. We ran it
through **fifteen loops**, where 82,698,184 graphs remain of 86,221,634 candidates.

* [What the graphs mean and which of them have equal periods](primitive.md)
* [Structured proofs and trust boundaries](proofs/primitive-census.md)
* [Rust interface](../src/primitive/census.rs) and
  [command-line example](../examples/primitive_census.rs)

A completion has $n=L+2$ vertices if its decompletions have $L$ loops. The commands take $n$.

## Try it

```sh
export CARGO_BUILD_JOBS=1
cargo build --locked --release --example primitive_census
C=target/release/examples/primitive_census
"$C" list 7
"$C" count 13 --detail
"$C" label 7 6-5 6-4 6-3 6-2 5-4 5-3 5-1 4-2 4-0 3-1 3-0 2-1 2-0 1-0
```

`list` prints the group order and the edges of every graph. The two graphs at five loops have
orders 14 and 48. `label` renames any connected simple quartic graph to this list's
representative. It also reports the group order, one vertex per orbit and either a small cut or
three separating vertices, if there are any.

In Rust the same graphs arrive in a callback.

```rust
use canonicalisation::primitive::census::{label, visit};

visit(15, |edges, order| {
    // Sorted pairs u < v, and the order of the vertex automorphism group.
})?;
let (position, order) = label(n, &edges)?; // vertex v becomes position[v]
```

`visit` accepts 3 to 32 vertices. The number of graphs, not this bound, limits the census.
At $n=3$ it emits the double triangle, whose vertex order is 6. Its three pairs of parallel edges
can be exchanged independently, which gives a further factor of 8 for half-edges.
There is no graph at $n=4$. `label` works for the same range. Its cost grows with the group order.

## Results

| $L$ | $n$ | Connected | No cut vertex | No 2-edge cut | **Primitive** | Irreducible | Decompletions |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 3 | | | | 1 | 1 | 1 |
| 2 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3 | 5 | 1 | 1 | 1 | 1 | 1 | 1 |
| 4 | 6 | 1 | 1 | 1 | 1 | 1 | 1 |
| 5 | 7 | 2 | 2 | 2 | 2 | 1 | 3 |
| 6 | 8 | 6 | 6 | 6 | 5 | 4 | 10 |
| 7 | 9 | 16 | 16 | 16 | 14 | 11 | 44 |
| 8 | 10 | 59 | 59 | 58 | 49 | 41 | 248 |
| 9 | 11 | 265 | 264 | 262 | 227 | 190 | 1,688 |
| 10 | 12 | 1,544 | 1,542 | 1,532 | 1,354 | 1,182 | 13,094 |
| 11 | 13 | 10,778 | 10,768 | 10,726 | 9,722 | 8,687 | 114,016 |
| 12 | 14 | 88,168 | 88,126 | 87,915 | 81,305 | 74,204 | 1,081,529 |
| 13 | 15 | 805,491 | 805,281 | 804,108 | 755,643 | 700,242 | 11,048,898 |
| 14 | 16 | 8,037,418 | 8,036,251 | 8,028,714 | 7,635,677 | 7,160,643 | 120,451,435 |
| 15 | 17 | 86,221,634 | 86,214,189 | 86,159,508 | 82,698,184 | 78,270,390 | 1,393,614,379 |

The third to fifth columns count simple quartic graphs. *Irreducible* graphs are not products,
that is, no three vertices separate them. *Decompletions* are the orbits of vertices, the
primitive four-point graphs with unlabelled legs.

The sum of symmetry factors has an independent value. The last column of the following table was
computed from zero-dimensional field theory, without any graphs. The enumeration gives the same
integers for every $n$ through 17.

| $n$ | Primitive with trivial group | Primitive with symmetry | Labelled graphs $\sum n!/\lvert\mathrm{Aut}\rvert$ |
|---:|---:|---:|---:|
| 15 | 637,463 | 118,180 | 904,483,078,451,152,200 |
| 16 | 6,718,415 | 917,262 | 149,561,682,720,248,799,000 |
| 17 | 74,610,078 | 8,088,106 | 27,905,529,590,818,503,624,000 |

## Comparison with published data

| Source | What agrees |
|---|---|
| [OEIS A006820](https://oeis.org/A006820) | The connected column through $n=17$ |
| Balduf, [JHEP 11 (2023) 160](https://arxiv.org/abs/2305.13506), Table 2 | All columns from $L=3$ to 15 |
| The same article, Table 3 | $24n\sum1/\lvert\mathrm{Aut}\rvert$ for $L=5$ to 18, from the field theory |
| Schnetz, [Quantum periods](https://arxiv.org/abs/0801.2856), Table 1 | Primitive and irreducible counts through $L=14$ |
| Balduf, [Feynman periods in φ⁴ theory](https://doi.org/10.5683/SP3/NLEDGH) | Every graph through $L=13$, with its group order, number of decompletions and whether it is a product |

Beyond thirteen loops the data set contains samples. We checked the entire fourteen-loop
sample and only the prefixes listed below at higher orders. Every graph checked passed
the primitive test and matched the published group order and number of decompletions.
No two graphs in a checked sample were isomorphic.

| $L$ | Graphs compared | Extent |
|---:|---:|---|
| 14 | 858,163 | the entire sample |
| 15 | 103,207 | first 8 MiB of the compressed file |
| 16 | 135,495 | first 8 MiB |
| 17 | 140,496 | first 8 MiB |
| 18 | 141,653 | first 8 MiB |

The data are licensed under CC BY 4.0 and not part of this repository. The comparison
program downloads them into `target/periods-data` and verifies pinned digests. It reads
the edge list and the Nickel index of each graph, which must agree. No numerical period is
used or checked.

```sh
# 2 MB, about a second. The default is 3 to 11 loops.
python3 -I tests/primitive_census_data.py "$C" --fetch
# 94 MB for thirteen loops, 72 MB for the entire sample at fourteen.
python3 -I tests/primitive_census_data.py "$C" --fetch --loops 12 13 14 15 16 17 18
```

Without `--fetch` the program works offline and stops at the first missing file.

## Offline checks

```sh
# Seconds. All labelled graphs through n = 8, the multigraph atlas through n = 8,
# published counts through n = 12, cuts and triples from the definition.
cargo test --locked --test primitive_census
# A minute in a release build. All 1,024,380 labelled graphs at n = 9, the
# atlas through n = 12 with exhaustive cuts, and published counts through n = 16.
cargo test --locked --release --test primitive_census -- --ignored --test-threads 1
# Exact sums of symmetry factors, compared with the enumeration.
python3 tests/primitive_census_mass.py "$C" --through 16
```

The [multigraph atlas](quartic.md) enumerates loops, parallel edges and disconnected
diagrams with a different program. After removing these and all graphs with small cuts, its
set of canonical matrices and vertex orders equals the census through $n=12$. The
comparison stops there because the atlas does. The filter in this test inspects every subset
of vertices.

## Long runs

```sh
"$C" count 17 --detail --parts 64 target/census-17.log
```

This divides the search into 64 parts and appends one line to the log after each of them. The
same command resumes an interrupted run. The parts are independent and can run anywhere,
as `visit_part` and `Tally::merge` do in Rust. One process uses one thread.

**Sixteen loops are not verified.** This page claims no result for `count 18`. A finished run
should reproduce Balduf's Table 2, with 952,538,165 primitive graphs of 985,870,522 connected
ones, and the exact sum 5,835,713,209,155,558,152,424,000. The table has no irreducible count
at $L=16$, so that number would lack an independent check.

## Method and cost

The generator fills the adjacency matrix row by row and keeps only numberings that can still be
the greatest one. A competing numbering that ties sleeps until the row it needs exists. Missing
degrees that no graph realises end a branch early. The edges among the last five vertices come
from a table of 1,024 graphs. Ties at the end count the automorphisms, so no separate
symmetry computation is needed.

The filter exploits that moving a vertex across a cut cannot widen it if at least two of its
neighbours are on the other side. A set that grows in this way from a triangle usually
absorbs the entire graph, which excludes every small cut without a single flow.

User time in seconds of the entire process, median of five, on one performance core of an
Intel i7-1365U that was not otherwise idle, with Rust 1.99.1 and default compiler flags.

| $n$ | Connected graphs | `count` | `count --detail` | Per connected graph |
|---:|---:|---:|---:|---:|
| 13 | 10,778 | 0.015 | 0.021 | |
| 14 | 88,168 | 0.074 | 0.116 | 0.84 µs |
| 15 | 805,491 | 0.585 | 0.987 | 0.73 µs |

[benches/primitive_census.py](../benches/primitive_census.py) repeats this measurement and prints
all samples. The runs through $n=17$ used `--detail` at low priority next to other work, on
changing cores. They took 33 seconds at $n=16$ and 232 seconds at $n=17$, with less than 6 MB
of memory. We have not timed other generators on this machine.

## Limits

* The census treats isomorphism only. Graphs with equal periods stay separate. See
  [the quotient by period identities](primitive.md).
* Legs of decompletions are not labelled. With fixed labels the count is
  $4!\,n\sum1/|\mathrm{Aut}|$ for $n\ge5$, which the exact sums give directly.
* The proofs in this chapter are on paper. The Rust program is tested against them, not
  verified. Use the [Lean checker](primitive.md#check-a-graph-from-scratch) for an individual graph.
* The planar columns of the published tables are not reproduced.
