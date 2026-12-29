# Component analyses and joins of parts

[`components_bench`](../../examples/components_bench.rs) makes a graph, numbers
its vertices and slots at random and analyses it with an empty catalogue. Every
row below is one graph with several such numberings. The program checks that they
all give the same canonical form. Times are for `Assembly::analyse` alone. Peak
memory is that of the whole process, with the generated input.

The computer was busy with other work (load average 20 to 27 on 12 threads), and
times of one program differed by a factor of two between runs. Read the tables
for orders of magnitude and for the counts of nodes, which do not depend on the
load. Nothing here compares this program with other software.

## A million ports

Three numberings of each network. These are flat inputs. Every port is stored
and read.

| Network | Ports | Components | Least ms | Median ms | Largest ms | Peak MiB |
|---|---:|---:|---:|---:|---:|---:|
| Ring of 500,000 vertices | 1,000,000 | 1 | 4,980 | 5,761 | 6,165 | 412 |
| Binary tree of 500,001 vertices | 1,000,000 | 1 | 11,093 | 13,931 | 18,969 | 537 |
| Torus, 500 × 500 | 1,000,000 | 1 | 9,111 | 9,501 | 9,619 | 435 |
| 16,667 copies of one cubic graph on 20 vertices | 1,000,020 | 16,667 | 5,655 | 8,739 | 12,427 | 154 |
| 20,834 copies of eight cubic graphs on 16 vertices | 1,000,032 | 20,834 | 4,409 | 4,460 | 4,925 | 155 |

Copies have different numberings, so the catalogue recognises few of them by
their numbering and searches the others. An earlier version took 35 to 45 s for the
tree. It scanned the whole path of the search again for every symmetry.

## Against the coset search on all ports

The column *dense* is `OpenNetwork::analyse`, which searches the group on all
ports and builds its stabiliser chain. Both programs got the same networks, and
the orders agreed in all 84 cases. The dense search also returns the least mate
word of the whole network, which the component analysis does not. Seven numberings
each, medians in milliseconds.

| Network | Ports | Components | Dense |
|---|---:|---:|---:|
| Star with 4 leaves | 8 | 0.02 | 0.07 |
| Star with 16 leaves | 32 | 0.09 | 3.90 |
| Star with 32 leaves | 64 | 0.15 | 31.7 |
| Ring of 8 vertices | 16 | 0.05 | 0.47 |
| Ring of 32 vertices | 64 | 0.14 | 38.3 |
| Ring of 64 vertices | 128 | 0.23 | 468 |
| Cubic graph on 8 vertices | 24 | 0.10 | 1.25 |
| Cubic graph on 16 vertices | 48 | 0.26 | 18.8 |
| Cubic graph on 32 vertices | 96 | 0.63 | 189 |
| Cubic graph on 20 vertices | 60 | 0.37 | 23.1 |
| Two copies of the last | 120 | 0.77 | 536 |
| Ring with 16 double lines | 96 | 0.32 | 104 |

There was no crossover. The component analysis was faster from 8 ports on. In
separate trials the dense search did not finish within 20 s for a cubic graph on
100 vertices.

## Joins of parts

[`components_parts_bench`](../../examples/components_parts_bench.rs) joins
different random cubic graphs with four open legs in a balanced tree, two wires
for each pair. *All* analyses the leaves and joins them. *Change* replaces one
leaf and repeats the joins above it. *Whole* analyses the expanded network with
its cuts marked, as an edit inside one large component would require. It gave the
same order every time. Each of seven trials times a build and one change.
The *Whole* column pools the fourteen analyses before and after the
changes, excluding expansion. Times are medians in milliseconds.

| Leaves | Vertices in each | Ports | All: leaves + joins | Change | Whole | Whole / change |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 100 | 2,400 | 4.39 + 0.05 | 0.61 | 4.00 | 7 |
| 64 | 100 | 19,200 | 53.0 + 0.36 | 0.81 | 49.3 | 61 |
| 64 | 1,000 | 192,000 | 360 + 0.38 | 5.76 | 402 | 70 |
| 256 | 1,000 | 768,000 | 780 + 0.75 | 3.42 | 923 | 270 |

The first build costs as much as one analysis of the whole network. The gain is
in the changes, and it grows with the number of leaves.

Small leaves do not gain. Adding one Riemann tensor at a time costs a leg search
of about 27 µs, which is more than the tensor costs in a full analysis.

| Chain of Riemann tensors | Ports | Joins ms | Whole ms |
|---|---:|---:|---:|
| 1,000, one at a time | 4,000 | 28.2 | 7.09 |
| 100,000, one at a time | 400,000 | 2,712 | 670 |
| 1,024 by doubling | 4,096 | 0.44 | 6.22 |
| 2⁶⁰ by doubling | 2⁶² | 1.60 | not possible |

The last row describes 60 joins. It is not a flat input. Its order
$4\cdot2^{2^{60}-1}$ is checked in the [tests](../../tests/components/parts.rs),
and the first eight levels are compared with the expanded network.

## Where the search is slow

| Network | Ports | Nodes | Median ms |
|---|---:|---:|---:|
| Cubic graph on 10,000 vertices | 30,000 | about 30,000 | 2,307 |
| Cai–Fürer–Immerman graph over a cubic graph on 40 vertices | 1,200 | 876–1,267 | 38.8 |
| The same on 80 vertices | 2,400 | 2,743–3,196 | 138 |
| The same on 160 vertices | 4,800 | 9,252–12,223 | 462 |
| Latin square graph of $\mathbb Z_{10}$ | 2,700 | 26–44 | 51.2 |
| Latin square graph of $\mathbb Z_{20}$ | 22,800 | 81–139 | 1,582 |

- A regular graph without symmetry needs one node for each port, because
  refinement separates nothing before the first choice.
- Over random cubic graphs the Cai–Fürer–Immerman construction roughly triples
  the nodes when the graph doubles. One trial on 640 vertices took 154,184 nodes
  and 7.5 s. Other base graphs can be much worse. The [proof](../proofs/components.md#cost)
  cites an exponential lower bound for this kind of search.
- In dense graphs each node is expensive. One trial on $\mathbb Z_{30}$ took
  22 s.
- A star is quadratic, since every choice sorts all slots of its centre. A star
  with 1,000 leaves took 65.8 ms.

## Reproduction

Raw samples with nodes, orders and peak memory in KiB:
[dense](components-dense.csv), [flat](components-flat.csv),
[million](components-million.csv), [parts](components-parts.csv),
[hard](components-hard.csv). The file *flat* contains sizes between those above.
In *parts*, the ports in the rows `leaves` are those of one leaf.

```sh
cargo build --release --locked --example components_bench --example components_parts_bench
python3 benches/components.py target/release/examples/components_bench \
  target/release/examples/components_parts_bench docs/measurements
```

The programs were built from an export of
`7e300fd684caa9c1704abe5a6aff2840afaafca8` and run on 29 December 2026. Intel
Core i7-1365U, 32 GB, Linux 7.0.0-44-generic x86_64, Rust 1.99.1 (58cf8f9c3),
Python 3.12.3, GNU time. Default release profile, no extra compiler flags, one
process at a time, no CPU pinning. Seeds are fixed, so the networks and node
counts can be repeated. The separate trials mentioned above were single runs of
earlier versions without stored samples.
