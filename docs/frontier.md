# What makes a contraction hard?

Try to canonicalise a single product of 546 rank-17 tensors. Every slot
has the same type. Each factor contracts with 17 others. Each pair of
factors on one side has exactly one common neighbour on the other. These
conditions hold for several **different** projective planes. Counting
neighbours, even in pairs, tells us very little about which one we have.

A different kind of difficulty is to find *all* relations between products.
Commuting two covariant derivatives can introduce an extra curvature
factor. A search restricted to relabelling a single product cannot cross
that boundary.

This page distinguishes the benchmarks we can run, the physical questions
they model, and the next problems. Sizes describe inputs and answers.
A large symmetry group can make a good algorithm faster.

## Start with a pair of small traps

```sh
make frontier-check
python3 benches/frontier.py
target/release/canon-tensor --show target/frontier/petersen-alternating.tensor 100000
target/release/canon-tensor --show target/frontier/pg-2-alternating.tensor 100000
```

An identical alternating tensor sits at each vertex, and every edge
contracts two slots with a symmetric metric. The Petersen contraction
vanishes. The incidence graph of the Fano plane, with different tensor
kinds for points and lines, survives. The answer depends on the **sign of
the action** of the graph symmetries.

[The offline test](../tests/frontier_replay.py) covers six graphs, symmetric
and alternating slots, and a separate product of 13 algebraic Riemann
tensors. It repeats every calculation after renaming every dummy, shuffling
factors and acting on slots. Every alternating rewrite includes an odd
slot permutation in total. Changing the sign of a surviving product and
leaving a zero unchanged are separate assertions. The test also checks
the order of the full move group and independent graph stabiliser orders
where applicable.

## Six large inputs, with external answers

Get the original DIMACS files from the
[nauty and Traces collection](https://pallini.di.uniroma1.it/Graphs.html).
The first command downloads the
[CFI archive](https://pallini.di.uniroma1.it/library/undirected_dim/cfi.zip)
and the [plane archive](https://pallini.di.uniroma1.it/library/undirected_dim/pp.zip).
Subsequent runs can use `--public` offline. The script checks the archive
and member digests, reads only the named members and writes generated
data under `target/frontier`. No third-party data ships in the library.

```sh
python3 benches/frontier.py --fetch
python3 benches/frontier.py --public > target/frontier/manifest.csv
python3 benches/frontier_reference.py --public > target/frontier/orders.csv
diff -u docs/data/frontier.csv target/frontier/orders.csv
```

The last two commands use `dreadnaut` (Traces mode) and SymPy. Specify
`--dreadnaut /path/to/dreadnaut` if needed. The
[reference computation](../benches/frontier_reference.py) checks that
each returned generator is a colour-preserving automorphism, determines
its sign by two different counts, and computes the exact order of the
generated group. The claim that the generators give the *full* group
depends on Traces. This is external evidence. The Rust tensor solver and
the Lean kernel play no part in constructing the
[reference table](data/frontier.csv).

| Graph | Factors | Slots per factor | Contractions | Order of the colour-preserving group |
|---|---:|---:|---:|---:|
| `cfi-194` | 1,940 | 3 | 2,910 | $2^{98}$ |
| `cfi-198` | 1,980 | 3 | 2,970 | $2^{100}$ |
| `cfi-200` | 2,000 | 3 | 3,000 | $2^{101}$ |
| `pp-16-3` | 546 | 17 | 4,641 | 442,368 |
| `pp-16-19` | 546 | 17 | 4,641 | 3,840 |
| `pp-16-20` | 546 | 17 | 4,641 | 12,288 |

None of these six groups has an odd generator for our alternating slot
convention. The six alternating tests should survive. Our recorded run
used Traces in nauty 2.8.8 and SymPy 1.12. We also obtained the same
orders with bliss 0.77 for every case except `pp-16-19`, which exceeded
a three-minute wall limit under concurrent load. Traces completed that case.
The [2026 parallel labelling study, pp. 7–8](https://dgrosu.eng.wayne.edu/_resources/pdfs/hpec26-iso.pdf#page=8)
reports 108,664,902 refinements for `pp-16-19` in its implementation.
That counter belongs to one algorithm. It does not measure work in our
solver, and the paper's data do not establish a lower bound.

**Initial Rust result.** At `dfbeb6e` the general `canon-tensor --answer`
path solved both notations of all the offline examples. With a search
budget of 100,000, it fell back to the dense action and rejected
`cfi-200` and `pp-16-19` in both symmetry conventions at its $2^{26}$
entry limit. A refusal is a failed challenge. No canonical word or sign
was inferred from it. Compare graph algorithms by group order, sign,
and agreement under relabelling. Literal word comparison also requires
the same ordering convention.

## Checking the sparse solver against Traces

The [sparse graph solver](proofs/sparse.md) at `48be7c8` solved all
six public graphs. The original and four seeded relabellings of each
gave the same representative and the **same permutation subgroup as
Traces** in the input numbering. We also ran this check on the six
small graphs. All alternating signs agreed with the reference.

Run the [independent comparison](../tests/sparse_reference.py) after the
reference commands above. It uses the saved `.traces` files.

```sh
cargo build --locked --release --bin canon-sparse
target/release/canon-sparse --graph target/frontier/pp-16-19.dimacs
python3 tests/sparse_reference.py target/release/canon-sparse --public --traces --relabels 4
```

For each trial we shuffle vertices, reverse individual edges and shuffle
the edge list. We reconstruct the graph using the returned transporter,
then conjugate the generators back to the original vertex numbering.
Each must preserve every colour and edge. We compute the orders of the
two generated subgroups and of the group generated by their union. If
all three orders agree, both finite subgroups equal their common
overgroup. This would detect different subgroups of the same size.

The test uses explicit closure for the small examples, binary elimination
for the CFI actions after verifying their translation structure, and
SymPy for the large planes. The group comparison is independent of the
solver's order calculation. It tests the returned graph data. The graph
labelling convention differs from the least-word tensor convention.

## Why this encoding tests tensor canonicalisation

**Given** a connected simple regular graph with labelled vertex colours.
Choose an order of the incident edges at each vertex. Use one commuting
even tensor kind per colour, one dummy per edge, symmetric metric, and
the full symmetric group on slots. Either every local transposition
has positive sign or every one has negative sign. Names are absent.
The plane files specify two colours, one for each side. The CFI files
specify none. The [converter](../benches/frontier.py) preserves that
distinction and checks every join and meet in the plane files.

**Claim.** Its unsigned stabiliser projects bijectively to the
colour-preserving graph automorphisms. An alternating product vanishes
under these moves exactly when some automorphism acts oddly on the slots.

> **⟨1⟩1.** A stabilising move sends factors to factors of the same
> kind and contracted pairs to contracted pairs. It therefore induces a
> colour-preserving graph automorphism.
>
> **⟨1⟩2.** An automorphism determines where every edge goes because the
> graph has no multiple edges or loops. This determines all slot images,
> dummy names and orientations of the two ends. All these moves are legal.
> They give the unique lift. The two constructions undo each other.
>
> **⟨1⟩3.** In vertex order, the sign on incidences is the product of
> local slot signs times the vertex sign raised to the rank. In edge order,
> exchanging blocks of two is even. Each reversed edge contributes a
> minus. The two signs on incidences agree since a change of numbering is
> conjugation. Thus for an automorphism $p$ of a rank-$d$ example with
> $r$ edge reversals, the local product is $(-1)^r\operatorname{sgn}(p)^d$.
> It is a character. A negative value occurs exactly when a generator
> has one. Apply [signed cancellation](proofs/signed.md). QED.

**Exact orders for CFI.** On each vertex orbit the reference script
checks that the generators act as translations on at most two bits.
Concatenate their displacement vectors. Composition is XOR, and a
zero displacement on every orbit fixes every vertex. Thus the group
embeds faithfully in a binary vector space, and the order is two raised
to the row rank. This check is an observation about the input generators.
It does not assume the graph's construction or a prescribed answer.

These two arguments justify the external benchmark. They do not turn
the Python parser, reference programs or table into a Lean proof.

## Physics problems in increasing scope

- **Four-loop QED with fixed external labels.** The
  [FeynGame paper](https://d-nb.info/1371934436/34#page=2) gives 10,584
  one-particle-irreducible $e^+e^-\to\gamma\gamma$ graphs. In our
  [QED example](../examples/qed.rs) use `1 2 4 --proper --verify`.
  Include odd closed fermion cycles to reproduce this count.
  `--furry` asks a different question. Compare physical signs, orders
  and filters separately from the graph count.
- **A connected $R^{13}$ contraction.** On $\mathbb Z/13$ join each
  vertex to its neighbours at displacements $\pm1,\pm3$. Assign neighbours
  in increasing order to the slots. `curvature-13-riemann.tensor` allows
  pair antisymmetry and exchange. The graph group is only an upper
  bound on the permitted stabiliser. Bianchi reduction belongs to the
  [linear quotient](quartic.md). This example tests a monomial beyond
  the stored atlas. It is not a proposed size record.
- **Curvature with derivatives.** [Invar, Table 1](https://arxiv.org/pdf/0802.1274#page=8)
  gives a particularly revealing test on factors with derivative orders
  $\{0,1,3\}$. It starts with 3,237 canonical forms, 3,099 after excluding
  products, and ends with 42 in the paper's final column. Match the
  intermediate spaces too. Algebraic and differential Bianchi, derivative
  commutators and four-dimensional identities are distinct operations.
- **Completed primitive $\phi^4$ graphs.** The
  [period project](https://paulbalduf.com/research/statistics-periods/)
  and [public data](https://doi.org/10.5683/SP3/NLEDGH) separate graph
  isomorphism, period symmetries and integration. A census of quartic
  vacuum diagrams answers a different question. Start by identifying
  which completions pass the primitive filter. Then compare classes under
  additional permitted transformations.
- **Loop-momentum changes and integral reduction.** The
  [massless pentabox examples](https://arxiv.org/abs/2507.11140)
  include high numerator ranks. A legitimate change of variables
  must preserve the declared masses, external kinematics and denominators.
  [Reduze 2](https://arxiv.org/abs/1201.4330) illustrates the role of
  matroids. Solving the subsequent integration-by-parts system is a
  separate computation.

For a historical contraction control, use the whole-pair permutation
family in [Niehoff, section 5.4](https://arxiv.org/pdf/1702.08114#page=44)
and the [paired wiring guide](paired.md). For ordinary signed words, see
[the external SymPy checks](measurements/sympy-replay.md).
