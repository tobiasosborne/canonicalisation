# One quartic gluing, three readings

Start with two vertices and four lines between them. The
[example](../examples/glued.rs) canonicalises the closed matching once.
It keeps the cut, the transport and the symmetries needed for three
different questions. This is one route through [Wick assembly](wick.md).
For a catalogue of partial typed joinings see [open networks](open-networks.md).

## Replay your own slots

Run from the repository root. Keep the input file separate from the answer.

```sh
cargo build --locked --example glued --example quartic
(cd lean && lake build canon-glued-check)
cat > target/four.input <<'EOF'
quartic-gluing-v1 1 1
left 4 4 4 4
right 4 4 4 4
joining 4 0 1 2 3
EOF
target/debug/examples/glued certify target/four.input target/four.claim
lean/.lake/build/bin/canon-glued-check target/four.input target/four.claim
```

The first line counts vertices on each side. Each vertex has four slots.
Number the slots on **each side** from zero. A mate equal to the row
length marks a free slot. Number just the free slots in increasing order.
The joining gives the count followed by the right rank for each left
rank. It must use every leg exactly once. Here Lean reconstructs the
closed word `4 5 6 7 0 1 2 3`. It checks the answer against these slots.

```text
verified 2 vertices
orders 48 24 24 2 24
left 24 24 1
right 24 24 1
signs + 0 + + 0
basis 1
1 -2 1
```

### Count the symmetries

The `orders` row gives the full group order, labelled orbit size,
marked group order, placements of this cut and boundary matchings in
this joining's orbit. Each side gives its order, image on the legs
and kernel fixing every leg. Here each piece permits all $4!$ leg
permutations. The marked group can permute the lines simultaneously.
Forgetting which side is left also admits vertex exchange. With
factorial-normalised scalar vertices the symmetry weight goes from
$1/24$ to $1/48$.

Change both piece rows to `1 0 4 4` and the last row to `joining 2 0 1`.
Each loop now has an independent flip. Each side reports `4 2 2`.
The orders become `16 72 8 2 2`. Only two gluings vary the attachment
at fixed pieces. Eight symmetries preserve the marked result.

### Read the signs

The five entries are alternating slots and alternating vertex exchange
on the full group, the same two with the cut marked, then alternating
left slots alone. A surviving sign is relative to the reported transport.
For a marked reading the destination includes the transported cut.

In the first example, swapping two lines reverses both slot signs,
so their product survives. Alternating only the left slots forces zero.
Vertex exchange forces zero only once the cut is forgotten. An odd
permutation of **open** legs alone cannot justify throwing away a piece.
With an internal loop the flip already fixes every free leg.

### Read the curvature coordinates

Each basis row is a mask, signed numerator and positive denominator.
Start at the representative. At a set bit read `acdb` in place of
`abcd`, with vertex zero in the low bit. Here the square equals $-2$
times the mask-1 crossed contraction after pair symmetry and Bianchi.
Use the [ordinary solver](quartic.md#fast-basis-replay) to compare.

```sh
target/debug/examples/quartic ordinary-reduce 4 5 6 7 0 1 2 3
make glued-check
```

The test replays all 105 labelled two-vertex matchings and additional
cuts and tries corrupted proofs. For two vertices it compares with an
[independent enumeration](../tests/data/README.md). For larger diagrams
the comparison is the ordinary solver, which shares its canonical form
and basis code with this example. It includes empty boundaries and a
change of free-leg ranks.

## Reading the claim file

The whitespace-delimited `glued-v1` file starts with `mates`,
`representative` and `transport`, each of length $4n$. The transport
and all generators list the new position of each old slot. After the
orders, side counts and signs shown above come four counted blocks,
`full-generators`, `marked-generators`, `left-generators` and
`right-generators`. Rows within a block must be distinct. The first
two use all $4n$ slots. The last two use local slots, starting at zero
on each side. Lean shifts the right block by the left slot count and
fixes the opposite slots. Finally `basis` counts the triples, including
zero coordinates. A mask must fit in $n$ bits and fractions must be
reduced. Extra tokens fail replay.

The checker is stricter than the mathematics in two places. The basis
masks must be independent modulo two, so some valid rational bases are
refused. Each piece must list generators of its boundary kernel among
its rows. A kernel that appears only as a product of listed rows is
refused. Numbers may carry leading zeros, so two different files can
state the same claim.

## From Rust

Use [`Gluing::new`](../src/glued.rs) with `None` for a free slot, or
`Gluing::cut` for an existing closed word. A prepared `Piece` can be
joined repeatedly. `Gluing::write` saves the problem. `analyse` produces
the answer and `Analysis::write_certificate` saves its claim.
`Analysis::canon` borrows the unmarked representative, the transport
coset and coefficient data. Use `marked_generators` and `marked_mixed`
on the analysis for the cut-dependent questions. The older `export`
command writes both files given a cut and a closed word.

The file checker accepts at most twelve vertices including empty sides.
It covers complete joinings of identical quartets, with rational algebraic
curvature in stable dimension. A failure to produce or replay a certificate
gives no mathematical verdict. The [proof](proofs/glued.md) states the
order on representatives, what Lean checks, and why reducing a piece
first is valid when the boundary labels travel with it. Identifying
the composed result with the reported sign of a cut reading also needs
a transport that keeps the cut in place. The producer does not always
choose one. The
[incidence proof](proofs/flag-incidence.md) shows that each boundary
kernel is a normal subgroup and identifies the quotient.
