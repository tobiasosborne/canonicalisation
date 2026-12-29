# Can we trust an address in the atlas?

Ask for curvature coordinate `@123456789`. The [directory](../quartic-index.md)
returns local element 114 of diagram 1,960,280. The diagram has symmetry
factor $1/16$. An error in the dimension of a *different* diagram could
shift the address. It would survive a test that looked only at the total
dimension, or at whether this diagram is a valid one.

We compared two representations of the **entire degree-12 census**.
The [graph checker](../proofs/quartic-check.md) in Lean accepted 2,897,432
diagrams covering 1,192,568,192,774,434,123,539,907,640,625 labelled
matchings. Its sum of local curvature dimensions was 309,771,466.
[An independent Python pass](../../tests/quartic_join.py) found the
same keys and the same individual dimensions in the packed index.

## What was compared

1. The graph export lists a triangle of edge multiplicities, the order
   of the flag automorphism group and the local dimension. The index
   stores just the larger endpoints of the edges and cumulative stops.
   The two files have different orders.
2. Check strict key order and nondecreasing stops. For each graph, check
   the valences and form its key from the triangle. Require a unique
   hit by binary search. Require every index record to be hit once.
   Compare the local dimension with the difference of adjacent stops,
   taking the first interval to start at zero.
3. For seven ranks, use the first stop **strictly greater** than the
   rank. Check the Rust query against the independently recovered
   diagram, local rank, key and symmetry factor. In a separate round trip,
   expand each selected element into 4,096 weighted mate words. Reduce
   those words and subtract the named coordinate. All seven differences
   were zero.

| Basis rank | Diagram | Local rank | Flag order |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 32,916,739,307,706,777,600 |
| 1 | 1 | 0 | 62,342,309,294,899,200 |
| 77 | 69 | 10 | 37,748,736 |
| 16,396 | 4,310 | 3 | 1,024 |
| 5,000,000 | 277,806 | 3 | 128 |
| 123,456,789 | 1,960,280 | 114 | 16 |
| 309,771,465 | 2,897,431 | 119 | 48 |

The Python check tests the file correspondence. The seven expansions
exercise Rust in both directions. Neither establishes that every local
basis is independent and spans. That is the job of the separate
[packed replay](../proofs/quartic-index.md#independent-packed-file-replay).

## Reproduce the run

Use an empty output directory. The checks read the same files throughout.

```sh
set -euo pipefail
export LEAN_NUM_THREADS=3
cargo build --locked --release --example quartic --example quartic_index
(cd lean && lake build quartic-check)
d=$(mktemp -d)
f="$d/atlas.idx"
q=target/release/examples/quartic_index
"$q" build 12 "$f"
"$q" verify "$f"
target/release/examples/quartic export 12 > "$d/graphs"
lean/.lake/build/bin/quartic-check 12 < "$d/graphs"
sha256sum "$f" "$d/graphs"
ranks="0 1 77 16396 5000000 123456789 309771465"
python3 tests/quartic_join.py "$f" "$d/graphs" --queries "$q" --ranks $ranks
for k in $ranks; do
  { "$q" expand "$f" "$k" | tail -n +5; printf '=\n1 @%s\n' "$k"; } |
    "$q" compare "$f" | grep -Fx identity
done
```

The index came from `6059dbd` and the graph run from `0bc43d8`. The CPU
was an Intel Core i7-1365U under concurrent load. In this run the index
build took 8.36 s, the graph checker 1 h 6 min and the Python comparison
67.52 s including its seven queries. The original graph run piped the
export through `tee` to the checker. The graph export need not have stable
row order, so its digest identifies this particular input.

| File | Bytes | SHA-256 |
|---|---:|---|
| Index | 46,358,921 | `963811c52f52210fac862dd3e3b653c574d179810c9d6bb7530ebf78b6ab7027` |
| Graphs | 480,643,618 | `06828bcba94b261b53a4af737cabf6a07c3822fd3338b881ee664e63b97d4a69` |

For a quick check, `make atlas-check` also exercises the join on small
degrees, reverses the graph order, and deliberately omits and duplicates
graphs and changes a dimension.

## A second basis of ordinary contractions

A compact basis vector can combine thousands of terms. Can we select
one **actual contraction** for each coordinate instead? We ran the
[ordinary checker](../proofs/quartic-ordinary.md) over the complete
degree-12 export. Its final line was

```text
verified degree 12: 2897432 diagrams, 309771466 basis elements
```

An ordinary record supplies a graph and a list of binary masks. Each
mask selects a word with coefficient one. Lean reconstructs the local
action and checks that the chosen columns have odd determinant in the
specified integral coordinates. This implies independence over the
rationals. The number of independent columns is checked against the
dimension, and the graph coverage argument excludes omissions.
[`Ordinary.complete_sound`](../../lean/Canon/Quartic/OrdinaryAtlas.lean)
states the conclusion on typed records. It applies to the whole basis
modulo the four curvature relations. It does not assert that the Rust
solver's subsequent coefficient arithmetic will fit its machine types.

| Export | Graphs | Elements | Input bytes | Result |
|---|---:|---:|---:|---|
| Compact, degree 11 | 417,065 | 21,538,402 | 264,719,551 | Accepted |
| Ordinary, degree 11 | 417,065 | 21,538,402 | 155,460,810 | Accepted |
| Ordinary, degree 12 | 2,897,432 | 309,771,466 | 1,956,428,164 | Accepted |
| Compact, degree 12 | 2,897,432 | 309,771,466 | 3,551,418,256 | Accepted |

The degree-12 ordinary file came from `601759e`. Its SHA-256 was
`0e21ac49740f2f4c15b0369d82ef66fbc1eeaca276c318096314ed0f018c0e68`.
The checker built at `bda89b6` used Lean 4.37.1 with four threads.
On the i7-1365U under concurrent load, one generation took 29 min 25 s
and the replay took 1 h 24 min 30 s with a peak of 298,044 KiB. Generation
and replay ran separately. These single runs describe the work required
to reproduce the result.

```sh
set -eu
cargo build --release --locked --example quartic
(cd lean && lake build quartic-ordinary)
out=target/ordinary12.basis
target/release/examples/quartic ordinary-basis 12 > "$out"
wc -lc "$out"
sha256sum "$out"
LEAN_NUM_THREADS=4 lean/.lake/build/bin/quartic-ordinary 12 "$out"
```

A compact coordinate and an ordinary mask are different choices of
basis. A rank in the packed index always refers to a compact coordinate.

## Checking the explicit compact file

The packed directory contains no list of coefficients. To check the
producer's choice of **every compact element**, we also streamed its
full text export to [`quartic-compact`](../proofs/quartic-compact.md).
Lean reconstructed the local symmetries and frequency labels, compared
the descriptors and checked orbit mass and uniqueness over the whole file.
This run checks the compact descriptors. It does not expand all of them
into literal sums or check every operation of the Rust reduction API.

Both binaries were built from `071a804`. Lean accepted 2,897,432 diagrams
and 309,771,466 elements. The file's SHA-256 was
`e456f451ae96f783bce088d8b13432fd75f9740ba1bfd4f3d0387b5b1650965c`.
With four Lean threads, the checker took 26 min 4 s and reached
293,692 KiB peak resident memory. The producer and checker ran together
under concurrent load. Their elapsed times overlap.

```sh
set -euo pipefail
cargo build --release --locked --example quartic
(cd lean && lake build quartic-compact)
out=target/compact12.basis
target/release/examples/quartic basis 12 | tee "$out" |
  LEAN_NUM_THREADS=4 lean/.lake/build/bin/quartic-compact 12
wc -lc "$out"
sha256sum "$out"
```
