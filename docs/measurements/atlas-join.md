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
