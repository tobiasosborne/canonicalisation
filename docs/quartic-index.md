# Querying the quartic atlas

The index assigns a scalar rank to each diagram and a global rank to each
element of its compact rational curvature basis. Both start at zero.
It includes empty and disconnected diagrams. A single graph may have
many curvature coordinates. The ordinary contraction masks use a separate
basis and do not have these global ranks.

## Try a small identity

```sh
export CARGO_BUILD_JOBS=2 LEAN_NUM_THREADS=2
cargo build --release --example quartic_index --locked
(cd lean && lake build quartic-index)
q=target/release/examples/quartic_index
f=target/degree-2.idx
"$q" build 2 "$f"
"$q" verify "$f"
lean/.lake/build/bin/quartic-index "$f" 2
"$q" basis "$f" 2
"$q" rank "$f" 4 7 5 6 0 2 3 1
```

`build` creates a new file and refuses to overwrite an existing one.
`verify` rebuilds the exact Rust directory and compares every byte.
The independent Lean checker reads the packed file directly. It
constructs every graph's stabiliser and compact basis, checks each
cumulative offset and requires complete coverage. With a rank it
also reports the descriptor found during this replay. Query commands
assume the contents remain unchanged after verification.

The `rank` command accepts a raw mate word and returns its scalar rank,
basis interval and transport to the representative. The third diagram has
four parallel edges. Its symmetry
factor is `1/48`. Both programs give the same selected element.

```text
basis @2  diagram 2  local 0  descriptor (1, 1, 0, true)
```

A mate word lists the flag paired with each position in order. Count from
zero. Each set of four positions represents an ordered `R_abcd`. Read
[the atlas conventions](quartic.md) for the action and basis descriptors.
The following equation is `2 R_abcd R_acdb = -R_abcd R_abcd` with all
indices contracted using a metric. The second line of input separates
the two sides.

```sh
"$q" compare "$f" <<'END'
2 4 7 5 6 0 2 3 1
=
-1 4 5 6 7 0 1 2 3
END
```

This returns `identity`. Each line starts with a signed integer or a
fraction with positive denominator. Follow it with a mate word of the
indexed degree or `@` and a rank. The right side defaults to zero.
With only the crossed term, the first nonzero difference identifies
one separating coefficient, followed by the sparse left minus right sum.

```sh
echo '1 4 7 5 6 0 2 3 1' | "$q" compare "$f"
```

```text
separating @2  -1/1 != 0/1
-1/1 @2
```

For the reverse operation `expand` prints the descriptor, key, representative
and symmetry factor, then one weighted mate word per nonzero binary mask.
Different masks can yield identical words. The following feeds all terms
back through the raw reducer and compares with the original element.

```sh
{ "$q" expand "$f" 2 | tail -n +5; printf '=\n1 @2\n'; } | "$q" compare "$f"
```

## Scale up and seek

```sh
f=target/degree-12.idx
"$q" build 12 "$f"
"$q" diagram "$f" 1960280
"$q" basis "$f" 123456789
"$q" sample "$f" 12863846592010779305
"$q" sample-diagram "$f" 12863846592010779305
```

Here `@123456789` is element 114 of diagram 1,960,280, with descriptor
`(450, 1, 0, false)`. Its diagram has symmetry factor `1/16`. The last
basis rank is 309,771,465. A direct diagram lookup seeks to its record and
the preceding end. Basis lookup uses binary search on ends and builds only
the selected local basis.

Supply a **uniform 64-bit word** to `sample` for a uniform curvature
position, or to `sample-diagram` for a uniform topology. The fixed number
above is just a reproducible example. On rejection use a fresh independent
word. The first law weights a graph in proportion to its dimension, while
the second gives each graph equal probability. Neither samples uniformly
from labelled matchings.

In Rust, [`Atlas`](../src/quartic/index.rs) builds a sorted directory
in memory. `entries()` iterates over keys and half-open basis intervals.
`entry(i)`, `rank(key)`, `position(k)` and `basis_rank(position)` provide
both inverse pairs. `AtlasReader` supports the same rank operations on
disk. `AtlasReader::open_trusted` performs seeks without
loading the directory. Use `Atlas::verify` for untrusted data before
reusing the same bytes. It regenerates one degree and so can be expensive.
The unindexed [`visit`](../src/quartic/graph.rs) callback can stream
topologies without keeping a directory. Its traversal order is unspecified.

## Sparse algebra without an index

```rust
use canonicalisation::quartic::{Fraction, Sparse};

let mut a = Sparse::default();
a.add(Fraction { numerator: 1, denominator: 2 },
      &[4,5,6,7,0,1,2,3])?;
let mut b = Sparse::default();
b.add(Fraction { numerator: -1, denominator: 1 },
      &[4,7,5,6,0,2,3,1])?;
assert!(a.separate(&b).is_none());
b.add(Fraction { numerator: 1, denominator: 3 },
      &[4,7,5,6,0,2,3,1])?;
let difference = a.separate(&b).unwrap();
assert!(difference.verify(&a, &b));
let (graph, element) = difference.position.resolve().unwrap();
assert_eq!(graph.flag_order(), 48);
assert_eq!(element.descriptor(), (1, 1, 0, true));
# Ok::<(), Box<dyn std::error::Error>>(())
```

[`Sparse`](../src/quartic/sparse.rs) accepts raw mate words, local basis
positions or scaled sums, including across degrees. It stores only nonzero
fractions keyed by `Position { key, local }`. Iterate with `terms()`.
Malformed inputs and checked signed 128-bit overflow leave the prior sum
intact. Intermediate arithmetic can overflow even if the answer fits.
The [sparse proof](proofs/quartic-sparse.md) explains why one unequal
coordinate suffices to establish inequality in the stable formal quotient.

## Version one

The eight-byte magic is ASCII `QUARTIC` followed by byte `01`. A single
degree byte `n` follows. Each record then consists of exactly `n` bytes
for the key followed by a four-byte unsigned little-endian cumulative
end. Read the upper triangle in row order, including each loop once.
For each edge write its larger endpoint into the next four bits, high
nibble first. The least vertex with unused valence determines the other
endpoint. Keys sort in increasing byte order, equivalent to descending
uncompressed triangles. `Key::from_bytes` checks an individual key against
the canonical labelling before it can enter a sum. The [index proof](proofs/quartic-index.md)
specifies recovery, ordering, rejection sampling and the separate guarantees
of Rust reproduction and Lean replay.

## Evidence

On the Intel Core i7-1365U Linux host, rustc 1.99.1, `--release --locked`,
revision `e1b2c8f`, a single `/usr/bin/time -v` sample of each command on
degree 12 gave the following. Build includes writing the 46,358,921-byte
file. Verification is the Rust full regeneration and byte comparison.

| Command | Wall s | User s | System s | Peak KiB |
|---|---:|---:|---:|---:|
| `build 12 FILE` | 7.53 | 7.45 | 0.06 | 47,812 |
| `verify FILE` | 8.28 | 8.16 | 0.06 | 47,812 |

The independent Lean 4.37.1 checker at `e544a1b` with `LEAN_NUM_THREADS=2`
replayed the degree-ten directory of 950,637 bytes. It reported 67,902
diagrams, 1,677,445 basis elements and a descriptor for `@1600000` matching
the Rust lookup. One sample of
`/usr/bin/time -v lean/.lake/build/bin/quartic-index --progress FILE 1600000`
took 70.03 s wall, 86.12 s user, 0.09 s system and 24,580 KiB peak.
These are individual measurements on a shared machine. Rust build and
replay and the independent Lean checker perform different work.

The release test `extreme_degree_twelve_blocks` opens two individual keys
directly. The twelve disjoint double loops have a symmetry order above
64 bits and just one surviving direction. Diagram 2,895,469 has trivial
symmetry. Its ordinary solver selects all 4,096 words and expresses the
product of the twelve third pairings as their sum. Each single third
pairing is minus the sum of the first two, so this is a full-size test
with a known answer.

```sh
cargo test --locked --release --test quartic_index --test quartic_sparse
cargo build --locked --release --example quartic --example quartic_index
python3 tests/quartic_index.py target/release/examples/quartic_index \
    target/release/examples/quartic lean/.lake/build/bin/quartic-index 7
```
