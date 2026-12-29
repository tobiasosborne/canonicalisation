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

### Independent replay of the packed basis

At revision `e544a1b` the compiled Lean 4.37.1 checker accepted every
packed cell and global coverage at degrees 10 and 12. It regenerated
each block's entire ordered list of compact basis elements, validating
the length against the cumulative offset. Each reported descriptor also
agreed with a separate Rust lookup at that rank.

| Degree | File bytes | Diagrams | Elements | Rank requested | Wall s | User s | System s | Peak KiB |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 10 | 950,637 | 67,902 | 1,677,445 | 1,600,000 | 70.03 | 86.12 | 0.09 | 24,580 |
| 12 | 46,358,921 | 2,897,432 | 309,771,466 | 123,456,789 | 5,073 | 8,370.38 | 8.60 | 261,952 |

These are single observations on the same shared host with two Lean
threads. The Rust build and byte comparison and the independent checker
perform different work. To reproduce the large replay after building
`target/degree-12.idx` above, run the following.

```sh
export LEAN_NUM_THREADS=2
(cd lean && lake build quartic-index)
sha256sum target/degree-12.idx
/usr/bin/time -v lean/.lake/build/bin/quartic-index --progress \
  target/degree-12.idx 123456789
```

The degree-twelve file had SHA-256
`963811c52f52210fac862dd3e3b653c574d179810c9d6bb7530ebf78b6ab7027`.
The final two lines on standard output were

```text
indexed degree 12  diagrams 2897432  basis 309771466
basis @123456789  diagram 1960280  local 114  descriptor (450, 1, 0, false)
```

[Directory.certified and Directory.resolve](../lean/Canon/Quartic/Directory.lean)
connect the typed checks to a complete basis on literal mate words and to
the selected position. Acceptance covers the compact elements regenerated
by Lean. The packed file carries no external descriptor list. This run
therefore does not compare all Rust descriptors or their expanded mate
words against Lean. A [separate text replay](measurements/atlas-join.md#checking-the-explicit-compact-file)
checked every descriptor supplied by Rust at degree twelve.
The complete graph and dimension checks, kernel
examples and tests of the two implementations have distinct scopes,
as detailed in the [proof](proofs/quartic-index.md#independent-packed-file-replay).

### Regressions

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
