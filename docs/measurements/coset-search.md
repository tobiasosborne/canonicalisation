# Coset search, certificates and block sorting

Three separate experiments on the same twelve actions. Compare numbers
within a table only. The laptop ran other builds and jobs throughout, with
a load average between 11 and 20 on 12 threads. Repeating a run changed
absolute times by up to a factor of two. The ratios in the first table
moved by less than 15 percent.

| Case | Action |
|---|---|
| `quartic_v` | $v$ equal vertices with four symmetric slots, joined by a random matching. Vertices, slots and lines can be renamed. |
| `riemann_v` | The same with the symmetry of the curvature tensor at each vertex |
| `gluing_n` | $n$ antisymmetric ports joined to $n$ symmetric ones |
| `symmetric_64` | A symmetric tensor of rank 64 with random labels below 64 |
| `antisymmetric_64` | An antisymmetric tensor of rank 64 with random labels below 1,000 |
| `riemann_product_f` | A product of $f$ curvature tensors with random free labels |

## Against the first coset search

Both engines ran alternately in one process, with 21 batches of at least
5 ms each and three for one slow case. The budget was 100,000 nodes. The
answers agreed in every case that both finished.
[Raw samples](coset-search-engines.csv) are in nanoseconds per call.

| Case | Nodes before | Nodes after | Ratio of median times |
|---|---:|---:|---:|
| `quartic_2` | 47 | 20 | 1.04 |
| `quartic_4` | 189 | 56 | **0.79** |
| `quartic_8` | 6,858 | 324 | 2.40 |
| `quartic_12` | > 100,000 | 519 | |
| `riemann_6` | 1,591 | 109 | 1.42 |
| `riemann_12` | 3,835 | 198 | 1.84 |
| `gluing_6` | 6,275 | 36 | 39.0 |
| `gluing_16` | > 100,000 | 220 | |
| `gluing_64` | > 100,000 | 2,437 | |
| `symmetric_64` | 3,152 | 1,856 | 14.7 |
| `antisymmetric_64` | 2,111 | 2,080 | 106 |
| `riemann_product_12` | 337 | 344 | 3.32 |

The new engine is slower on `quartic_4`. It changes the base during the
search, which costs more than 189 cheap nodes. The ratio for
`antisymmetric_64` is seven times that for `symmetric_64`. Its tables were
eight times wider before, because of labels that never occur. Where the
first engine ran out of nodes there is no ratio to give.

## Time for one call

`cargo bench --locked --bench coset` gives medians over 21 batch means.
The calls include validation, search and destruction of the result, but no
text. `orbit` is the search that lists all signed words.
[Raw samples](coset-search-calls.csv) also have the 95th percentiles.

| Case | `coset`, ms | `certify`, ms | `blocks`, ms | `orbit`, ms |
|---|---:|---:|---:|---:|
| `quartic_2` | 0.062 | 0.104 | | 0.083 |
| `quartic_4` | 0.261 | 0.350 | | |
| `quartic_8` | 1.72 | 2.10 | | |
| `quartic_12` | 3.23 | 3.98 | | |
| `riemann_6` | 0.668 | 0.802 | | |
| `riemann_12` | 3.17 | 3.39 | | |
| `gluing_6` | 0.042 | 0.084 | | 1.01 |
| `gluing_16` | 0.333 | 0.795 | | |
| `gluing_64` | 8.60 | 21.9 | | |
| `symmetric_64` | 1.81 | 4.47 | 0.005 | |
| `antisymmetric_64` | 2.00 | 4.40 | 0.005 | |
| `riemann_product_12` | 0.608 | 1.03 | 0.004 | |
| `riemann_product_10000` | | | 4.73 | |

The last case has 40,000 positions. The coset solver was not tried on it.

## Production and replay as processes

Medians of five new processes for each program, and two for `gluing_64`.
Times include startup, files and text.
[Raw samples](coset-search-processes.csv) are in microseconds and KiB.
Lean accepted every certificate.

| Case | Nodes | Bytes | Rust, ms | Lean, ms | Rust peak KiB | Lean peak KiB |
|---|---:|---:|---:|---:|---:|---:|
| `quartic_2` | 6 | 512 | 3.57 | 6.42 | 3,032 | 12,460 |
| `quartic_4` | 14 | 1,118 | 2.73 | 10.8 | 3,152 | 12,516 |
| `quartic_8` | 38 | 3,223 | 5.03 | 69.2 | 3,340 | 12,516 |
| `quartic_12` | 90 | 4,963 | 11.3 | 282 | 3,864 | 14,560 |
| `riemann_6` | 24 | 1,441 | 3.06 | 24.8 | 3,064 | 12,484 |
| `riemann_12` | 39 | 2,833 | 7.57 | 171 | 3,744 | 14,532 |
| `gluing_6` | 11 | 780 | 2.33 | 7.83 | 2,780 | 12,480 |
| `gluing_16` | 31 | 4,364 | 3.61 | 61.8 | 2,972 | 12,484 |
| `gluing_64` | 127 | 72,053 | 37.9 | 22,012 | 11,844 | 53,248 |
| `symmetric_64` | 63 | 22,001 | 9.43 | 2,582 | 6,460 | 26,756 |
| `antisymmetric_64` | 64 | 20,979 | 14.8 | 17,101 | 8,132 | 89,628 |
| `riemann_product_12` | 25 | 2,756 | 3.81 | 107 | 3,292 | 14,576 |

Replay takes longer than production in every case, and many seconds at
64 ports.

## Scope

Each case is one input with a fixed seed. Random matchings are
an easy case for refinement, and nothing here tests large regular graphs
with weak local distinctions. There is no comparison with other programs.

## Reproduction

The machine was an Intel Core i7-1365U (10 cores, 12 threads) with Linux
7.0.0-44-generic x86_64. Tools were Rust 1.99.1 (58cf8f9c3), Lean 4.37.1,
Python 3.12.3 and GNU time. The default release profile was used, with
overflow checks. Processes were pinned with `taskset`, the first two
experiments to a performance core.

The new engine and producer are `7006c18`. The first engine is `0519db8`.
The checker was built from the tree committed as `6f583e3`. Revision
`126899b` replaces a comparison in floating point by an exact one. It
executes less than one percent more instructions on the seven cases
compared, and 439 test certificates are the same.

```sh
cargo bench --locked --bench coset > calls.csv
mkdir -p target/cases
cargo bench --locked --bench coset -- --write "$PWD/target/cases"
cargo build --locked --release --bin canon-coset
python3 benches/coset_process.py target/release/canon-coset \
    lean/.lake/build/bin/canon-check target/cases/*.action > processes.csv
```

The first table needs a small program that depends on both revisions of
the package under two names. It parses each action file, calls
`coset::canonicalise(word, label_count, generators, 100_000)` from each in
turn, and compares the words and signs.
