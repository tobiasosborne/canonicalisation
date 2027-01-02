# QED diagrams with labelled external legs

For $e^+e^-\to\gamma\gamma$ at four loops, the connected stream contains
63,540 classes. Requiring one-particle irreducibility (1PI) leaves
**10,584**. Cutting odd closed fermion loops as well leaves **7,608**.
These choices can change a count substantially even when the external
process and loop order are identical.

Use [`qed`](../src/qed.rs) for actual diagrams, canonicalisation,
symmetries and a census by topology. Use [`qed_counts`](../src/qed_counts.rs)
for exact series with a nonempty labelled boundary, including orders at
which the graph stream is too large to visit.

The [planned photon scattering calculation](qed-programme.md) will need
exactly **one** closed electron loop in its first sector. Here
`--quenched` keeps **zero**. Use `--one-cycle` for exactly one closed
fermion cycle. In Rust, select `diagram.cycles.len() == 1` in a stream
or `census.with_closed_loops(1)` on the final histogram. The separate
`qed_counts loops` reports these rows as `closed_loops = 1`.

```sh
cargo build --locked --release --example qed --example qed_counts
target/release/examples/qed 1 2 4 --proper --stream
target/release/examples/qed 1 2 4 --proper --furry --rows
target/release/examples/qed 2 0 5
target/release/examples/qed_counts loops 1 2 all 9
target/release/examples/qed_counts parity 2 0 furry 100
```

The first example takes `PAIRS PHOTONS LOOPS`. With no output flag it
enumerates internal cores and sums the boundary choices. `--rows` includes
the histogram and vertex-labelled mass. `--stream` visits all diagrams
and reports sign totals. `--verify` also canonicalises each and checks its
certificate. `--dump` prints one signed fraction and three graph tables
per line. `--certify` writes [Lean replay records](#independent-replay).
The second example takes `parity|loops PAIRS PHOTONS all|furry MAX_LOOPS`
and an optional positive thread count. Its CSV separates either parity or
the exact number of closed fermion loops, for connected and 1PI diagrams.

## What is fixed

Use one Dirac species and one photon. Vertices are trivalent with one
incoming and one outgoing fermion port and one photon port. At the
boundary $f$ source and $f$ sink labels refer to **fermion flow**.
For annihilation, the electron and positron give one source and one sink.
Bhabha scattering has two of each. Include every source-to-sink permutation.
Pin all $p$ external photon labels independently. With $L$ loops there are
$k=L+f-1$ internal photons and $n=2k+p$ vertices.

- The only equivalences rename internal vertices, preserving the port
  types and arrows. Closed paths have no chosen starting point. There is
  no extra reflection or charge-conjugation quotient. For example, on a
  triangle with three distinct external photons, reversing the arrows
  gives a second class. With one external photon and the other two
  vertices joined by an internal photon, exchanging those two vertices
  transports one orientation to the other.
- Default `Filter::ALL` includes self-energies on external lines, tadpoles,
  odd fermion loops, loops of one vertex and parallel propagators.
  All diagrams are connected and have at least one interaction vertex.
  There are no free propagators, ghosts, counterterms or other species.
- `Filter::ONE_PI` or `--proper` excludes any internal bridge. Deletion
  is tested on undirected connectivity, for each propagator separately.
  The isomorphism relation still respects the fermion arrows.
- `Cycles::Even` or `--furry` removes diagrams with **any** odd-length
  closed fermion loop. Count the vertices carrying external photons too.
  `Cycles::None` or `--quenched` excludes all closed fermion loops.
  Either choice can be combined with `--proper`.
- `--one-cycle` selects on the final lengths after generation. It can
  be combined with `--proper` and `--furry`. Combining it with
  `--quenched` is an error. The loop order $L$ still counts both species.
- With a fixed order of the external fermions, a permutation $\pi$ joining
  sources to sinks and $c$ closed fermion loops give the relative sign
  $\operatorname{sgn}(\pi)(-1)^c$. A relabelling of whole interaction
  vertices has positive sign. For $f\ge2$ swapping a pair of sink names
  pairs opposite signs. The two contractions generally have different
  integrands. Cancellation of their scalar sign counts says nothing about
  the value of the scattering amplitude.
- With factorial-normalised vertices each class has unsigned weight
  $1/|\mathrm{Aut}|$. An automorphism fixing one vertex fixes all its
  neighbours, so a connected diagram with any fixed external leg has
  order one. Vacuum graphs can have genuine symmetries.

## Reference counts and conventions

[Bündgen et al., *FeynGame 3.0*, section 3](https://d-nb.info/1371934436/34#page=2)
give the four-loop 1PI number and an order-of-a-second QGRAF example.
[Harlander and Martinez, *The development of computational methods for
Feynman diagrams*, section 3.2](https://publications.rwth-aachen.de/record/981793/files/981793.pdf#page=21)
give the Bhabha sequence through five loops. Both numbers are reproduced
with odd loops retained. The second agrees with **connected** graphs,
including 1PR contributions. Five-loop Bhabha gives just 233,052 with
the 1PI cut. The passages do not specify complete input decks. The
filter identification here comes from varying the cuts in two independent
calculations. No timing comparison with QGRAF was run.

| $L$ | Annihilation 1PI | Also Furry | Bhabha connected | Also Furry |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 2 | 2 |
| 1 | 2 | 2 | 26 | 18 |
| 2 | 36 | 32 | 330 | 178 |
| 3 | 600 | 476 | 4,546 | 2,036 |
| 4 | 10,584 | 7,608 | 69,154 | 26,772 |
| 5 | 200,880 | 132,444 | 1,162,266 | 399,922 |
| 6 | 4,109,160 | 2,508,840 | 21,499,754 | 6,709,658 |
| 7 | 90,456,912 | 51,546,744 | 435,532,802 | 125,160,012 |
| 8 | 2,137,892,400 | 1,144,720,080 | 9,611,594,946 | 2,573,022,124 |
| 9 | 54,109,705,824 | 27,382,415,148 | 229,904,178,586 | 57,849,502,724 |

The table is from the exact parity series. For additional checks we
streamed 1PI annihilation at six and seven loops, summed its cores through
nine, and streamed connected Bhabha at five and six. At four loops the 1PI stream
has 5,432 positive and 5,152 negative diagrams. The five-loop Bhabha stream
has 581,133 of each sign. `qed_counts` resolves **closed-loop parity**.
For Bhabha it gives 591,528 even and 570,738 odd closed-loop counts,
before the sign of the external permutation is applied.

## Working with diagrams

```rust
use canonicalisation::qed::{Cycles, Filter, Process, canonicalise, to_network};
use std::ops::ControlFlow;

let process = Process::new(1, 2, 4);
let filter = Filter { one_pi: true, cycles: Cycles::Even };
let census = process.census(filter)?;
assert_eq!(census.total().to_string(), "7608");

let first = process.try_visit(filter, |d| ControlFlow::Break(d.graph.clone()))?;
if let ControlFlow::Break(input) = first {
    let c = canonicalise(&input)?;
    c.verify(&input)?;
    assert_eq!(input.relabel(&c.image)?, c.graph);
    assert_eq!(c.order, 1);
    let network = to_network(&input)?;
    assert_eq!(network.compile().word.len(), 3 * input.vertices());
}
```

`Process::visit` borrows the current `Diagram` for the duration of a
callback. Clone only the data to retain. `try_visit` returns `Break(value)`
immediately on early exit. A diagram carries the graph, sign, 1PI flag,
automorphism order and closed-loop lengths in discovery order.
`Graph::classify` returns these lengths sorted, the outgoing labels by
source, the open path lengths, the loop order, sign and 1PI flag.
`Graph::bridges` lists individual propagators. `Graph::check` validates
the raw tables, including connectivity.

On $n$ vertices, `incoming[i]` is the first vertex from source $i$.
`next[v]` is the next vertex along the arrow or $n+j$ for sink $j$.
`photon[v]` is the reciprocal photon mate or $n+j$ for photon $j$.
For example `incoming = []`, `next = [1,0]` and `photon = [1,0]` is a
two-loop vacuum diagram. The transposition of its two vertices gives
order two. Its single fermion circle gives sign minus, so its contribution
is $-1/2$. Distinct external labels always begin at zero in their own
species, even when the tables happen to share numeric values.

The generator uses a deterministic construction order. Use the canonical
`graph` as a key for independently numbered inputs. `image[v]` sends an old
vertex to its canonical number. On equal canonical graphs,
`c.transporter(&other)` composes the first map with the inverse of the
second. The compact `orbit` field lists the possible images of vertex zero
under canonical symmetries. `c.symmetries()` expands them lazily. Verify
externally supplied certificates first. The exact tie rule chooses the
least input root giving the least code. The optional general network
adapter uses ordered slots and positive exchanges of whole vertices.
Its orbit criterion agrees with this one, although its numerical minimum
need not use the same numbering.

For a histogram row with signed multiplicities $a_+,a_-$ and stabiliser
order $d$, the coefficient is $(a_+-a_-)/d$. `Census::labelled` scales
each row by $n!/d$ and sums each sign separately in arbitrary-precision
`Order` values. Divide these totals by $n!$ to recover the two symmetry
masses exactly. This operation is meaningful for vacuum diagrams too.

## Marking propagators

Use [`QedAnswer`](../src/answer/qed.rs) for the common answer in input
coordinates. `--one-cycle` selects diagrams by the final number of closed
fermion cycles. Marking then distinguishes placements **within** a
diagram. Supply distinct internal edges in the original numbering,
following the fermion arrows and putting the smaller photon end first.
The empty set is allowed. Symmetries may interchange marked edges.

```rust
use canonicalisation::answer::{QedAnswer, check_qed_mark};
use canonicalisation::qed::{Edge, Graph};

let g = Graph { incoming: vec![], next: vec![1, 2, 3, 0], photon: vec![2, 3, 0, 1] };
let edges = [Edge::Photon { left: 1, right: 3 }];
let answer = QedAnswer::solve(&g)?;
let marked = answer.canon().mark(&edges)?;
let claim = marked.claim();
let checked = check_qed_mark(&g, &edges, &claim)?;
let view = checked.canon();
assert_eq!(view.stabiliser().order(), 2);
assert_eq!(checked.multiplicity(), 2);
assert!(view.contains_transport(&[3, 0, 1, 2]));
```

All four rotations fix the diagram. Two fix the marked photon, so there
are $4/2=2$ distinct placements. Compare the graph **and** the least
sorted edge set. On equal keys, `transporter_to` gives one map between
inputs. Precede it by any source fixer for all choices. The closed
circle gives `class().negative == true` here. Relabellings preserve
that class and always have scalar coefficient `Sign::Positive`.
No mark forces zero or identifies diagrams by reversing arrows.

`mark` gives producer evidence even on a checked graph.
`check_qed_mark` binds complete Rust evidence to both inputs after
rechecking the graph and every marked claim. This check shares the
producer's rooted traversal. Rust expands symmetries one at a time
and uses `usize` for orders. Lean independently checks one claim
using lists of maps. Both commands below take the caller's original
tables and edges as one quoted argument.

```sh
(cd lean && lake build canon-qed-check)
input='|1 2 3 0|2 3 0 1|1 1 3'
target/release/examples/qed --mark "$input" >target/qed-mark.cert
lean/.lake/build/bin/canon-qed-check --mark "$input" <target/qed-mark.cert
```

Use `incoming|next|photon|edges` with spaces between natural numbers.
Each edge is a triple, `0 from to` or `1 left right`. The claim is
one line of 13 fields. Start with fields 4–12 of the
[stream format](#independent-replay). Append the sorted representative
edge triples, the first minimising vertex map, the retained root
values from the unmarked orbit, and `multiplicity 1` (positive move
sign). The negative bit in the graph summary remains the Wick sign.
See the [proof and hand calculation](proofs/qed-mark.md).

## Generate one electron circle directly

Use [`qed::chords::Circles::new(P, c)`](../src/qed/chords.rs) for $P>0$
fixed photon names, $c$ internal photon chords and no external fermions.
Its `visit` and `try_visit` callbacks receive canonical `Graph` tables.
Vertex zero carries photon zero. The other vertices follow the arrows.
There is one closed electron loop, with no quotient by reversal. Odd
circles are included. Use `skeleton` to distinguish alternating from
cyclically adjacent endpoints when $c=2$.

For example, generate the four-photon two-chord family and check it in Lean.

```sh
cargo build --locked --release --example qed_chords
(cd lean && lake build canon-qed-chords-check)
target/release/examples/qed_chords 4 2 >target/circles.txt
lean/.lake/build/bin/canon-qed-chords-check 7 3 <target/circles.txt
```

The checker takes the counts **after removing the root and its name**,
$n=2c+P-1$ and $p=P-1$. Each row has four pipe-separated fields
`incoming|next|photon|bit` using space-separated natural numbers.
The incoming list is empty. The bit is 1 for alternating, 0 for
adjacent and empty for other chord counts. Lean checks the original
rooted tables, every bit, distinctness and the exact count
$n!/(2^c c!)$. Here 210 of 630 classes alternate. At six photons
15,120 of 45,360 alternate. The [proof and replay](proofs/qed-chords.md)
cover labelled diagrams. These counts do not compare or evaluate integrals.

To see these diagrams used in an amplitude, run the optional
[bridge to the four-photon calculation](../bridge/qed/README.md). It asks
the [word solver](answer.md#a-signed-word) which of the 630 diagrams a renaming of the photons
or a reversal of the arrows can identify, evaluates an integrand on one
representative per class, and recovers the sum over all of them. At one
order the moves carry signs. For any integrand that follows them, the solver's
odd symmetries and transports make the sum zero, and none is evaluated.
The library neither needs nor tests that integrand.

## How generation scales

Start with the block of fermion flow carrying source zero, or photon zero
if there are only photons. A vacuum diagram instead has a temporary
point. Each free photon either closes a chord or encounters a new block.
For a path choose a length and a contact offset. For a circle choose
only the length and start there. This fixes rotations and the order of
repeated circles at first contact. The two ends of a chord carry tree
path masks. XOR marks precisely the tree edges it bypasses.

Insert the remaining named external photons one at a time into fermion
gaps. Erasing them backwards gives the unique inverse. The histogram can
apply the same transitions in bulk because the number of gaps of each
kind depends only on the current circle lengths and boundary size.
For instance 189 proper four-loop electron two-point diagrams have
seven internal fermion gaps and then eight, giving $189\cdot7\cdot8$
proper diagrams with two labelled photons.

Enumeration keeps a stack of at most $k$ photon choices, the current
graph, and masks. With $b$ core vertices the space is
$O(n+b\lceil b/64\rceil)$ words, plus the bins for a census.
The common case uses a single word per mask. Larger cores use dynamic
masks, including the 130-vertex first-result regression. There is no
fixed loop cutoff in the explicit API. Representable dimensions,
available memory and combinatorial runtime are practical limits.

The [analytic counter](../src/qed_counts.rs) evaluates weighted contraction
series, separates connected components and extracts the proper component
at a labelled leg. It reconstructs natural counts by residues with a size
bound and a further checking prime. `counts` evaluates two loop weights.
`counts_by_closed_loops` interpolates a degree at most $L$ polynomial
at each loop order. The latter is much more expensive. These routines
require $1\le f+p\le24$ and $L\le5000$. The upper limits are validation
bounds. Large simultaneous values can be infeasible, and vacuum classes
require the explicit API.

## Independent replay

Build the optional Lean reader. It checks the original graph and derives
the entire answer again. Supply the process, cuts and expected count
independently of the records.

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd lean && lake build canon-qed-check)
target/release/examples/qed 1 2 4 --proper --certify >target/qed-4.cert
lean/.lake/build/bin/canon-qed-check 1 2 4 proper all 10584 <target/qed-4.cert
target/release/examples/qed 2 0 5 --certify >target/qed-5.cert
lean/.lake/build/bin/canon-qed-check 2 0 5 connected all 1162266 <target/qed-5.cert
target/release/examples/qed 0 4 3 --proper --furry --one-cycle --certify >target/qed-one.cert
lean/.lake/build/bin/canon-qed-check 0 4 3 proper one-even 630 <target/qed-one.cert
```

The cuts are `connected|proper` and `all|even|none|one|one-even`. The last
two require a single cycle, with `one-even` also testing even length.
The [replay test](../tests/qed_replay.py) compares the 630 canonical keys
above with the eight-cycle slice of the 744 proper even classes. Replacing
one record with a distinct valid two-cycle class passes `even` at the
same count and fails `one-even`.

For zero pairs, $P>0$ photons and $L>0$ loops, `one` and `one-even`
also require the [proved class count](proofs/qed-chords.md#f-exhaustiveness-in-the-general-graph-replay).
With $c=L-1$ chords and $n=2c+P-1$ it is $n!/(2^c c!)$, or zero
when `one-even` excludes the odd circle. Both connected and proper
use this count. Lowering the expected count cannot hide a missing row.

A record is one line
of twelve fields separated by `|`. Each field is a space-separated list of
decimal natural numbers. Leave a field empty for the empty list.
Both Lean QED readers require ASCII digits without leading zeros
except for `0` itself, including in arguments and marked claims.
For impossible rooted dimensions the chord reader accepts only an
empty stream and reports that the dimensions admit no diagram.

| Fields | Contents |
|---|---|
| 1–3 | Original `incoming`, `next`, `photon` |
| 4–6 | The same three tables after canonicalisation |
| 7–8 | Image permutation, orbit of vertex zero |
| 9 | Order, loop rank, negative bit, 1PI bit |
| 10–12 | Outgoing labels, open path lengths, sorted closed-loop lengths |

For example, the two Bhabha trees differ only by exchanging sinks. The
negative bit changes. Both have a bridge.

```text
0 1|2 3|1 0|0 1|2 3|1 0|0 1|0|1 0 0 0|0 1|1 1|
0 1|3 2|1 0|0 1|3 2|1 0|0 1|0|1 0 1 0|1 0|1 1|
```

The reader stores the full canonical graphs to catch repeated classes
even if a producer renames vertices. This costs memory proportional to
the total size of those keys. A stream of the wrong length is rejected.
A successful replay proves distinct admissible representatives at the
chosen cardinality. Exhaustiveness also needs a valid upper bound.

[QEDReferences](../lean/Canon/QEDReferences.lean) proves connected orbit
counts directly on finite contractions. [QEDCoverage](../lean/Canon/QEDCoverage.lean)
connects these counts to the decoded vertex tables. In particular a
successful unrestricted replay of 1,162,266 five-loop Bhabha classes
covers every diagram. The corresponding theorem for four-loop 1PI
annihilation uses the 63,540 connected records and the size of their
1PI subset. The tests below check both that size and the complete
canonical keys of the filtered streams. Lean proves the statements
about successful decoded replays. The text parser, IO, external test
driver, compiler and Rust implementation are outside the kernel proof.

```sh
cargo test --locked --test qed --test qed_graph --test qed_counts --test qed_agreement
python3 tests/qed_replay.py target/release/examples/qed lean/.lake/build/bin/canon-qed-check --coverage
target/release/examples/qed_counts parity 1 2 all 1000 >target/qed-1000.csv
python3 tests/qed_series.py target/release/examples/qed_counts --depth 20 --through 1000 --parity-file target/qed-1000.csv
```

Omit `--coverage` for short replay and corruption tests. `--full` adds
only the 10,584-row example. The last two commands check the full
closed-loop polynomials for the unrestricted reference families through
order 20 by an integer recurrence. Through order 1,000 they also check
**every digit** of the four parity counts in annihilation. A separate
quadratic recurrence computes both unsigned totals. The even minus odd
difference at $L>0$ is $L\binom{2L}L$ for 1PI and zero for connected.
At tree level it is zero for 1PI and two for connected. The sums and
differences determine both counts. [Part T](proofs/qed.md) derives the
identities used in these checks.

## Measurements

On a shared x86-64 Linux host with an Intel Core i7-1365U, Rust 1.99.1,
revision `ff9ff25`, default release profile with overflow checks enabled,
one thread, no CPU pinning. [Raw samples](measurements/qed.csv) include
each batch size and total time. To repeat the run after building the
release example, use
`python3 tools/qed_bench.py target/release/examples/qed >target/qed.csv`.

| Process and cuts | Operation | Classes | Median ms | p95 ms |
|---|---|---:|---:|---:|
| Annihilation 4L 1PI | Census | 10,584 | 0.0584 | 0.0648 |
| Annihilation 4L 1PI | Stream | 10,584 | 0.509 | 0.579 |
| Annihilation 4L 1PI | Verify | 10,584 | 83.0 | 91.9 |
| Annihilation 4L 1PI, Furry | Census | 7,608 | 0.0463 | 0.0473 |
| Annihilation 4L 1PI, Furry | Stream | 7,608 | 0.389 | 0.397 |
| Bhabha 5L connected | Census | 1,162,266 | 86.8 | 88.8 |
| Bhabha 5L connected | Stream | 1,162,266 | 95.6 | 103.8 |
| Annihilation 6L 1PI | Census | 4,109,160 | 4.36 | 4.65 |
| Annihilation 6L 1PI | Stream | 4,109,160 | 153.4 | 165.0 |

The [driver](../tools/qed_bench.py) doubles calls per batch until
at least 5 ms or 65,536 calls, then takes one warm batch and 21 measured
batches in one process. Times are the median and nearest-rank p95 of
the 21 per-call means. Census includes summing the bins. Stream passes
each diagram to `black_box` and tallies signs. Verify also canonicalises,
checks the Rust certificate and compares the classification for every
diagram. The timer excludes process startup, text output and Lean.

Two separate end-to-end trials with `/usr/bin/time -v` included file IO.
For four-loop 1PI annihilation, Rust wrote 1,336,384 bytes in 0.11 s.
Lean accepted 10,584 distinct records in 3.07 s at 18,456 KiB peak RSS.
For five-loop connected Bhabha the file was 189,608,466 bytes, written
in 19.57 s. Lean accepted 1,162,266 distinct records in 452.89 s at
807,940 KiB peak RSS. The latter file was written with `15eac0d` and
regenerated byte-for-byte with `ff9ff25`. These are single runs.

On the same host the separate one-thread parity command through 1,000
loops took 63.11 s and peaked at 23,516 KiB RSS including CSV output
in one run. The file has 1,001 data rows and 5,352,282 bytes. The
independent integer test above verified all four counts in each row.

## Proofs

- [Canonical form, stabilisers, Wick sign and bridges](proofs/qed-graph.md)
- [Generation, mass, network transport, coverage and reference identities](proofs/qed.md)
- [Exact series by component, branch and loop weight](proofs/qed-counts.md)
- [Propagator marks, transport cosets and placement counts](proofs/qed-mark.md)
- [One electron circle, exact counts, the two-chord split and replay](proofs/qed-chords.md)
