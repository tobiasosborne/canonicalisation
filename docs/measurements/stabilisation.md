# Stabilisation measurements

<!-- BEGIN banner -->

> **PROVISIONAL SMOKE DATA, not a baseline**
>
> Collected during concurrent builds to validate the measurement driver.

<!-- END banner -->

The signed-word benchmark compares the common answer with the specialist
coset accessors. The quartic benchmark compares graph labelling on the
same coloured incidence graph and measures the added cost of producing
and replaying written certificates. The group-only Traces run checks the
unmarked and marked symmetries of a given gluing. [Driver and commands](../../benches/baseline.md)

## Outputs checked before sampling

The word harness checks all its fixtures before calibration. An untimed
pass over the quartic operations validates both proof formats and compares
orders across the harnesses before collecting any process samples. Timed
quartic rows are checked again after the processes exit, with claim counts
and validation status compared to the untimed pass.

<!-- BEGIN contracts -->

| Operation | Requested outputs and comparison | Additional outputs and coverage gaps | External baseline |
| --- | --- | --- | --- |
| `coset` and `word` | Both request the least word, sign, signed transporter, full input stabiliser generators and exact order. The harness checks the expected word, sign and order and tests each displayed transporter against the other transport coset. Replay checks each generated subgroup against the input action and the fixture order identifies the full group. | Both share Rust action and group code. The outputs are borrowed views of in-memory results. | None for these signed-word readings. |
| Word witness and complete checks | Both consume the common solver’s existing submission. The witness check validates reachability, the displayed sign and a subgroup lower bound. The complete check also traverses the unsigned orbit to establish minimality and the exact stabiliser order. | The large antisymmetric block fixture runs witness replay only. Both measured checks are Rust calls. | None. |
| `graph`, `cover` and `traces` | All request a canonical labelling and generators on the same coloured incidence graph. Every emitted generator is checked against the input. The exact generated orders agree with independently known fixture orders. Inverting and composing the maps through the input carries colours and adjacency from each representative to the other. | `graph` prints a map from which the harness reconstructs its representative. `cover` prints its representative and a coverage proof. Traces prints its representative and labelling. Certificate production is outside the Traces output contract. The labelling conventions may order the representatives differently. | Traces with canonical labelling, for the graph results. |
| `cover-check` | Lean replays the producer’s graph and certificate. The harness checks the summary against the graph size, generator count, order and proof size in nodes. | Replay establishes global canonicality and exactness of the supplied group for the coverage format and convention. The fast `graph` result and Traces output have no comparable Lean replay here. | None for coverage replay. |
| `glued`, `Traces group` | The Rust export returns the closed matching, its representative and transport, FULL and CUT groups, side-group data, counts, signs and curvature coordinates. Traces returns generators for FULL and CUT. Every generator of these two groups is checked against its input. The generated orders agree with fixture orders and across instruments. | Traces group runs have canonical labelling disabled. Their comparison covers automorphisms of the given closed graph. Signed readings, basis coordinates, boundary gluing counts and the proof are specific to the export. | Traces for FULL and CUT group generation. None for gluing search, coefficient readings or the complete export. |
| `glued-check` | Lean checks the supplied input and claim file. The harness compares its order and count records, side-group summaries, signs and basis coordinates with the claim. | The ring above the glued vertex limit still runs all graph and Traces operations. | None for glued replay. |

<!-- END contracts -->

## Signed words

Timing cells show the median batch mean, minimum and maximum batch means in
brackets, and the nearest-rank p95 after the brackets. Each batch mean comes
from elapsed nanoseconds divided by the recorded call count. The in-process
producer measurements include action validation, solving, access to the
borrowed answer and its order, and destruction. The checker measurements
start with a prebuilt submission and include validation and fresh chain
construction. Fixture checks, startup, text parsing, serialisation and
printing are outside these intervals. The calibration batches are discarded.
[Raw word samples](stabilisation-answer.csv)

Orbit images are distinct unsigned words. The benchmark asserts their
fixture counts against the orbit–stabiliser calculation and checks the
signed stabiliser order. For the antisymmetric blocks, each block contributes
its distinct multiset placements and an odd swap of its repeated label.
The fixed strategy borrows the input word without constructing another
image. On the involution fixture the common solver constructs the other
image and selects it. The coset path searches and prunes cosets. This
benchmark exports no per-solver visited state or coset node count. A
successful complete check retains each distinct unsigned orbit image once.

<!-- BEGIN word-times -->

| Fixture | Word strategy | Orbit images | Stabiliser order | Coset ns/call | Word ns/call | Witness check ns/call | Complete check ns/call |
| --- | --- | --- | --- | --- | --- | --- | --- |
| fixed_with_kernel | Fixed | 1 | 4 | 6,149.0 [6,021.8–7,113.6]; 6,891.8 | 3,178.7 [3,007.8–3,300.7]; 3,203.2 | 3,498.0 [3,399.3–3,781.9]; 3,656.0 | 4,038.0 [3,813.2–4,068.4]; 4,055.0 |
| signed_involution | Involution | 2 | 1 | 5,289.8 [5,228.4–5,607.0]; 5,565.2 | 397.1 [378.2–409.8]; 408.7 | 2,565.0 [2,357.6–2,841.2]; 2,770.2 | 3,082.5 [3,053.7–3,311.6]; 3,282.4 |
| coupled_cycle | Cosets | 2 | 3 | 7,558.9 [7,455.7–8,291.3]; 8,282.1 | 7,552.2 [7,249.5–8,170.9]; 8,113.1 | 5,232.1 [5,195.1–5,671.5]; 5,544.3 | 5,967.2 [5,826.8–6,117.1]; 6,013.0 |
| antisymmetric_blocks_6x4 | Cosets | 2,985,984 | 64 | 292,261.5 [269,349.2–319,235.0]; 317,553.6 | 293,928.5 [283,577.4–312,105.3]; 310,073.5 | 131,414.8 [118,786.0–146,932.7]; 144,948.1 | — |
| fixed_wide_alphabet | Fixed | 1 | 263,130,836,933,693,530,167,218,012,160,000,000 | 7,714,740.0 [7,605,281.0–8,555,528.0]; 8,476,350.0 | 3,371,758.5 [3,318,577.5–3,679,407.0]; 3,636,360.5 | 3,548,608.0 [3,521,896.5–3,972,294.0]; 3,920,359.0 | 3,607,587.5 [3,210,304.0–3,715,342.5]; 3,695,309.5 |

<!-- END word-times -->

## Graph work

A flag is a slot of a quartic vertex. FULL forgets the cut and CUT
preserves the two ordered sides. Group order is the number of flag
symmetries, independently checked by exact group arithmetic and the known
orders of these fixtures. The generator columns count emitted permutations.
Traces nodes come from its canonical search summary. Cover refinement nodes
count every entry charged to the producer, including discarded work. The
harness checks the emitted proof node count against the written records
and counts `copy` tokens for branches covered by a generator action. These
counts describe different search procedures and different units of work.
The fast graph path exposes no search node counter in this CLI.
Traces generator and node counts appear as a median and range when they vary.
[Raw joint samples](stabilisation-stability.csv)

<!-- BEGIN graph-work -->

| Fixture | Colouring | Quartic vertices | Flags | Group order | Graph gens | Cover gens | Traces canonical gens | Traces nodes | Cover refinement nodes | Proof nodes | Copy tokens |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| parallel-four | full | 2 | 8 | 48 | 4 | 4 | 3 | 3 | 15 | 5 | 7 |
| parallel-four | cut | 2 | 8 | 24 | 3 | 3 | 2 | 1 | 10 | 4 | 6 |
| loops-and-parallels | full | 2 | 8 | 16 | 3 | 4 | 4 | 3 | 11 | 5 | 4 |
| loops-and-parallels | cut | 2 | 8 | 8 | 3 | 3 | 3 | 1 | 6 | 4 | 3 |

<!-- END graph-work -->

## Glued work

Cut after is the number of vertices on the left. Cut edges count flags on
the left whose mates are on the right. The boundary image is the order of
the CUT action on those flags, and the boundary kernel fixes them pointwise.
The corresponding generator columns count the written FULL and CUT maps
from each producer.

Labelled matchings are the orbit of the closed matching. The full frame
order is the product of the vertex permutation order and one local slot
permutation order per vertex. Dividing by the FULL group order gives the
labelled orbit size. Cut placements divide FULL order by CUT order.
Boundary gluings count the equivalent boundary matchings represented by
the export. The harness checks that this count times the CUT order equals
the product of the two side-group orders. These counts describe the
expansion represented by the result. Producer visit counts remain
unmeasured. [Raw joint samples](stabilisation-stability.csv),
[raw group-only samples](stabilisation-glued-traces.csv)

<!-- BEGIN glued-work -->

| Fixture | Cut after | Cut edges | FULL order | CUT order | Boundary image | Boundary kernel | Traces FULL gens | Traces CUT gens | Glued FULL gens | Glued CUT gens | Labelled matchings | Cut placements | Boundary gluings |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| parallel-four | 1 | 4 | 48 | 24 | 24 | 1 | 3 | 2 | 4 | 3 | 24 | 2 | 24 |
| loops-and-parallels | 1 | 2 | 16 | 8 | 2 | 4 | 4 | 3 | 4 | 3 | 72 | 2 | 2 |

<!-- END glued-work -->

## Producer and checker processes

Wall and CPU cells give the median, the minimum and maximum in brackets,
and the nearest-rank p95 after the brackets. Memory and certificate cells
give the median and range. Certificate bytes are the size written by the
producer and read by the corresponding checker. A dash denotes an absent
measurement. Only `ok` samples contribute to summaries. The full run keeps
unsupported glued rows for the large ring to show the coverage gap.

The joint harness measures process launch through reap, including startup,
parsing, search or checking, output writes and GNU time's wrapper overhead.
CPU is Linux `wait4` user plus system time. GNU time reports peak RSS on
the same invocation. The group-only Traces harness times its process
directly and uses a separate invocation with the same input for peak RSS.
Both Traces instruments include stdin parsing and stdout printing.
Input preparation, generator validation, order arithmetic and cross-checks
run outside these intervals. The Lean checks here read both files from
disk. [Joint harness](../../benches/stability.md),
[group-only harness](../../benches/glued_reference.md)

<!-- BEGIN process-times -->

| Fixture | Colouring | Operation | Samples | Status | Wall ms | CPU ms | Peak RSS KiB | Certificate bytes | Applicable external baseline |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| parallel-four | full | Traces group | 1 | ok | 5.168 [5.168–5.168]; 5.168 | 3.388 [3.388–3.388]; 3.388 | 2,280 [2,280–2,280] | — | External reference, groups only |
| parallel-four | full | graph | 1 | ok | 5.801 [5.801–5.801]; 5.801 | 4.979 [4.979–4.979]; 4.979 | 2,724 [2,724–2,724] | — | Traces canonical |
| parallel-four | full | cover | 1 | ok | 5.478 [5.478–5.478]; 5.478 | 4.750 [4.750–4.750]; 4.750 | 2,512 [2,512–2,512] | 482 [482–482] | Traces canonical, graph outputs |
| parallel-four | full | cover-check | 1 | ok | 15.418 [15.418–15.418]; 15.418 | 14.509 [14.509–14.509]; 14.509 | 12,016 [12,016–12,016] | 482 [482–482] | — |
| parallel-four | full | traces | 1 | ok | 5.520 [5.520–5.520]; 5.520 | 4.378 [4.378–4.378]; 4.378 | 2,280 [2,280–2,280] | — | External reference |
| parallel-four | cut | Traces group | 1 | ok | 2.800 [2.800–2.800]; 2.800 | 2.387 [2.387–2.387]; 2.387 | 2,280 [2,280–2,280] | — | External reference, groups only |
| parallel-four | cut | graph | 1 | ok | 5.112 [5.112–5.112]; 5.112 | 4.592 [4.592–4.592]; 4.592 | 2,652 [2,652–2,652] | — | Traces canonical |
| parallel-four | cut | cover | 1 | ok | 4.688 [4.688–4.688]; 4.688 | 4.284 [4.284–4.284]; 4.284 | 2,504 [2,504–2,504] | 429 [429–429] | Traces canonical, graph outputs |
| parallel-four | cut | cover-check | 1 | ok | 13.068 [13.068–13.068]; 13.068 | 12.569 [12.569–12.569]; 12.569 | 12,032 [12,032–12,032] | 429 [429–429] | — |
| parallel-four | cut | traces | 1 | ok | 5.407 [5.407–5.407]; 5.407 | 4.789 [4.789–4.789]; 4.789 | 2,280 [2,280–2,280] | — | External reference |
| parallel-four | both | glued | 1 | ok | 5.084 [5.084–5.084]; 5.084 | 4.633 [4.633–4.633]; 4.633 | 2,416 [2,416–2,416] | 415 [415–415] | — |
| parallel-four | both | glued-check | 1 | ok | 14.038 [14.038–14.038]; 14.038 | 13.479 [13.479–13.479]; 13.479 | 12,600 [12,600–12,600] | 415 [415–415] | — |
| loops-and-parallels | full | Traces group | 1 | ok | 3.112 [3.112–3.112]; 3.112 | 2.574 [2.574–2.574]; 2.574 | 2,280 [2,280–2,280] | — | External reference, groups only |
| loops-and-parallels | full | graph | 1 | ok | 5.380 [5.380–5.380]; 5.380 | 4.883 [4.883–4.883]; 4.883 | 2,776 [2,776–2,776] | — | Traces canonical |
| loops-and-parallels | full | cover | 1 | ok | 5.248 [5.248–5.248]; 5.248 | 4.759 [4.759–4.759]; 4.759 | 2,540 [2,540–2,540] | 452 [452–452] | Traces canonical, graph outputs |
| loops-and-parallels | full | cover-check | 1 | ok | 13.364 [13.364–13.364]; 13.364 | 12.839 [12.839–12.839]; 12.839 | 12,048 [12,048–12,048] | 452 [452–452] | — |
| loops-and-parallels | full | traces | 1 | ok | 4.922 [4.922–4.922]; 4.922 | 4.479 [4.479–4.479]; 4.479 | 2,280 [2,280–2,280] | — | External reference |
| loops-and-parallels | cut | Traces group | 1 | ok | 2.759 [2.759–2.759]; 2.759 | 2.342 [2.342–2.342]; 2.342 | 2,280 [2,280–2,280] | — | External reference, groups only |
| loops-and-parallels | cut | graph | 1 | ok | 5.271 [5.271–5.271]; 5.271 | 4.770 [4.770–4.770]; 4.770 | 2,596 [2,596–2,596] | — | Traces canonical |
| loops-and-parallels | cut | cover | 1 | ok | 4.818 [4.818–4.818]; 4.818 | 4.364 [4.364–4.364]; 4.364 | 2,444 [2,444–2,444] | 397 [397–397] | Traces canonical, graph outputs |
| loops-and-parallels | cut | cover-check | 1 | ok | 13.018 [13.018–13.018]; 13.018 | 12.519 [12.519–12.519]; 12.519 | 12,104 [12,104–12,104] | 397 [397–397] | — |
| loops-and-parallels | cut | traces | 1 | ok | 4.623 [4.623–4.623]; 4.623 | 4.152 [4.152–4.152]; 4.152 | 2,276 [2,276–2,276] | — | External reference |
| loops-and-parallels | both | glued | 1 | ok | 5.217 [5.217–5.217]; 5.217 | 4.687 [4.687–4.687]; 4.687 | 2,580 [2,580–2,580] | 390 [390–390] | — |
| loops-and-parallels | both | glued-check | 1 | ok | 14.210 [14.210–14.210]; 14.210 | 13.667 [13.667–13.667]; 13.667 | 12,408 [12,408–12,408] | 390 [390–390] | — |

Canonical Traces median wall time is lower on parallel-four full `graph`, loops-and-parallels full `graph`, loops-and-parallels full `cover`, loops-and-parallels cut `graph`, loops-and-parallels cut `cover`.

Canonical Traces median CPU time is lower on parallel-four full `graph`, parallel-four full `cover`, loops-and-parallels full `graph`, loops-and-parallels full `cover`, loops-and-parallels cut `graph`, loops-and-parallels cut `cover`.

<!-- END process-times -->

## Run and trust limits

<!-- BEGIN run -->

Revision `07352bee9bcc98eb10c4e096ce0412a1bd3bbcde`, dirty tree `false`, UTC `2026-12-31T16:07:20.589211+00:00`. Benchmark CPU affinity `8`, total memory 30.9 GiB. System load averages were `9.93 11.40 7.83` before sampling and `9.65 11.29 7.83` afterwards.

The run selected 2 quartic fixtures with 1 process sample per available operation and 21 batches per word method with a 1,000,000-node word budget. The per-process wall limit was 10 s, the cover search budget was 10,000 refinement nodes, and the independent subgroup validation cap was 4,096 generators at any one stabiliser level. The metadata records the toolchains, hardware, command lines and reference binary digests. [Run metadata](stabilisation.meta)

<!-- END run -->

These are small samples from a shared laptop with varying clock speeds.
The only isolation is CPU pinning when selected. Comparisons are local to this
machine and the toolchains, fixtures, output formats and budgets recorded
for the run. The cached Traces binary seeds from the clock. Its generator
lists and search counts can vary with the same inputs and options, while the
harness checks the exact orders and transported graphs on every run. The
independent subgroup cap limits which Rust generator
lists the instrument can validate. Reaching it leaves an incomplete
measurement and requires an explicit allowance for the affected row.

Lean replay checks a particular supplied file against a particular input.
Parsing, I/O and native execution form part of the execution boundary.
The Rust producer's implementation remains outside that verification.
The word timings lack process peak memory, written certificate sizes and
Lean replay measurements. These numbers locate costs and compare like
with like on these inputs. They do not predict other workloads.
[Proof index](../proofs/README.md)
