# Stabilisation measurements

<!-- BEGIN banner -->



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
| fixed_with_kernel | Fixed | 1 | 4 | 2,257.1 [2,249.9–2,284.7]; 2,267.2 | 1,120.2 [1,115.5–1,128.3]; 1,127.6 | 1,196.1 [1,193.6–1,200.4]; 1,198.0 | 1,395.8 [1,393.4–1,404.2]; 1,398.4 |
| signed_involution | Involution | 2 | 1 | 1,874.0 [1,860.9–1,902.1]; 1,887.1 | 153.7 [152.3–154.7]; 154.6 | 781.3 [778.7–785.7]; 784.9 | 1,030.7 [1,027.2–1,034.7]; 1,034.1 |
| coupled_cycle | Cosets | 2 | 3 | 2,613.9 [2,585.7–2,644.5]; 2,641.7 | 2,716.7 [2,702.2–2,735.0]; 2,733.8 | 1,797.8 [1,792.3–1,908.6]; 1,817.4 | 2,054.7 [2,041.3–2,089.9]; 2,076.2 |
| antisymmetric_blocks_6x4 | Cosets | 2,985,984 | 64 | 94,106.4 [93,321.9–94,973.7]; 94,875.5 | 94,057.2 [93,329.8–95,225.3]; 94,576.2 | 39,356.6 [39,004.5–39,881.8]; 39,681.8 | — |
| fixed_wide_alphabet | Fixed | 1 | 263,130,836,933,693,530,167,218,012,160,000,000 | 2,214,190.8 [2,204,090.2–2,285,115.8]; 2,269,833.8 | 999,373.4 [995,201.5–1,030,463.5]; 1,010,392.8 | 1,060,311.0 [1,058,306.9–1,116,404.6]; 1,074,364.8 | 1,063,485.4 [1,060,652.2–1,081,790.2]; 1,072,365.1 |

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
| double-ring-3 | full | 3 | 12 | 48 | 5 | 5 | 5 | 7.0 [7.0–8.0] | 21 | 6 | 6 |
| double-ring-3 | cut | 3 | 12 | 16 | 4 | 4 | 4 | 3 | 15 | 5 | 4 |
| double-ring-8 | full | 8 | 32 | 4,096 | 10 | 10 | 10.0 [10.0–11.0] | 8.0 [7.0–9.0] | 66 | 11 | 16 |
| double-ring-8 | cut | 8 | 32 | 512 | 9 | 9 | 9 | 3 | 55 | 10 | 9 |
| double-ring-16 | full | 16 | 64 | 2,097,152 | 18 | 18 | 18 | 7.0 [7.0–8.0] | 190 | 19 | 32 |
| double-ring-16 | cut | 16 | 64 | 131,072 | 17 | 17 | 17 | 3 | 171 | 18 | 17 |
| double-loops-12 | full | 12 | 48 | 32,916,739,307,706,777,600 | 4 | 47 | 38.0 [38.0–39.0] | 44.0 [44.0–53.0] | 522 | 36 | 114 |
| double-loops-12 | cut | 12 | 48 | 35,624,176,739,942,400 | 8 | 46 | 39.0 [38.0–39.0] | 41.0 [40.0–48.0] | 486 | 35 | 78 |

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
| double-ring-3 | 1 | 4 | 48 | 16 | 8 | 2 | 5 | 4 | 6 | 4 | 1,728 | 3 | 24 |
| double-ring-8 | 4 | 4 | 4,096 | 512 | 8 | 64 | 10.0 [10.0–11.0] | 9 | 16 | 9 | 1,083,553,873,920 | 8 | 8 |
| double-ring-16 | 8 | 4 | 2,097,152 | 131,072 | 8 | 16,384 | 18 | 17 | — | — | — | — | — |
| double-loops-12 | 6 | 0 | 32,916,739,307,706,777,600 | 35,624,176,739,942,400 | 1 | 35,624,176,739,942,400 | 38.0 [38.0–39.0] | 39.0 [38.0–39.0] | 47 | 46 | 531,441 | 924 | 1 |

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
| parallel-four | full | Traces group | 5 | ok | 0.615 [0.593–1.066]; 1.066 | 0.528 [0.512–0.758]; 0.758 | 2,276 [2,152–2,280] | — | External reference, groups only |
| parallel-four | full | graph | 5 | ok | 1.209 [1.196–1.634]; 1.634 | 1.113 [1.099–1.455]; 1.455 | 2,616 [2,532–2,828] | — | Traces canonical |
| parallel-four | full | cover | 5 | ok | 1.197 [1.172–1.240]; 1.240 | 1.101 [1.072–1.137]; 1.137 | 2,580 [2,516–2,732] | 482 [482–482] | Traces canonical, graph outputs |
| parallel-four | full | cover-check | 5 | ok | 3.701 [3.577–3.738]; 3.738 | 3.576 [3.451–3.615]; 3.615 | 12,612 [12,500–12,620] | 482 [482–482] | — |
| parallel-four | full | traces | 5 | ok | 1.203 [1.178–1.771]; 1.771 | 1.106 [1.080–1.414]; 1.414 | 2,280 [2,156–2,280] | — | External reference |
| parallel-four | cut | Traces group | 5 | ok | 0.598 [0.585–0.645]; 0.645 | 0.518 [0.505–0.556]; 0.556 | 2,216 [2,152–2,276] | — | External reference, groups only |
| parallel-four | cut | graph | 5 | ok | 1.213 [1.195–1.251]; 1.251 | 1.109 [1.101–1.143]; 1.143 | 2,640 [2,604–2,828] | — | Traces canonical |
| parallel-four | cut | cover | 5 | ok | 1.198 [1.169–1.281]; 1.281 | 1.102 [1.074–1.152]; 1.152 | 2,608 [2,416–2,676] | 429 [429–429] | Traces canonical, graph outputs |
| parallel-four | cut | cover-check | 5 | ok | 3.604 [3.557–3.653]; 3.653 | 3.485 [3.437–3.531]; 3.531 | 12,464 [12,432–12,640] | 429 [429–429] | — |
| parallel-four | cut | traces | 5 | ok | 1.213 [1.158–1.249]; 1.249 | 1.115 [1.064–1.147]; 1.147 | 2,280 [2,152–2,280] | — | External reference |
| parallel-four | both | glued | 5 | ok | 1.310 [1.287–1.321]; 1.321 | 1.206 [1.182–1.213]; 1.213 | 2,584 [2,404–2,672] | 415 [415–415] | — |
| parallel-four | both | glued-check | 5 | ok | 3.720 [3.668–3.769]; 3.769 | 3.584 [3.552–3.639]; 3.639 | 12,372 [12,300–12,452] | 415 [415–415] | — |
| loops-and-parallels | full | Traces group | 5 | ok | 0.599 [0.586–0.626]; 0.626 | 0.513 [0.508–0.520]; 0.520 | 2,276 [2,156–2,280] | — | External reference, groups only |
| loops-and-parallels | full | graph | 5 | ok | 1.210 [1.200–1.223]; 1.223 | 1.113 [1.103–1.127]; 1.127 | 2,632 [2,596–2,820] | — | Traces canonical |
| loops-and-parallels | full | cover | 5 | ok | 1.183 [1.181–1.190]; 1.190 | 1.089 [1.087–1.090]; 1.090 | 2,608 [2,544–2,732] | 452 [452–452] | Traces canonical, graph outputs |
| loops-and-parallels | full | cover-check | 5 | ok | 3.654 [3.649–3.674]; 3.674 | 3.523 [3.486–3.555]; 3.555 | 12,620 [12,348–12,640] | 452 [452–452] | — |
| loops-and-parallels | full | traces | 5 | ok | 1.212 [1.184–1.294]; 1.294 | 1.114 [1.085–1.176]; 1.176 | 2,156 [2,152–2,280] | — | External reference |
| loops-and-parallels | cut | Traces group | 5 | ok | 0.583 [0.581–0.631]; 0.631 | 0.503 [0.498–0.552]; 0.552 | 2,268 [2,268–2,280] | — | External reference, groups only |
| loops-and-parallels | cut | graph | 5 | ok | 1.194 [1.192–1.208]; 1.208 | 1.097 [1.089–1.110]; 1.110 | 2,600 [2,556–2,728] | — | Traces canonical |
| loops-and-parallels | cut | cover | 5 | ok | 1.232 [1.206–1.269]; 1.269 | 1.137 [1.112–1.142]; 1.142 | 2,580 [2,420–2,732] | 397 [397–397] | Traces canonical, graph outputs |
| loops-and-parallels | cut | cover-check | 5 | ok | 3.585 [3.534–3.612]; 3.612 | 3.464 [3.415–3.489]; 3.489 | 12,588 [12,392–12,608] | 397 [397–397] | — |
| loops-and-parallels | cut | traces | 5 | ok | 1.180 [1.166–1.287]; 1.287 | 1.077 [1.072–1.087]; 1.087 | 2,280 [2,264–2,280] | — | External reference |
| loops-and-parallels | both | glued | 5 | ok | 1.294 [1.271–1.315]; 1.315 | 1.184 [1.169–1.211]; 1.211 | 2,420 [2,416–2,608] | 390 [390–390] | — |
| loops-and-parallels | both | glued-check | 5 | ok | 3.636 [3.599–3.705]; 3.705 | 3.518 [3.482–3.587]; 3.587 | 12,368 [12,320–12,420] | 390 [390–390] | — |
| double-ring-3 | full | Traces group | 5 | ok | 0.603 [0.599–0.628]; 0.628 | 0.523 [0.520–0.548]; 0.548 | 2,276 [2,156–2,280] | — | External reference, groups only |
| double-ring-3 | full | graph | 5 | ok | 1.235 [1.222–1.303]; 1.303 | 1.141 [1.123–1.204]; 1.204 | 2,712 [2,596–2,808] | — | Traces canonical |
| double-ring-3 | full | cover | 5 | ok | 1.215 [1.200–1.263]; 1.263 | 1.119 [1.107–1.170]; 1.170 | 2,584 [2,548–2,668] | 688 [688–688] | Traces canonical, graph outputs |
| double-ring-3 | full | cover-check | 5 | ok | 3.720 [3.669–3.833]; 3.833 | 3.599 [3.524–3.700]; 3.700 | 12,528 [12,384–12,560] | 688 [688–688] | — |
| double-ring-3 | full | traces | 5 | ok | 1.257 [1.194–1.311]; 1.311 | 1.152 [1.097–1.178]; 1.178 | 2,280 [2,272–2,280] | — | External reference |
| double-ring-3 | cut | Traces group | 5 | ok | 0.599 [0.594–0.657]; 0.657 | 0.511 [0.509–0.567]; 0.567 | 2,156 [2,156–2,280] | — | External reference, groups only |
| double-ring-3 | cut | graph | 5 | ok | 1.231 [1.202–1.300]; 1.300 | 1.136 [1.105–1.203]; 1.203 | 2,652 [2,636–2,724] | — | Traces canonical |
| double-ring-3 | cut | cover | 5 | ok | 1.205 [1.188–1.250]; 1.250 | 1.102 [1.095–1.106]; 1.106 | 2,584 [2,404–2,708] | 607 [607–607] | Traces canonical, graph outputs |
| double-ring-3 | cut | cover-check | 5 | ok | 3.679 [3.627–3.721]; 3.721 | 3.554 [3.456–3.590]; 3.590 | 12,540 [12,448–12,636] | 607 [607–607] | — |
| double-ring-3 | cut | traces | 5 | ok | 1.198 [1.177–1.304]; 1.304 | 1.103 [1.081–1.198]; 1.198 | 2,276 [2,156–2,280] | — | External reference |
| double-ring-3 | both | glued | 5 | ok | 1.303 [1.285–1.399]; 1.399 | 1.197 [1.176–1.282]; 1.282 | 2,432 [2,416–2,588] | 643 [643–643] | — |
| double-ring-3 | both | glued-check | 5 | ok | 3.824 [3.780–3.844]; 3.844 | 3.704 [3.662–3.716]; 3.716 | 12,404 [12,224–12,488] | 643 [643–643] | — |
| double-ring-8 | full | Traces group | 5 | ok | 0.645 [0.624–0.653]; 0.653 | 0.566 [0.545–0.574]; 0.574 | 2,156 [2,156–2,280] | — | External reference, groups only |
| double-ring-8 | full | graph | 5 | ok | 1.320 [1.310–1.324]; 1.324 | 1.222 [1.213–1.228]; 1.228 | 2,716 [2,624–2,728] | — | Traces canonical |
| double-ring-8 | full | cover | 5 | ok | 1.548 [1.531–1.559]; 1.559 | 1.452 [1.432–1.460]; 1.460 | 2,556 [2,460–2,708] | 2,351 [2,351–2,351] | Traces canonical, graph outputs |
| double-ring-8 | full | cover-check | 5 | ok | 4.579 [4.532–4.709]; 4.709 | 4.455 [4.402–4.467]; 4.467 | 12,528 [12,452–12,628] | 2,351 [2,351–2,351] | — |
| double-ring-8 | full | traces | 5 | ok | 1.260 [1.256–1.349]; 1.349 | 1.159 [1.154–1.235]; 1.235 | 2,280 [2,264–2,280] | — | External reference |
| double-ring-8 | cut | Traces group | 5 | ok | 0.620 [0.609–0.625]; 0.625 | 0.541 [0.532–0.545]; 0.545 | 2,156 [2,156–2,280] | — | External reference, groups only |
| double-ring-8 | cut | graph | 5 | ok | 1.295 [1.286–1.332]; 1.332 | 1.197 [1.189–1.228]; 1.228 | 2,624 [2,524–2,724] | — | Traces canonical |
| double-ring-8 | cut | cover | 5 | ok | 1.475 [1.454–1.542]; 1.542 | 1.373 [1.360–1.444]; 1.444 | 2,604 [2,504–2,732] | 2,132 [2,132–2,132] | Traces canonical, graph outputs |
| double-ring-8 | cut | cover-check | 5 | ok | 4.419 [4.401–4.421]; 4.421 | 4.286 [4.284–4.302]; 4.302 | 12,552 [12,348–12,628] | 2,132 [2,132–2,132] | — |
| double-ring-8 | cut | traces | 5 | ok | 1.229 [1.212–1.245]; 1.245 | 1.129 [1.117–1.151]; 1.151 | 2,156 [2,156–2,280] | — | External reference |
| double-ring-8 | both | glued | 5 | ok | 1.433 [1.396–1.523]; 1.523 | 1.325 [1.288–1.407]; 1.407 | 2,456 [2,432–2,608] | 3,119 [3,119–3,119] | — |
| double-ring-8 | both | glued-check | 5 | ok | 6.191 [6.176–6.285]; 6.285 | 6.066 [6.056–6.154]; 6.154 | 12,416 [12,336–12,416] | 3,119 [3,119–3,119] | — |
| double-ring-16 | full | Traces group | 5 | ok | 0.685 [0.661–0.713]; 0.713 | 0.603 [0.579–0.633]; 0.633 | 2,276 [2,156–2,280] | — | External reference, groups only |
| double-ring-16 | full | graph | 5 | ok | 1.569 [1.555–1.609]; 1.609 | 1.462 [1.450–1.502]; 1.502 | 2,844 [2,720–2,956] | — | Traces canonical |
| double-ring-16 | full | cover | 5 | ok | 2.990 [2.976–3.075]; 3.075 | 2.895 [2.882–2.979]; 2.979 | 2,552 [2,404–2,696] | 6,615 [6,615–6,615] | Traces canonical, graph outputs |
| double-ring-16 | full | cover-check | 5 | ok | 7.630 [7.595–7.655]; 7.655 | 7.502 [7.465–7.529]; 7.529 | 12,448 [12,344–12,548] | 6,615 [6,615–6,615] | — |
| double-ring-16 | full | traces | 5 | ok | 1.299 [1.281–1.353]; 1.353 | 1.203 [1.184–1.250]; 1.250 | 2,156 [2,156–2,280] | — | External reference |
| double-ring-16 | cut | Traces group | 5 | ok | 0.641 [0.632–0.658]; 0.658 | 0.561 [0.552–0.578]; 0.578 | 2,272 [2,156–2,280] | — | External reference, groups only |
| double-ring-16 | cut | graph | 5 | ok | 1.509 [1.505–1.534]; 1.534 | 1.410 [1.409–1.436]; 1.436 | 2,768 [2,664–2,956] | — | Traces canonical |
| double-ring-16 | cut | cover | 5 | ok | 2.727 [2.711–2.735]; 2.735 | 2.631 [2.610–2.641]; 2.641 | 2,616 [2,424–2,836] | 6,139 [6,139–6,139] | Traces canonical, graph outputs |
| double-ring-16 | cut | cover-check | 5 | ok | 7.019 [6.994–7.145]; 7.145 | 6.888 [6.871–7.020]; 7.020 | 12,564 [12,464–12,624] | 6,139 [6,139–6,139] | — |
| double-ring-16 | cut | traces | 5 | ok | 1.262 [1.245–1.296]; 1.296 | 1.164 [1.149–1.189]; 1.189 | 2,156 [2,156–2,280] | — | External reference |
| double-ring-16 | both | glued | 0 | unsupported | — | — | — | — | — |
| double-ring-16 | both | glued-check | 0 | unsupported | — | — | — | — | — |
| double-loops-12 | full | Traces group | 5 | ok | 0.714 [0.713–0.822]; 0.822 | 0.634 [0.627–0.719]; 0.719 | 2,280 [2,152–2,280] | — | External reference, groups only |
| double-loops-12 | full | graph | 5 | ok | 1.505 [1.407–1.694]; 1.694 | 1.371 [1.286–1.508]; 1.508 | 2,680 [2,596–2,808] | — | Traces canonical |
| double-loops-12 | full | cover | 5 | ok | 4.615 [4.585–4.639]; 4.639 | 4.520 [4.483–4.541]; 4.541 | 2,704 [2,556–2,732] | 11,568 [11,568–11,568] | Traces canonical, graph outputs |
| double-loops-12 | full | cover-check | 5 | ok | 7.151 [7.105–7.306]; 7.306 | 7.025 [6.981–7.168]; 7.168 | 12,496 [12,356–12,636] | 11,568 [11,568–11,568] | — |
| double-loops-12 | full | traces | 5 | ok | 1.442 [1.326–1.510]; 1.510 | 1.324 [1.229–1.388]; 1.388 | 2,280 [2,156–2,280] | — | External reference |
| double-loops-12 | cut | Traces group | 5 | ok | 0.763 [0.703–0.778]; 0.778 | 0.673 [0.620–0.697]; 0.697 | 2,280 [2,152–2,280] | — | External reference, groups only |
| double-loops-12 | cut | graph | 5 | ok | 1.398 [1.316–1.560]; 1.560 | 1.291 [1.207–1.428]; 1.428 | 2,636 [2,556–2,680] | — | Traces canonical |
| double-loops-12 | cut | cover | 5 | ok | 4.350 [4.344–4.386]; 4.386 | 4.257 [4.248–4.283]; 4.283 | 2,664 [2,544–2,796] | 10,917 [10,917–10,917] | Traces canonical, graph outputs |
| double-loops-12 | cut | cover-check | 5 | ok | 6.942 [6.836–7.056]; 7.056 | 6.803 [6.714–6.936]; 6.936 | 12,560 [12,388–12,620] | 10,917 [10,917–10,917] | — |
| double-loops-12 | cut | traces | 5 | ok | 1.352 [1.321–1.388]; 1.388 | 1.255 [1.222–1.290]; 1.290 | 2,280 [2,152–2,280] | — | External reference |
| double-loops-12 | both | glued | 5 | ok | 3.268 [3.251–3.369]; 3.369 | 3.156 [3.141–3.252]; 3.252 | 3,244 [3,152–3,300] | 17,381 [17,381–17,381] | — |
| double-loops-12 | both | glued-check | 5 | ok | 31.145 [31.085–31.859]; 31.859 | 30.990 [30.927–31.686]; 31.686 | 16,452 [16,384–16,596] | 17,381 [17,381–17,381] | — |

Canonical Traces median wall time is lower on parallel-four full `graph`, loops-and-parallels cut `graph`, loops-and-parallels cut `cover`, double-ring-3 cut `graph`, double-ring-3 cut `cover`, double-ring-8 full `graph`, double-ring-8 full `cover`, double-ring-8 cut `graph`, double-ring-8 cut `cover`, double-ring-16 full `graph`, double-ring-16 full `cover`, double-ring-16 cut `graph`, double-ring-16 cut `cover`, double-loops-12 full `graph`, double-loops-12 full `cover`, double-loops-12 cut `graph`, double-loops-12 cut `cover`.

Canonical Traces median CPU time is lower on parallel-four full `graph`, loops-and-parallels cut `graph`, loops-and-parallels cut `cover`, double-ring-3 cut `graph`, double-ring-8 full `graph`, double-ring-8 full `cover`, double-ring-8 cut `graph`, double-ring-8 cut `cover`, double-ring-16 full `graph`, double-ring-16 full `cover`, double-ring-16 cut `graph`, double-ring-16 cut `cover`, double-loops-12 full `graph`, double-loops-12 full `cover`, double-loops-12 cut `graph`, double-loops-12 cut `cover`.

<!-- END process-times -->

## Run and trust limits

<!-- BEGIN run -->

Revision `a1fb47e75cf1e261a9d77c6f4e48488bcdb95184`, dirty tree `false`, UTC `2026-12-31T17:31:16.785873+00:00`. Benchmark CPU affinity `8`, total memory 30.9 GiB. System load averages were `1.47 5.37 8.67` before sampling and `1.44 5.30 8.63` afterwards.

The run selected 6 quartic fixtures with 5 process samples per available operation and 21 batches per word method with a 1,000,000-node word budget. The per-process wall limit was 30 s, the cover search budget was 100,000 refinement nodes, and the independent subgroup validation cap was 4,096 generators at any one stabiliser level. The metadata records the toolchains, hardware, command lines and reference binary digests. [Run metadata](stabilisation.meta)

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
