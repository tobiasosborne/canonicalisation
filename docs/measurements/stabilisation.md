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
expansion represented by the result. They do not measure how many gluings
the producer visits. [Raw joint samples](stabilisation-stability.csv),
[raw group-only samples](stabilisation-glued-traces.csv)

<!-- BEGIN glued-work -->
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
<!-- END process-times -->

## Run and trust limits

<!-- BEGIN run -->
<!-- END run -->

These are small samples from a shared laptop with varying clock speeds,
with CPU pinning as the only isolation. Comparisons are local to this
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
