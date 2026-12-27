# Independent replay sample

[ref-b-sample.tsv](ref-b-sample.tsv) is a projection of the sealed reference B
outputs. It contains all six golden cases, four T2 cases per objective and
root-kind pair, and seven T3 cases including 77, 535 and 923. The
[selection](../../tools/refgate.py) is deterministic. The originating files were
regenerated with Julia 1.13.3 and checked against the four full-file SHA-256
values recorded on [19 October](../compare/runs/2026-10-19-m0/README.md).
The C producer and the Python semantic model supplied no expected answers.

From the repository root, `make check` replays the sample. With a built CLI
`python3 tools/refgate.py --live` also reconstructs it from the Julia source.
The live check requires Julia and its standard library. The default sample
and `make refgate` need only C and Python. The latter regenerates the whole
manifest and compares the SHA-256 of every tier with the original sealed
output. `make refgate-live` additionally runs the Julia reference and locates
the first mismatching field. See [FORMAT](../compare/FORMAT.md) for what
these records establish. Neither a digest nor agreement proves the algorithm.
