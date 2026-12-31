# Traces comparison for closed quartics

Run from the repository root on Linux with Python, SymPy, GNU time and an
existing dreadnaut. The example uses the local nauty 2.8.8 distribution.

```sh
ref="$PWD/target/frontier/reference/usr"
export LD_LIBRARY_PATH="$ref/lib/x86_64-linux-gnu:$ref/lib"
mkdir -p target
python3 benches/glued_reference.py --dreadnaut "$ref/bin/dreadnaut" \
  --repeat 3 --timeout 30 --artifacts target/glued-traces > target/glued-traces.csv
(
  git rev-parse HEAD
  uname -sm
  lscpu
  python3 -c 'import platform, sympy; print(platform.python_version(), sympy.__version__)'
  /usr/bin/time --version
  sha256sum "$ref/bin/dreadnaut" "$ref/lib/x86_64-linux-gnu/libnauty-2.8.8.so" \
    "$ref/lib/libcliquer.so.1"
) > target/glued-traces.meta
```

The artifacts directory must be new. It holds the exact dreadnaut input for
each operation and stdout for each timed sample. Record the command and flags
with the CSV and metadata. Use a successful run for comparisons.
Select fixtures with repeatable `--case` or supply a nonempty JSON mate word
and its cut. Each consecutive block of four zero-based flags is one vertex.

```sh
python3 benches/glued_reference.py --dreadnaut "$ref/bin/dreadnaut" \
  --mate '[4,5,6,7,0,1,2,3]' --cut 1 --repeat 1
```

The graph has one node per vertex and one per flag. Each flag joins its
owner and its mate. Thus the two flags of a loop remain distinct and each
parallel edge can move independently of the others. Vertex and flag colour
classes recover the node types. In the CUT run, the two ordered sides
split the vertex colours. An automorphism of this graph gives a
mate-preserving permutation of flags and their vertex blocks. Conversely,
each such flag permutation uniquely determines the vertex permutation
and preserves both kinds of edge.

The harness checks each generator against the mate word and uses SymPy to
count the generated group exactly. The boundary action is on the left flag
of each crossing edge. Fixing those flags also fixes their mates, so the
CUT order divided by the boundary image order gives the pointwise kernel.
Custom input coverage relies on Traces supplying a complete generating set.
The fixed cases also check the following independently known orders.

| Fixture | Cut after | FULL | CUT | CUT kernel |
|---|---:|---:|---:|---:|
| parallel-four | 1 | 48 | 24 | 1 |
| loops-and-parallels | 1 | 16 | 8 | 4 |
| double-ring-3 | 1 | 48 | 16 | 2 |
| double-ring-8 | 4 | 4,096 | 512 | 64 |
| double-ring-16 | 8 | 2,097,152 | 131,072 | 16,384 |
| double-loops-12 | 6 | 32,916,739,307,706,777,600 | 35,624,176,739,942,400 | 35,624,176,739,942,400 |

The first two cases permit a side exchange in FULL. The rings have two
edges per bundle, a dihedral vertex group and one reflection preserving the
ordered cut. Two independent crossing-bundle swaps and that reflection
give the CUT boundary image of order eight. The last case has twelve
isolated two-loop vertices. Each has eight internal symmetries from two
loop reversals and their exchange. The vertices can permute freely in FULL
and within their side in CUT.

Each CSV row gives raw process wall time and Linux `wait4` user plus system
CPU time. These include startup, parsing, automorphism generation and
printing. Peak RSS in KiB comes from a second invocation under GNU time
with identical input. The byte counts cover dreadnaut stdin and stdout.
Graph construction, generator validation and exact order arithmetic run
outside the process timings. Traces is asked for automorphism generators
with canonical labelling disabled (`At` and `-c x`). The cached dreadnaut
uses a clock seed, so the generator list and its length can vary.
The comparison covers group generation
for one given closed graph. Coefficient algebra, transport, gluing search
and certificate replay are outside its scope.

For a comparison that also requests a canonical labelling, pass
`--dreadnaut` to the [joint harness](stability.md). It uses the same
timing wrapper for the Rust and Traces processes.

`--validate-only` checks the same outputs without collecting time or RSS.
The wall deadline still applies. `--command-log FILE` appends subprocess
command lines and, with `--artifacts`, saves the separate GNU time reports
alongside the request and response files.
