# Canonicalisation

**Our goal is to make the cost of a mathematical physics calculation scale
with the amount of genuinely distinct mathematics it contains.**

A Lagrangian can fit on one line. Its perturbative expansion can exhaust
a computer's memory. How much of that expansion ever needs to exist?

We're building towards [a compiler for mathematical physics](docs/vision.md).
Give it a physical model, its symmetries and an observable. It should find
a way to compute directly with equivalence classes, reuse intermediate
results and explain why every sign, multiplicity and cancellation is correct.
We aim to match or beat the fastest specialist codes through a general
interface that makes the answer easy to use and independently check.

**Today** the Rust library canonicalises tensors, generates Feynman diagrams
and reduces systems of identities. It keeps the maps and symmetry groups
needed for later calculations. Lean independently checks the results
listed in the [proof index](docs/proofs/README.md).

**In this release candidate** a [common result](docs/answer.md) connects
signed words, open networks, sparse graphs, quartic contractions and
directed QED diagrams. It keeps the representative, every transport, the
input symmetries and the sign. It also records which of these have been
checked. Try [two glued vertices](#one-diagram-three-readings) to see why
the result keeps every symmetry, even when a coefficient vanishes.
The first large test is [three-loop photon scattering in massive QED](docs/qed-programme.md).
We seek a closed-form generating function for any even number of photons.
The library's [QED tools](docs/qed.md) work at the diagram level. A separate
[research calculation](research/qed/README.md) has the integrated
coefficients of one sector through 100 photons, under stated hypotheses.
It has its own checks and the library does not depend on it.
An optional [bridge](bridge/qed/README.md) connects the two at four photons.
The library picks 61 of 630 labelled diagrams, and their weighted sum gives
the stored all-plus result exactly.

[Run the example](#three-wires-two-answers) · [Rust API](src/lib.rs) ·
[Reusing an answer](docs/answer.md) · [Gluing](docs/glued.md) ·
[Networks](docs/networks.md) · [Paired wirings](docs/paired.md) · [Groups](docs/groups.md) ·
[Proof index](docs/proofs/README.md) · [File formats](docs/protocol.md) ·
[Algorithm roadmap](docs/plan.md) · [Handoff and verification status](docs/handoff.md)

## One diagram, three readings

Join the four slots on the left to the four on the right, in order.
The [gluing example](examples/glued.rs) canonicalises the closed diagram
once and reuses its symmetries.

```sh
cargo run --locked --example glued
```

| What the vertices mean | What the calculation gives |
|---|---|
| Identical scalar interactions | Permuting the four lines gives 24 symmetries. Forgetting the cut admits vertex exchange too. The scalar weight becomes $1/48$ with factorial-normalised vertices. |
| Alternating tensors | Exchanging two lines changes both signs, so their product survives. If only the left vertex alternates, the same exchange forces zero. This last question requires distinguishing the two vertices. |
| Algebraic curvature tensors | Bianchi leaves one independent contraction on this topology. In the selected basis the square is $-2$ times the crossed contraction. |

```rust
use canonicalisation::{Sign, glued::Gluing};

let diagram = Gluing::new(&[None; 4], &[None; 4], &[0, 1, 2, 3]).unwrap();
let result = diagram.analyse().unwrap();
let view = result.canon();
assert_eq!(view.stabiliser_order().to_string(), "48");
assert_eq!(view.coefficient().alternating, Sign::Positive);
assert_eq!(result.marked_mixed(), Sign::Zero);
assert_eq!(view.coefficient().coordinates[0].numerator, -2);
```

Run `make quartic-check` to compare with the specialised reducer and an
[independent enumeration](tests/data/README.md) of all 105 pairings of
eight slots. The [integration test](tests/flag_bridge.rs) also checks
the maps in two graph orders. An answer records the evidence available
for each claim. Producing a certificate and checking it are separate steps.

The [gluing guide](docs/glued.md) replays your own slots in Lean.
`make glued-check` does this for all 105 pairings and rejects every
corrupted claim in its suite. `make flag-check` recovers the same groups
a second way, from [graph coverage proofs](docs/sparse-coverage.md).
Each rejects a certificate that has lost a boundary symmetry. Rust still
solves the curvature equations. Lean checks the coordinates it reports.

## From 20! wirings to 42 diagrams

Take ten unordered pairs of ports on each side. Connect each left port
to a distinct right port. Follow the alternating cycles and record their
half-lengths. Every shape occurs exactly once among the partitions of ten.
The library generates **42 shapes directly** and recovers how many of
the $20!$ labelled wirings each represents. Making the left pairs
antisymmetric leaves **seven** surviving classes. Only one is connected.

```sh
cargo run --release --example paired
```

The [twenty-port guide](docs/paired.md) walks through the smallest example
and explains why all 42 orbit sizes add up to $20!$. Use the optional
[reading edition](docs/reading.md) to browse the mathematics, search
the proofs and jump to the Lean sources offline.

The same question arises in the [quartic atlas](docs/quartic-index.md),
[curvature identities](docs/proofs/covariant.md), [primitive diagrams](docs/primitive.md)
and [non-invertible symmetries](docs/fusion.md). What can we compute once
and safely reuse everywhere it occurs?

## Three wires, two answers

Start with **signed words**. A move may permute positions, rename labels
and change sign. A tensor network becomes a word by recording the
partner of each port.

Connect three ports on the left to three on the right. Encode a wiring by
listing the right-hand partners in left-hand order. For example, `[2, 0, 1]`
connects left port 0 to right port 2.

- In [the scalar sunset example](examples/sunset.action), each end can
  freely exchange its three internal ports. There are six distinct wirings.
  Separately, six of the 36 pairs of local permutations fix the identity
  wiring. These six automorphisms give the familiar weight $1/6$ with
  individually fixed external legs and factorial-normalised scalar vertices.
- In [the antisymmetric example](examples/antisymmetric.action), each
  left-hand swap changes sign. Swap the first two positions, then exchange
  labels 0 and 1. The wiring returns to itself with opposite sign. Thus a
  contraction $A_{aijk}B_b{}^{ijk}$ with these antisymmetric and symmetric
  triples vanishes over the rationals.

[Lean checks all four choices of endpoint signs](lean/Canon/ThreeLines.lean)
and independently counts the scalar stabiliser. Use [group analysis](docs/groups.md) to compute the input stabiliser,
its order and an explicit sign-reversing symmetry when one exists.

### Run it

Use Rust 1.85+ with Cargo, GNU Make and [elan](https://github.com/leanprover/elan).
The [Lean version](lean/lean-toolchain) is pinned. Both implementations use
only their respective standard libraries.

```sh
make demo
```

Selected lines from the run follow.

```text
sunset            verified + [0, 1, 2] (6 signed states)
antisymmetric     verified 0 [0, 1, 2] (12 signed states)
negative          verified - [0, 1] (2 signed states)
network           verified + [4, 5, 6, 8, 0, 1, 2, 9] (192 signed states)
```

Inspect `target/demo/antisymmetric.orbit`. Its last two lines are the
two cancellation witnesses. `word 0` is the empty path. `opposite 2 0 2`
applies generators 0 and 2, in that order.

The `network` example starts with [two four-slot vertices](examples/network.rs)
and distinguishes the external legs. There are 1,152 ways to permute the
ports and exchange the vertices. Exactly 192 different labelled wirings
result. The quotient $1152/192 = 6$ recovers the symmetry factor's
denominator without first fixing the external slots. The [network
guide](docs/networks.md) also covers loops, odd factors and pinned indices.

To run either producer against the same checker after `make build`,

```sh
target/debug/canon examples/negative.action 2 > target/rust.orbit
lean/.lake/build/bin/canon-reference examples/negative.action 2 > target/lean.orbit
lean/.lake/build/bin/canon-check examples/negative.action target/rust.orbit
lean/.lake/build/bin/canon-check examples/negative.action target/lean.orbit
```

The numeric argument limits distinct signed states, including the initial
state. When the orbit exceeds the budget, the command fails without a
partial answer. A sign of `0` certifies cancellation. A unique sign leaves
open vanishing by other identities.

## From Rust

```rust
use canonicalisation::{Generator, Sign, canonicalise};

let swap = Generator {
    negative: true,
    positions: vec![1, 0],
    labels: vec![0, 1],
};
let result = canonicalise(&[1, 0], 2, &[swap], 2).unwrap();
assert_eq!(result.word(), &[0, 1]);
assert_eq!(result.sign(), Sign::Negative);
assert_eq!(result.transporter(), vec![0]);
```

A generator reads `x[positions[i]]` and maps that label through `labels`.
The sign bit accumulates by XOR. Paths use zero-based generator indices.
The result exposes the discovery tree and, for cancellation, a second
transporter. Run `cargo doc --open --no-deps` for the full API.

## Design and verification

| Rust entry point | Result | Independent checking |
|---|---|---|
| [`canonicalise`](src/lib.rs) | Least word, sign and generator paths within a signed-state budget | `canon-check` replays the orbit certificate |
| [`analysis::analyse`](src/analysis.rs) | The same result plus the group and input stabiliser | The orbit certificate covers the word result |
| [`coset::certify`](src/coset.rs) | Least word, sign, transport and stabiliser by branch and bound within a node budget | [Compact replay](docs/coset.md) with `canon-check` verifies the result, including the stabiliser |
| [`paired::canonicalise`](src/paired.rs) | Cycle normal form and signed transport for two distinguished sides of pairs | [Paired replay](docs/paired.md#check-a-full-answer-in-lean) with `canon-check` verifies the profile, moves, orders and signs |
| [`answer`](docs/answer.md) | One view of the representative, transports, input stabiliser, sign and evidence for five kinds of input | `canon-answer-check` replays a word answer against the caller's action. The other kinds use their own checkers |
| [`answer::covered`](docs/sparse-coverage.md) | A graph's canonical form with a proof covering the whole search tree | `canon-sparse-cover-check` verifies global canonicality, every transport and the exact group order. Its `--tensor` mode checks signed contractions with full slot symmetries |
| [`glued::Gluing`](docs/glued.md) | Full, marked and boundary groups of two glued quartic pieces, with signs and curvature coordinates | `canon-glued-check` rebuilds the diagram from the caller's slots. `canon-flag-check` recovers the groups from graph coverage proofs |
| [`qed`](docs/qed.md) | Directed QED diagrams, marked propagators and diagrams with one electron circle | `canon-qed-check` replays classes, cuts and marked claims. `canon-qed-chords-check` verifies that a list of circles is complete |

[The Lean reference solver](lean/Canon/Solve.lean)
has proofs of success, invalid input and exhaustion. [The independent
checker](lean/Canon/Verify.lean) reconstructs states, checks closure under
every generator, and verifies minimality, signs and transporters. Its
input is the caller's problem together with the proposed certificate.

The proofs concern typed Lean values. Rust's implementation, text parsing
and native code generation have separate testing boundaries. The checker
can validate a particular Rust result without trusting how Rust found it.
See the [proof index](docs/proofs/README.md) for all assumptions and
the corresponding structured mathematical arguments. Coverage proofs can
be much more expensive than the fast witness search, which remains
available. We make no general claim about speed. The
[measurement page](docs/measurements/stabilisation.md) records one small
baseline on one machine and states its scope.

| Command | Purpose |
|---|---|
| `make check` | Format, lint, test, build proofs, audit axioms and compare both producers with an independent Python group enumeration |
| `make replay` | Replay the library and dependencies in a fresh Lean kernel environment |
| `make book` | Build a searchable offline edition with native mathematical typesetting, using Pandoc |
| `cargo bench --locked --bench orbit` | Measure five Rust workloads and write per-batch CSV to stdout |

Full checks also require Python 3.10+, rustfmt and Clippy. See
[contributing](CONTRIBUTING.md) for the proof standard and measurements.

## Project history

The [original project](archive/README.md) is preserved under `archive/v1`.
It is outside the active build. This project retains the
[GNU Affero General Public License, version 3 or later](LICENSE).
