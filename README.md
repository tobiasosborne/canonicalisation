# Canonicalisation

Canonicalise tensors, generate Feynman diagrams and reduce identities under
the symmetries of a problem. The Rust library keeps witnesses and symmetry
groups for later calculations. Lean checks the results described in the
[proof index](docs/proofs/README.md).

**Project direction.** First [stabilise the library](docs/handoff.md).
Then [seek a closed-form three-loop generating function](docs/qed-programme.md)
for low-energy photon scattering in massive QED. Today's [QED tools](docs/qed.md)
generate and check diagrams. Evaluating amplitudes is future work.

The handoff also summarises the [quartic atlas](docs/quartic-index.md),
[curvature derivatives](docs/proofs/covariant.md), [primitive diagrams](docs/primitive.md)
and [non-invertible symmetries](docs/fusion.md).

[Run the example](#three-wires-two-answers) · [Rust API](src/lib.rs) ·
[Networks](docs/networks.md) · [Paired wirings](docs/paired.md) · [Groups](docs/groups.md) ·
[Proof index](docs/proofs/README.md) · [File formats](docs/protocol.md) ·
[Algorithm roadmap](docs/plan.md) · [Handoff and verification status](docs/handoff.md)

Start with **signed words**. One move may permute positions, rename
labels and change sign. A tensor network becomes a word by recording
the partner of each port. For an important family of diagrams we can
also **generate the classes directly**.

## From 20! wirings to 42 diagrams

Take ten unordered pairs of ports on each side. Connect each left port
to a distinct right port. Follow the alternating cycles and record their
half-lengths. Every shape occurs exactly once among the partitions of ten.
Making the left pairs antisymmetric leaves **seven** surviving classes.
Only one of those is connected.

```sh
cargo run --release --example paired
```

The [twenty-port guide](docs/paired.md) walks through the smallest example
and explains why all 42 orbit sizes add up to $20!$. Use the optional
[reading edition](docs/reading.md) to browse the mathematics, search
the proofs and jump to the Lean sources offline.

## Three wires, two answers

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

[The Lean reference solver](lean/Canon/Solve.lean)
has proofs of success, invalid input and exhaustion. [The independent
checker](lean/Canon/Verify.lean) reconstructs states, checks closure under
every generator, and verifies minimality, signs and transporters. Its
input is the caller's problem together with the proposed certificate.

The proofs concern typed Lean values. Rust's implementation, text parsing
and native code generation have separate testing boundaries. The checker
can validate a particular Rust result without trusting how Rust found it.
See the [proof index](docs/proofs/README.md) for all assumptions and
the corresponding structured mathematical arguments.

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
