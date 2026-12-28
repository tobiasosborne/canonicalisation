# Handoff · 28 December 2026

The last published checkpoint before recovery was `f45fd90`. This checkpoint
collects the staged and unstaged work that survived the interruption.
The [original tree](../archive/README.md) is unchanged. The active build
uses Rust 1.85 or later and the [pinned Lean version](../lean/lean-toolchain).

## What can be checked today

**For a result that another process can verify, use the signed-word
solver and `canon-check`.** The [file protocol](protocol.md) binds the
certificate to the caller's action. The checker reconstructs the orbit,
checks closure and verifies the minimum, sign and transport paths. The
[network example](../examples/network.rs) exports the same input format.
The scalar sunset has 192 signed states and six automorphisms. The group
order and stabiliser returned by Rust are separate from that certificate.

**For two distinguished sides of unordered pairs, use the
[paired interface](paired.md).** It produces a cycle normal form and can
stream one signature per class. Ten pairs per side give 42 classes, seven
survivors under left antisymmetry and one connected survivor. The 42 orbit
sizes sum to $20!$. With twenty pairs per side the Rust example visits
627 classes and checks their sum against $40!$. Lean proves the
[classification and sign rule](proofs/paired.md) and the
[orbit-size sum for every pair count](../lean/Canon/WiringOrbit.lean).

**For the experimental branch-and-bound search, use
[`coset::canonicalise`](../src/coset.rs).** Its budget counts visited
cosets. The default word solver counts distinct signed states. Their
budgets have different meanings. The coset result carries a permutation
and stabiliser generators. The existing command-line checker accepts
only the orbit format.

## Where verification stops

| Area | Checked in Lean | Open at the checkpoint |
|---|---|---|
| Group representation | Faithful signed embedding, executable chain construction, membership and order | Correspondence with the optimised Rust chain builder |
| Coset search | `Coset.verify_exact` proves soundness given a valid chain and a sound bound checker | Rust does not emit the Lean rows. The concrete Rust bound and completeness of certificate production are unproved |
| Paired results | `PairCheck` decodes tables and proves representative entries and the signs possible for a given transport | No single acceptance function or CLI checks an entire Rust paired claim |
| Exact arithmetic | Addition, multiplication, products and per-step width bounds | The full multi-limb division loop remains outside the proof |

The [proof index](proofs/README.md) separates the modules with written
Lamport proofs from the six recovered modules whose standalone write-ups
are still missing. Kernel checking covers Lean definitions and theorems.
Parsing, compiled executables and equivalence to the Rust implementation
remain separate testing boundaries. The [roadmap](plan.md) describes
the wider project and its acceptance criteria.

## Reproduce the checkpoint

Run these commands from the repository root.

```sh
make check
cargo +1.85.0 test --locked
make replay
make demo
cargo run --locked --example paired -- 20
make book
```

The clean build audited 3,115 declarations across 30 Lean modules.
Each signed-word producer passed 93 round trips with exact and
insufficient budgets, plus three checker acceptances and 33 rejections.
Rust 1.85 passed 60 unit and integration tests and one doctest.
The [book](reading.md) is optional and requires Pandoc. Its local entry
point is `target/book/index.html`.
