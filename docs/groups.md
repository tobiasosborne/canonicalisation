# Which symmetries remain?

A canonical word tells you where an object can go. The stabiliser tells
you what you can still do to it. Try the same wiring with two choices
of sign.

```sh
cargo run --example stabiliser
```

Three indistinguishable ports at each end give $3!\times3!=36$ local
reorderings. Pick the identity wiring. Every slot permutation $p$ has
exactly one matching label permutation $p^{-1}$ that restores it.
There are six such pairs. The [small Lean example](proofs/signed.md#three-parallel-lines)
checks the count independently.

| Input | Unsigned images | Signed images | Group order | Stabiliser order | Odd fixer |
|---|---:|---:|---:|---:|---|
| Symmetric at both ends | 6 | 6 | 36 | 6 | No |
| Antisymmetric at one end | 6 | 12 | 36 | 6 | Yes |

The orbit–stabiliser identity here uses **unsigned** images. The
stabiliser fixes the word and may reverse the sign. Dividing by 12 in
the second row would count only those elements fixing the positive state.

## Ask for the group data

[`analysis::analyse`](../src/analysis.rs) takes the same four arguments as
`canonicalise`. It returns the existing result plus the unsigned orbit size,
generators of the input stabiliser, an odd fixer when present, and chains
for the whole group and for the stabiliser.

The implementation represents a signed generator on $n+m+2$ points.

| Block | Pushforward |
|---|---|
| $n$ positions | Inverse of the position lookup table |
| $m$ labels | Label permutation, offset by $n$ |
| Two sign points | Exchange exactly for a negative generator |

The blocks are disjoint, so observing all their images recovers every
field. This matters when unused labels can move, or a negative generator
leaves both other blocks fixed. The resulting order includes precisely
those symmetries encoded by the action. Using that number as a physical
symmetry factor requires an appropriate model of the diagram.

## How to get generators without listing the group

Record a transport $t_v$ to each unsigned image $v$, taking $t_x=1$.
For every generator $s$ with $v^s=u$, follow a route out and back,

$$x \xrightarrow{t_v} v \xrightarrow{s} u \xrightarrow{t_u^{-1}} x.$$

The product $t_v s t_u^{-1}$ fixes $x$. Chaining such loops along a
path cancels consecutive transports, recovering every fixer. This is the
[Schreier argument](proofs/schreier.md). The implementation removes
identities and identical group elements. Agreement on the input word
alone is insufficient to identify two group elements.

## A group with more than a machine word of elements

[`group::StabilizerChain`](../src/group.rs) also works independently of words.
This example constructs $S_{64}$ from adjacent swaps.

```rust
use canonicalisation::group::{Permutation, StabilizerChain};

let swaps: Vec<_> = (1..64).map(|i| {
    let mut images: Vec<_> = (0..64).collect();
    images.swap(i - 1, i);
    Permutation::new(images).unwrap()
}).collect();
let chain = StabilizerChain::build(64, &swaps).unwrap();
assert!(chain.contains(&swaps[0]));
assert_eq!(chain.order_factors()[0], 64);
println!("{}", chain.order_decimal());
```

At level $i$ the preceding points are fixed. The orbit length of the
next point is the index of the next stabiliser. Multiplying those lengths
gives the order. The empty chain has order one. Membership strips a
representative for the image at each level, then tests that the final
residue is the identity. See the [proof of sifting and order](proofs/chain.md).

## Searching by cosets

[`coset::canonicalise`](../src/coset.rs) searches sets of transports
that share a prefix. A prefix $t$ followed by a residual subgroup $H$
represents $tH$. The search splits that set using inverse transversals.
It can skip a branch if its lower bound is strictly greater than the
best word seen so far. An equal word can still reveal a sign change.

The fourth argument counts visited nodes, including the root and branches
pruned or reused. Building the chain and computing the bounds cost extra.
The result includes a concrete signed permutation as transporter, the
input stabiliser and search statistics. The [handoff](handoff.md) describes
the current gap between this Rust path and the Lean certificate rules.

## Every transport between two inputs

Take two independently canonicalised words. Once both reach the same
minimum, you can get from the first input to the second by following
the first witness and undoing the second. Call this new witness $w$.
Every other way to do it consists of a symmetry of the first input
followed by $w$. The group may be huge, yet the two endpoint results
already contain all the information you need.

```rust
use canonicalisation::{Generator, Sign, coset};

let swap = Generator { negative: true, positions: vec![1, 0], labels: vec![0, 1] };
let moves = std::slice::from_ref(&swap);
let a = coset::canonicalise(&[1, 0], 2, moves, 16).unwrap();
let b = coset::canonicalise(&[0, 1], 2, moves, 16).unwrap();
let arrows = a.transporters_to(&b).unwrap().unwrap();
assert_eq!(arrows.order_decimal(), "1");
assert_eq!(arrows.sign(), Sign::Negative);
assert!(arrows.contains(&swap).unwrap());
```

The [transporter query](../src/transport.rs) checks that the domains and
signed groups agree. The two generating lists can differ. Distinct orbits
give `Ok(None)`. Both signs in one nonempty set give `Sign::Zero`.
To test a candidate $g$, check whether $gw^{-1}$ belongs to the source
stabiliser. This takes one sift, even when many group elements act the
same way on a particular word. The [proof](proofs/skeleton.md) also
explains when transporting more general data gives a path-independent
answer.

## What is checked today

The `orbit-v1` checker verifies the canonical word, its signs, paths and
signed orbit size. It does not read the extra Rust group data. Lean
proves the group-theoretic algorithms under their stated hypotheses,
including an [executable chain construction](proofs/build-chain.md).
The Rust chain builder is tested against small enumerated groups. Its
explicit inverse transversals can require cubic space in the degree.
The orbit budget bounds the number of signed states, independently of
the cost of group analysis.
