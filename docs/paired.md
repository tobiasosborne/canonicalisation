# Twenty ports, forty-two diagrams

Put ten unordered pairs of ports on the left of the page and ten on the
right. Join every left port to a different right port. A computer that tries
one labelled wiring every nanosecond would spend over 77 years visiting
all $20!$ choices. There are only **42** shapes to draw.

```sh
cargo run --release --example paired
```

```text
10 pairs per side
Unsigned classes: 42
Surviving classes: 7
Connected classes: 1 (1 surviving)
Labelled orbit sizes sum to 20! = 2432902008176640000
```

The [example](../examples/paired.rs) visits each shape once and adds its
orbit size to the total. Give it `-- 20` to count the 627 shapes with
forty ports per side. The sum then needs 48 decimal digits.

## What makes two wirings the same?

The sides stay distinct. On either side, permute the pairs freely and
flip the two ports inside any pair. To count unsigned diagrams, forget
all signs. To model antisymmetric tensors on the left contracted against
symmetric tensors on the right, attach a minus sign to each left flip.
Interchanging whole pairs contributes no sign.

With two pairs on each side there are exactly two possibilities. Shrink
each pair to a vertex. The numbers next to the edges name ports on the
right, listed in left-port order.

| Wiring | Components | Signature | Automorphisms | Labelled copies | Sign |
|---|---|---|---:|---:|---|
| `[0, 1, 2, 3]` | Two double edges | `[1, 1]` | 8 | 8 | Zero |
| `[0, 3, 2, 1]` | One square | `[2]` | 4 | 16 | Positive |

For the first wiring, flip the two ends of the first double edge on both
sides. It returns with a minus sign. For the square, each reflection
preserving the sides flips **two** left pairs. Reversing the orientation
therefore preserves the sign. Both rows together account for $4!$ inputs.

## Classify one wiring

In Rust, `input[i]` names the partner of left port `i`. Pairs are
`(0, 1), (2, 3), …` on each side. Turn the square's first left pair over.

```rust
use canonicalisation::{Sign, paired};

let input = [3, 0, 2, 1];
let form = paired::canonicalise(&input).unwrap();
assert_eq!(form.signature().parts(), &[2]);
assert_eq!(form.wiring(), &[0, 3, 2, 1]);
assert_eq!(form.sign(), Sign::Negative);

let t = form.transporter();
let replay: Vec<_> = t.positions.iter().map(|&i| t.labels[input[i]]).collect();
assert_eq!(replay, form.wiring());
```

The returned transporter uses the same pullback and pushforward convention
as the signed word solver. A zero result also provides an
`odd_stabiliser()` of the **representative**. Applying it just after the
transporter supplies the opposite sign.

## Why the reduction works

Each contracted vertex has degree two. Follow a wire across, take its
mate on the right, cross back, and take its mate on the left. Repeat
until the starting port returns. A component using $k$ pairs on each side
has $2k$ wires, including the double edge at $k=1$.

Record the half-lengths in descending order. They are positive and sum
to the number of pairs $n$. They determine the wiring up to the allowed
moves. Conversely each integer partition gives one wiring. Put the cycles
in consecutive blocks. Within a block connect each even port to the
corresponding even port and each odd port to the preceding odd port, with
wraparound. This fixes a **cycle normal form**. Its order can differ from
the general word solver's lexicographic minimum.

The [Rust implementation](../src/paired.rs) walks each component once and
sorts the component descriptors. It uses $O(n)$ storage and
$O(n+c\log c)$ time for $c$ components. When generating all classes,
`paired::signatures(n)` streams the partitions directly. It needs no
labelled input and holds one pending partition.

## Count the copies and read the sign

There are $k$ choices of rotation preserving the sides and $k$ choices
of reflection. The $m_k$ components of a given size can also trade places.
Thus the number of fixers and the orbit size are

$$
D=\prod_{k:m_k>0} (2k)^{m_k}m_k!,
\qquad
N=\frac{(2^n n!)^2}{D}.
$$

For `[5, 5]` the two components give $D=10^2\cdot 2=200$. Forgetting their
exchange would count every labelled wiring twice.
`exact_stabiliser_order()` and `exact_orbit_size()` keep all digits.
The shorter `stabiliser_order()` and `orbit_size()` return `None` if the
answer exceeds `u128`.

Rotations and whole-component exchanges preserve sign. A reflection
flips $k$ left pairs. A class survives precisely when **every** part is
even. Halving all the parts of a surviving partition of ten gives an
arbitrary partition of five, explaining the seven survivors. A connected
wiring must have just one component, so only `[10]` is connected.

## Check a full answer in Lean

The [square input](../examples/square.wiring) puts the middle two ports
out of order. Feed it to the Rust producer, then check the result against
the original input.

```sh
make build
target/debug/canon-paired examples/square.wiring > target/square.paired
lean/.lake/build/bin/canon-check examples/square.wiring target/square.paired
```

```text
verified - [0, 3, 2, 1] (parts [2], stabiliser 4, orbit 16)
```

The input format is `wiring-v1`, the number $n$ of pairs on **one**
side, and $2n$ right ports. For this example the certificate is

```text
paired-v1
parts 1 2
result - 0 3 2 1
positions 0 1 3 2
labels 0 1 3 2
stabiliser 4
orbit 16
```

The first number after `parts` counts components. Each of the next
three tables has $2n$ entries. `result` also gives the sign, with `0`
for both signs. The final two integers use exact decimal notation. The
[shared token grammar](protocol.md#encoding-and-failure) applies.
The empty input is `wiring-v1 0`.

The checker computes the cycle profile from the input. It verifies
that both moves preserve pairs and that the actual transport reaches the
specified normal form. It recomputes both orders and the full set of signs.
It accepts other witnesses for the same answer. The Lean checker uses
list operations and favours a small proof over fast access to large
tables. The linear-space Rust traversal and the Lean replay have
different cost profiles.

## Follow the proofs

1. [Two matchings give alternating cycles](proofs/alternating.md).
2. [A wiring class has precisely one signature](proofs/wiring.md).
3. [Symmetries of a collection of cycles determine order and sign](proofs/cycle-symmetry.md).
4. [Partition enumeration and the twenty-port calculation](proofs/partitions.md).
5. [Transporting the symmetry and sign calculations back to arbitrary wirings](proofs/paired.md).
6. [How many labelled wirings does a shape represent?](proofs/wiring-orbit.md)
7. [Streaming signatures without gaps](proofs/successor.md).
8. [A complete checker and certificate existence for every input](proofs/pair-check.md).

The sign test concerns this particular action, with antisymmetry on the
left and symmetry on the right. For other valences or local symmetry
groups, use the [port network interface](networks.md).
