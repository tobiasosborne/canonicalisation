# A million defects, four bytes each

Line up a million ends of the cut from the [toric-code guide](fusion.md). An
$e$ that circles one of these defects comes back as $m$. The defects can be
exchanged, fused and measured. Their joint state lives in a space of dimension
$2^{499999}$ for each total charge.

```sh
cargo run --release --locked --example defect
```

```text
1000000 defects have a fusion space of dimension 2^499999
One state is stored in 4000000 bytes

After 4000000 exchanges and 1000000 measurements
  these outcomes had probability 2^-999998
  the total charge is still 1
Fuse neighbours 2j and 2j+1 in this state
  one by one, the outcomes have probability 2^-499103
  897 cycles of partners give 2^-499103 at once
```

Every probability is exact, and the program never stores an amplitude.

[Rust API](../src/defect.rs) · [Example](../examples/defect.rs) ·
[Proofs](proofs/defect.md) · [The defects themselves](proofs/crossed.md)

## One partner and one sign

Two defects of the same species fuse to the vacuum or to a fermion,
$\sigma\times\sigma=1+\psi$. A pair made from the vacuum has a definite answer.
Exchange one of its members with a neighbour from another pair. The answers
are not lost. They now belong to defects that are further apart.

```text
 0   1   2   3        0   1   2   3
 └─1─┘   └─1─┘   →    └───ψ───┘   │
                          └───1───┘
```

Here defects 1 and 2 were exchanged once, for positive chirality. Defect 0 and
defect 2 now fuse to $\psi$ with certainty. Neighbours 0 and 1 give either
answer with probability one half.

So a state is a list of partners with a sign for each pair. This list is exact
for every state reached from pairs by two kinds of steps.

- **Exchange two neighbours.** Two list entries swap, and one sign flips.
- **Measure two defects at any distance.** If they were partners the answer is
  certain. Otherwise it is a fair coin, and their former partners become
  partners of each other.

Both take constant time. [Claim C](proofs/defect.md#c-signed-matchings) proves
the rules. The signs come from the actual $F$ and $R$ tables of the crossed
theory, for both species and all eight sign choices.

```rust
use canonicalisation::crossed::models::Signs;
use canonicalisation::defect::{Channel, Crossing, DefectError, DefectState, Dyadic, Exchange, Species};

let exchange = Exchange::new(Signs::default(), Species::Plus);
let mut state = DefectState::vacuum(exchange, 2)?;
state.cross(Crossing::positive(1))?;
assert_eq!(state.channel(0, 2)?, Some(Channel::Fermion));
assert_eq!(state.channel(1, 3)?, Some(Channel::Vacuum));
assert_eq!(state.channel(0, 1)?, None);

// Select the vacuum for defects 0 and 1. This succeeds half the time.
assert_eq!(state.project(0, 1, Channel::Vacuum)?, Dyadic::HALF);
assert_eq!(state.channel(2, 3)?, Some(Channel::Vacuum));
// The other answer is now impossible, and an error leaves the state alone.
assert!(state.project(0, 1, Channel::Fermion).is_err());
# Ok::<(), DefectError>(())
```

`measure` takes a closure for the coin, so you decide where randomness comes
from. For defects that are not neighbours, the channel depends on how they are
brought together. The library moves the right one leftwards by a
[fixed path](proofs/defect.md#b-majorana-operators). Passing one defect
in between on its other side exchanges the two answers.

## Compare two states

Draw the partners of both states on the same defects. The lines close up into
cycles. With $m$ pairs and $c$ cycles, the squared overlap is $2^{c-m}$, or zero
if the signs around some cycle disagree.

`overlap` returns this number. For orthogonal states it also returns a reason,
namely a set of defects whose joint charge is certain in both states and
different. Call `parity` on that set to check it.

`segment` gives the total charge of a run of neighbours, and `total` that of the
whole line. No exchange or measurement of two defects changes the total.

## A trillion exchanges

`Braid` holds the exchanges without a state. It composes, inverts and
raises to powers. The cost of a power does not depend on the exponent.

Move the last of a million defects past all others to the front. Do this a
million times and every defect is back in place after 999,999,000,000 exchanges.
The library confirms that this full twist multiplies every state of one total
charge by the same phase. After $10^{30}$ full twists and one more
exchange, `difference` finds nothing but that exchange.

```rust
use canonicalisation::crossed::models::Signs;
use canonicalisation::defect::{Braid, Channel, Crossing, DefectError, Exchange, Species};

let exchange = Exchange::new(Signs::default(), Species::Minus);
let count = 1000;
let turn = Braid::from_crossings(exchange, count, (0..count - 1).rev().map(Crossing::positive))?;
let twist = turn.power(count as i128);
let nothing = Braid::identity(exchange, count)?;
assert_eq!(twist.difference(&nothing, Channel::Vacuum)?, None);
assert!(turn.difference(&nothing, Channel::Vacuum)?.is_some());
# Ok::<(), DefectError>(())
```

`difference` decides equality **up to a phase**. For defects, the symmetry gauge
rescales $R$, so the overall phase of an exchange is a convention. `scalar`
gives the part of the phase that follows from the $R$ table. A sign
[remains open](proofs/defect.md#e3-what-is-known-about-the-phase).

## Exchange without moving

Take an auxiliary pair. Measure one member with defect $i$, then with defect $j$,
and then the auxiliary pair itself. If the last answer equals its original
channel, defects $i$ and $j$ have been exchanged and the pair is free again.
The first two outcomes say in which direction. The example does this for
defects 125000 and 875000. [Claim G](proofs/defect.md#g-exchange-by-measurement)
gives the rule.

## Traces

`Recorder` performs the same operations and writes them down. A trace is
plain text that another program can check.

```sh
cargo build --locked --example defect
target/debug/examples/defect --trace 8 > target/small.trace
target/debug/examples/defect --check < target/small.trace
python3 tests/defect_oracle.py - < target/small.trace
make lean
lean/.lake/build/bin/canon-defect-check < target/small.trace
```

Run `make defect-check MILLION=1` for the calibration, damaged traces,
small independent calculations and the full million-defect replay.

The format is a sequence of tokens. All numbers are decimal and count from zero.

```text
defect-v1 N kappa s_e s_psi species K
b[0] ... b[N/2-1]
... K operation rows in total
final H
... N/2 pair rows in total
```

- The four signs are `+` or `-`. The bit `b[j]` is the initial channel of defects
  $2j$ and $2j+1$, with `0` for the vacuum and `1` for the fermion.
- `+ i` exchanges defects $i$ and $i+1$ by the $R$ move. `- i` is the inverse.
- `m i j c h` projects defects $i<j$ onto channel `c`. The probability is $2^{-h}$
  and `h` is `0` or `1`.
- `H` is the sum of all `h`. The probability of the whole trace is $2^{-H}$.
- A pair row `i j c` has $i<j$. The rows have increasing `i` and contain every
  defect once.

Numbers consist of ASCII digits. Tokens are separated by space, tab, line feed,
form feed or carriage return. Unknown versions, comments and trailing tokens are
rejected. The reader allocates no more than the text justifies.

`Trace::verify` replays the operations in a different organisation. It keeps
all exchanges in one braid and moves every measurement back to the start.
[Claim H](proofs/defect.md#h-traces) states what acceptance means.

The [Lean checker](proofs/defect-replay.md) updates the matching directly.
It checks the probability of each selection, the total exponent and every
final edge. For a comparison with Rust on the million-defect trace, run

```sh
python3 tests/defect_replay.py --million
```

In a separate proof Lean shows that a full twist of all one million strands
acts by a single scalar on each total-charge sector, including arbitrary
superpositions. This leaves the value of the scalar open.

`--trace N SEED` writes other examples. `SEED` modulo 16 selects the theory. A trace
of a million defects has 812,513 operations and takes about 20 MB. The
[Python oracle](../tests/defect_oracle.py) checks small traces against exact
amplitudes on fusion trees:

```sh
python3 tests/defect_oracle.py target/debug/examples/defect
```

## What is not covered

- Mixed lines of $\sigma^+$ and $\sigma^-$, and mobile $e$ or $m$ particles.
- Projections onto the joint charge of four or more defects. Such a
  measurement can produce a state without partners. `parity` and `segment` give
  its exact probabilities.
- Superpositions, gates outside the braid group, noise and lattice models.
- The phase of a state vector.

For an odd number of defects, add one at the right end and leave it alone.

Any table with Ising defects or anyons in the standard gauge can supply the
exchange through `Exchange::from_data`. The constructor names the first entry
that does not fit.
