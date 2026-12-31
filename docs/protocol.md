# Signed words and orbit certificates

The caller supplies the action separately from the proof. A solver may
choose any discovery order or transport paths that pass verification.
The formats below specify **version 1**. There are no conventions about
tensor variance, graph colours or fermions hidden in the reader.

## Actions

A word $x$ has $n$ positions and labels in $[0,m)$. A generator consists
of a sign bit $e$, a permutation $p$ of the positions, and a permutation
$q$ of the labels. On the signed state $(x,b)$ it acts by

$$
y[i]=q[x[p[i]]],\qquad b'=b\mathbin{\oplus}e.
$$

Positions are read backwards through $p$ and labels are mapped forwards
through $q$. A path `i j` applies generator `i` first. The initial bit is
zero. Paths with different parity are distinct even if their permutations
agree. Thus a negative identity is legal and certifies cancellation.

The token layout of an `.action` file is

```text
action-v1 n m k
x[0] ... x[n-1]
sign p[0] ... p[n-1] q[0] ... q[m-1]
... k generator rows in total
```

Every generator sign is `+` or `-`. A permutation must contain each
member of its domain exactly once. An empty word is valid, including for
$m=0$. With no generators the only reachable state is the positive root.

## Certificates

The claim contains the lexicographically least **unsigned** word and the
set of signs with which it is reached. The orbit size counts **signed**
states. It is determined by the discovery edges.

```text
orbit-v1 E
parent generator
... E discovery rows in total
result sign w[0] ... w[n-1]
word L generator[0] ... generator[L-1]
opposite K generator[0] ... generator[K-1]
```

- State 0 is implicit. Row $i$ starting at zero discovers state $i+1$.
  The parent index must be smaller than $i+1$. Every generator index
  must be less than $k$. The checker computes each state itself.
- States must be distinct and closed under every generator. Thus there
  are exactly $E+1$ signed states.
- `+` and `-` require exactly the indicated parity at the minimum.
  `word` must reach that signed state. Omit the `opposite` row.
- `0` requires both parities at the minimum. The primary `word` reaches
  it positively and the mandatory `opposite` path reaches it negatively.
  A path of length zero is allowed.

The [common answer](answer.md#exchange-a-claim-as-text) has its own text
form, `answer-v1`. It carries the representative, one transport, the
stabiliser generators and the order. `canon-answer-check` replays it
against the caller's action file.

## Worked example

[negative.action](../examples/negative.action) describes a single
antisymmetric slot swap. The label permutation is the identity.

```text
action-v1 2 2 1
1 0
- 1 0 0 1
```

The second signed state has the smaller word. Its only outgoing edge leads
back to the positive root, so the two states exhaust the orbit.

```text
orbit-v1 1
0 0
result - 0 1
word 1 0
```

Replacing the result with `result + 1 0` and `word 0` gives a reachable
claim. Verification still fails because the second state is smaller.

## Encoding and failure

All indices are zero-based. Numeric tokens consist of one or more ASCII
decimal digits, including possible leading zeros. Use space, line feed,
carriage return, tab or form feed between tokens. Line breaks shown here
are for readability. Empty rows carry no information. Comments, unknown
version tags and trailing tokens are rejected. Use counts and values
representable by `usize` on the target Rust machine for interoperability.
The Lean reader uses arbitrary-precision naturals.

The solver accepts a separate budget on the number of distinct signed
states, including the root. Hitting a full table is fine until a new
state is needed. A capacity failure has no mathematical answer. Both
producers exit unsuccessfully without emitting a partial certificate for
bad input or capacity failure. The checker returns success only on
acceptance. Always check exit status before using an output file.

The checker reads both files into memory. For untrusted workloads,
bound input size, run time and memory separately. A short proof can still
describe costly states, and the discovery budget applies only to solving.
See [what the verifier proves](proofs/answer.md).
