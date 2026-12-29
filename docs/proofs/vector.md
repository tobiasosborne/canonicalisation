# A flat million-index family with a signed transporter

**Given** one commuting rank-one kind of grade $g$ with no slot
generators, one index type with $d$ dummy pairs, no named indices,
and $2d$ occurrences. Every end must appear exactly once. A metric,
when present, has reversal bit $e$. Use the type and label order of
[tensor replay](tensor-replay.md). Here a bit of one means minus.

**Claim.** [`VectorContraction.check_verified`](../../lean/Canon/VectorCheck.lean)
certifies the range as least word, the input array itself as a forward
occurrence transporter, all transport fibres and their possible signs,
and the orders of the group and the stabiliser. Acceptance is equivalent
to displaying a bijection with the claimed data (`check_iff`). This
requires linear work in the number of array entries with fixed-width
indices. No decimal expansion of any factorial is required.

## Action, transport and signs

**⟨1⟩1.** Put $N=2d$. The written product is a bijection $w$ from
occurrences to labels, both numbered from zero. The identity word
is the range. Let $B$ be the group of dummy moves. Without a metric
these permute pairs with their ends held in order. With a metric they
can also reverse either end ordering independently.

* **⟨2⟩1.** The encoding $(i,b)↦2i+b$ has inverse quotient and remainder
  by two. By [`Wiring.boundaryBij`](../../lean/Canon/Wiring.lean), a
  permutation commuting with the mate map is specified uniquely by a
  pair permutation and one reversal bit per source pair. Setting every
  bit to zero restricts to the metric-free case.
* **⟨2⟩2.** Consequently $|B|=d!$ without a metric and $|B|=2^d d!$
  with one. Occurrence permutations are independent and unrestricted.
  They remain distinguishable for repeated identities of the kind.
  The total order is $N!|B|$. See [`label_order` and
  `orders`](../../lean/Canon/VectorContraction.lean). QED.

**⟨1⟩2.** Under occurrence pushforward $p$ and end pushforward $u$
the word becomes $u∘w∘p^{-1}$. Therefore a target word $v$ forces
$p=v^{-1}∘u∘w$, and that choice works. Projection to $u$ is a
bijection of the fibre with $B$ (`act_iff`, `transports`). In
particular, the stabiliser has order $|B|$. With $u=v=1$ the
transporter is $p=w$. Every reachable word is a permutation of the
range, which is lexicographically least by successively taking its
smallest unused element (`minimum`). QED.

**⟨1⟩3.** Write $P$ for inversion parity. The bit of the transport
specified in step 2 is

$$
g(P(w)⊕P(v)) ⊕ (g⊕e)P(u).
$$

* **⟨2⟩1.** Parity is multiplicative in signs and invariant under
  inversion. A relabelling of pairs has even parity, and $P(u)$
  is exactly the XOR of its flips by `parity_ends`. With no metric,
  set $e=0$ and all flips are forbidden.
* **⟨2⟩2.** The sign bit is $gP(p)⊕eP(u)$. Substitute the forced
  $p$ and use step 1. This gives
  [`lift_bit`](../../lean/Canon/VectorSign.lean).
* **⟨2⟩3.** The identity has no flips. If $d>0$ and a metric is
  present then a single reversal exists. Both signs therefore occur
  precisely when those conditions hold and $g≠e$. Otherwise there is
  a unique sign, including for the empty product. Set $v=1$ for the
  canonical coefficient and $v=w$ for the odd-loop criterion
  (`signs`, `minimum_signs`, `zero_iff`). QED.

**⟨1⟩4.** In the tensor presentation, adjacent exchanges generate all
permutations by inserting successive entries at their prescribed
positions. Apply this once to the occurrences and once to whole pairs.
Independent allowed reversals complete the label group by step 1. For
the stabiliser use $v=w$ in step 2. Conjugation by $w$ preserves
composition, so lifting the adjacent pair exchanges and individual
flips generates the entire stabiliser. Each lifted generator moves
at most four labels and four occurrences. These arguments identify
the specialised action with the written rules. The Lean contract
quantifies over the full groups in step 1 directly. The generator
iterator in [Rust](../../src/vector.rs) is tested independently. QED.

## Linear validation

**⟨1⟩5.** [`ArrayParity.check`](../../lean/Canon/ArrayParity.lean)
validates an array and computes its parity without a sorted copy.

* **⟨2⟩1.** At cursor $i$, read $j=a[i]$ and reject out-of-range
  values. If $i=j$, advance. Otherwise swap entries $i,j$, toggle the
  bit and repeat at $i$. Stop on reaching the end or after $2N$
  steps. Accept only if the remaining array equals the range.
* **⟨2⟩2.** A transposition of distinct entries has odd parity.
  Reorder the enumeration to put those two points first using
  `edgeParity_perm`. All inversions with the tail contribute equally
  before and after the transposition. Only their mutual inversion
  changes (`parity_switch`).
* **⟨2⟩3.** Induct backwards from the identity array. An advance
  changes nothing. Undoing one swap is the same transposition,
  composing bijections and toggling parity by step 2. Thus acceptance
  implies a permutation and the claimed parity (`check_sound`).
* **⟨2⟩4.** Conversely for a permutation every entry below the cursor
  stays fixed. A nontrivial swap fixes $j$, previously unfixed by
  injectivity, and disturbs no fixed point. Each swap can be charged
  to a new fixed point and each advance to one cursor position. With
  $2N$ credits the cursor reaches the end. The formal invariant counts
  a duplicate-free list of already charged fixed points, erased at
  runtime (`check_complete`). QED.

**⟨1⟩6.** Check the length, apply both directions of step 5 and recompute
the claim in steps 1–3. This proves `check_iff` and `check_verified`.
Rust independently counts permutation cycles. A cycle of length $k$
is a product of $k-1$ transpositions by moving each successive point
through one fixed pivot. Thus its parity is $k-1$ modulo two. Since
$N$ is even, the total parity is the parity of the number of cycles.
The Rust implementation, decoder and command-line rendering remain
outside the kernel proof. QED.

## Wire format and checks

Use a flat `tensor-v1` file of the given shape. For example, an odd
vector with antisymmetric metric and one four-cycle has input

```text
tensor-v1 types 1 - 2
kinds 1 commuting - 1 0 0
names 0 factors 4
0 1
0 2
0 3
0 0
```

The claim is `vector-v1 2 - -` followed by a newline. Fields after the
header are the number of pairs, input permutation parity as a sign,
and canonical coefficient in `+ - 0`. The stabiliser has order 8,
the group order 192 and the canonical range length 4. A changed
metric to plus makes the same product zero. Reusing the old claim
must fail. The evidence asserts facts about the supplied problem.
It contains no hash or copy of the input and can be reused on other
problems for which the same facts hold.

```sh
cargo run --locked --release --bin canon-vector -- input.tensor > proof.vector
(cd lean && lake build canon-vector-check)
lean/.lake/build/bin/canon-vector-check input.tensor proof.vector
make vector-check
cargo test --locked --test vector
```

[`vector_replay.py`](../../tests/vector_replay.py) compares all words
up to two pairs in all six theories with dense coset replay, plus
malformed inputs and altered claims. [The three-pair test](../../tests/vector.rs)
compares all explicit lifts with the generated subgroup and checks
both permutations and signs with independent inversion counts.
See [the measurements](../measurements/vector-replay.md) for reproduction
on one million flat slots.
