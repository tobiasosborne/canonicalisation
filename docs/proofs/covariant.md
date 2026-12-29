# From marked curvature identities to a checked basis

A number in a table cannot tell us whether we commuted derivatives
with the correct sign. Here the producer supplies the **contractions
and the marked positions** of the equations. Lean expands each mark,
transports the resulting terms, compares the sparse rows with the
supplied system, and checks its quotient. It can also read a query
in raw tensor indices and check a single witness without solving
the system.

The formal and geometric conclusions have different assumptions. The comparison is exact in the
formal presentation on words defined below. It is sound for every
interpretation satisfying the stated tensor laws. A separating
assignment for the formal presentation need not be a metric.
A separately checked evaluation matrix gives a converse on a class
of metrics when the evaluations are known to come from that class.

## Try a commutator

Run from the root, with the Lean toolchain on the path.

```sh
cargo build --release --locked --example invar_replay --bin canon-linear
(cd lean && lake build canon-invar-check canon-linear-check)
dir=target/commutator
check=lean/.lake/build/bin/canon-invar-check
query=examples/covariant.queries
target/release/examples/invar_replay 0,2 "$dir" --four
"$check" "$dir/sources" "$dir/equations" "$dir/proof"
"$check" reduce "$dir/sources" "$dir/equations" "$dir/proof" "$query"
```

The [query file](../../examples/covariant.queries) contains two
expressions. Contract $R_{0102}$ with $R_{1334}$ differentiated
first in slot $2$, then in slot $4$. Subtract the result with those
derivatives exchanged. The digits name dummy indices. In the first expression add four curvature terms, one for
each slot of $1334$. For example, the first is the product of factors
$0102$, $5334$, $2415$. In the second expression omit all four.

In the exported ordering there are 27 columns, including cubic
curvatures and products. Transport gives
$-e_4-e_5+e_{17}-e_{18}$ and $e_{17}-e_{18}$, respectively. Their
normal forms are $0$ and $e_4+e_5$. Dropping a curvature correction
therefore changes the answer.

```sh
"$check" project "$dir/sources" "$query" > "$dir/vectors"
target/release/canon-linear compare "$dir/equations" "$dir/vectors" > "$dir/answers"
"$check" check-answer "$dir/sources" "$dir/equations" "$query" "$dir/answers"
```

This prints `verified 1 equal 1 different`. The first witness cites
equation 15 once. The second is a sparse assignment on eleven columns.
Its value on the truncated expression is one. The final command
regenerates all the equations and checks the witnesses directly.
`project` alone only transports terms to the supplied columns.

## The claim

**H1.** A word is a list of factors, each a list of names. The first
four entries of a factor are the covariant slots of $R$. Subsequent
entries are covariant derivatives in order from innermost to
outermost. Scalar terms have all their names paired. We consider
ordinary contractions without a volume tensor.

**H2.** A formal model $f$ is a rational-valued assignment $f:\mathrm{Word}\to\mathbb Q$. It respects
renaming by maps injective on the occurring names, permutation of
whole factors, skew in the first pair and exchange of the two pairs.
It kills each supplied expanded identity. The value of a list of
weighted words is the sum with multiplicities. See `Symmetric` in
[Words](../../lean/Canon/Covariant/Words.lean) and `Formal` in
[Replay](../../lean/Canon/Covariant/Replay.lean).

**H3.** A problem $p$ consists of column words and lists of marked
sources. `verify p proof` returns tables ending at $T$. Queries
$x,y$ project successfully to sparse rows $r,s$.

**Theorem 1** (`query_iff`, `coordinates`).
The following statements are equivalent.

1. Every formal model of $p$ assigns the same value to $x$ and $y$.
2. $r-s$ is in the rational span of the regenerated equations.
3. The normal forms of $r$ and $s$ at $T$ are identical lists.

Every assignment on the free column words is attained in a formal
model. For every stage prefix `verified` supplies an exact table
for the corresponding prefix of regenerated equations. Equality and
normalised separating witnesses can also be checked independently
of these tables.

### Signed transport in both directions

⟨1⟩1. **Every returned transport is sound.** A state records the placed
prefix, the unplaced multiset as a list, and a sign bit. Pick a remaining
factor, move it next and try each of the eight turns of its two pairs.
The derivative slots stay in place. Each move follows from H2, including
the second skew obtained by conjugation. Replacing each dummy name by
the absolute position of its first occurrence is injective on the names
present. Hence, if `canonical w` returns $(k,q)$ with $q=\pm1$,
$f(w)=q f(k)$. A zero requires paths of opposite sign to the very same
renamed key. Then $f(w)=-f(w)$, so $f(w)=0$ over the rationals. This
is `transport`. This direction alone would allow an incomplete search.

⟨1⟩2. **Every tied completion has the same key.** The next code
is the factor length followed by the first-occurrence positions after
appending that factor. Select all choices of globally least code.
`retain_iff` proves this for the actual fold and filter.
Appending names cannot change earlier first occurrences.
Thus equal renamed prefixes and equal new codes give equal longer
renamed prefixes. Each move removes exactly one factor. Induction
to the empty remainder gives `common` in
[Search](../../lean/Canon/Covariant/Search.lean).

⟨1⟩3. **Changing the input by an allowed move transfers all terminal signs.**
For a move of sign $b$, relate the two searches by simulations in both
directions. Every possible next step must have a matching step of the
same code. If a matching step were pruned, a smaller step in its search
would transfer back to a smaller one in the original search. Hence the
retained lists still cover one another. At termination require equal
keys and signs differing by $b$.

- ⟨2⟩1. A permutation of remaining factors allows the same choice on
  both sides. Erasing matching occurrences leaves a permutation.
- ⟨2⟩2. For a local turn, distinguish one occurrence among the unplaced
  factors. Until it is chosen, match all other choices unchanged.
  When it is chosen, match the same placed factor, adjusting the sign
  by $b$. The eight turns are closed under the two generators by the
  explicit `skew` and `pairs` proofs. With repeated equal factors,
  choose the distinguished occurrence first whenever its value is
  selected. The outstanding occurrence cannot survive to the empty
  remainder. See [Turns](../../lean/Canon/Covariant/Turns.lean).
- ⟨2⟩3. For a renaming, match the renamed occurrence and turn.
  Injectivity is inherited on the needed names and leaves each
  first-occurrence index unchanged. In reverse it suffices to
  choose a preimage on the finite set of occurring names. This is
  [Dummies](../../lean/Canon/Covariant/Dummies.lean).

⟨1⟩4. **An arbitrary key assignment $h$ extends to words.** Define
`readback` to be $q h(k)$ when transport returns $(k,q)$ and zero
on failure. By ⟨1⟩2 the value depends only on the common key and on
whether the signs agree. By ⟨1⟩3 the sets of signs match up to the
sign of the move. Empty searches correspond as well. This gives
`Simulation.equivariant` and `symmetric`. In particular it excludes
a missed sign cancellation for any registered nonzero word. See
[Simulation](../../lean/Canon/Covariant/Simulation.lean).

### Passing between columns and words

⟨1⟩1. **Record the orientation of every column.** Registering column
$i$ with transport $(k,a)$ stores $(i,a)$ at key $k$. Reject zero
weights and previously occupied keys. Every earlier binding is
preserved by `keeps`. If the word being read transports to $(k,q)$,
its sparse term has coefficient $q/a$ at $i$. A zero transport can
be dropped even if its key is absent. A missing nonzero key fails.

⟨1⟩2. **A formal model restricts to a solution.** Put the model's
actual evaluations of the column words in the assignment. The two
signed transport equalities in ⟨1⟩1 give the right evaluation for
each word. Induct over each expression, using the sparse merge
theorem. Every regenerated row comes from an actual marked source,
so H2 implies `formal_model`.

⟨1⟩3. **A solution extends to a formal model.** Given a solution $g$,
assign $h(k)=g(i)/a$ at each recorded key and zero at unused keys.
Use `readback`. It obeys all signed moves. Evaluating any successfully
projected term gives exactly its column evaluation by the same ratio
$q/a$. Each supplied mark gave an equation, so every marked identity
vanishes on this extension. The two directions of membership for
the successful list traversal matter here. A one-way implication
could silently skip sources. See `realizes`, `extend_model` and
`formal_iff` in [Completeness](../../lean/Canon/Covariant/Completeness.lean).

⟨1⟩4. **QED for Theorem 1.** Apply the
[linear acceptance theorem](linear.md) to ⟨1⟩2–3. Each registered
column evaluates to $a\,g(i)/a=g(i)$. An arbitrary assignment on
the free columns extends first by the checked table and then by
⟨1⟩3. This proves independence for raw words. For an individual
comparison an input-row combination gives equality by ⟨1⟩2. A
normalised separating assignment gives a formal model with
difference one by ⟨1⟩3. See `column`, `coordinates`, `equal` and
`different` in [Coordinates](../../lean/Canon/Covariant/Coordinates.lean).
The theorem `answers` in [Protocol](../../lean/Canon/Covariant/Protocol.lean)
combines individual witnesses with the actual traversal of a query batch.
Each accepted answer applies to the expression at its position.

## Why the marks express curvature identities

**H4.** For a marked tensor law assume an interpretation `Calculus`
with additive differentiation, the two Bianchi laws, the Ricci
commutator and the product rule for a pair with an internal contracted
index. Assume that closing the terms against the other factors and
contracting their slots gives an additive readout (`Closing`).
For a dimension mark require the four-dimensional assignment sum
`Four`. An interpretation satisfies H2's signed moves as well.

**Theorem 2** (`generated`, `query`). Every such interpretation
satisfies the regenerated equations. Equality decided by Theorem 1
therefore holds in every such interpretation.

⟨1⟩1. **Cyclic and differential marks.** On $abcd$ sum that word
and its two cycles in $bcd$. On $abcde$ cycle $cde$ or $abe$,
according to the selected pair. Apply the remaining derivative
slots in order. `Law.iterate` justifies this operation by induction.
The printed sequence $abcde$ means $R_{abcd}$ differentiated in
slot $e$.

⟨1⟩2. **Commutation with the complete remainder.** Put $w$ equal
to the four curvature slots and the $j$ derivatives inside a marked
adjacent pair $c,d$. The adopted convention is

$$
 T_{w\,;cd} - T_{w\,;dc}
 + \sum_{i=0}^{|w|-1} T_{w[i\gets z]}\, R_{cd\,w_i z}=0.
$$

Here $z$ is contracted using the metric. The notation $T$ includes
the inner derivatives. The sum uses **slot positions**, including
derivative slots and repeated names. The internal contraction is
represented by a bound symbol and materialised with a name larger
than any occurring name in the whole source (`unused`).

For $h$ outer derivatives, each product has $2^h$ ordered Leibniz
terms. The next derivative is appended either to the old tensor
or to the new curvature. Splitting integer masks into even and odd
and recursing proves `outer_masks` up to permutation, with
multiplicity. Thus `tail_length` gives $(4+j)2^h$ terms before
collection. `commutator` follows by differentiating the primitive
law. In particular a third derivative can place one derivative on
either factor. For the case $\{0,1,3\}$ the new case is
$\{0,0,1,1\}$, with the same metric derivative order ten.
See [Jets](../../lean/Canon/Covariant/Jets.lean).

⟨1⟩3. **Closing preserves the identity.** `Law.sound` proves the
two lists have equal sums by induction on tensor laws. The derivative
step distributes over each list and uses Leibniz for pairs. Apply
the additive readout to both sums. This gives `jets_ok` and `close_ok`
for the actual expansion.

⟨1⟩4. **Four dimensions.** The two sets of five marks specify the two
ends of five contractions. Connect them by each permutation, weighted
by its parity. Splitting off the image of zero proves the list has
$5!=120$ distinct permutations. In each summand of the assignment
sum from H4, five slots take only four values. A transposition of two
equal values pairs the terms with opposite parity. Apply
[the antisymmetriser theorem](antisymmetriser.md) to obtain
`alternate_ok`. See [Identities](../../lean/Canon/Covariant/Identities.lean).

⟨1⟩5. **QED** by ⟨1⟩1–4, the definition of `Interprets` and
Theorem 1. The proof assumes the primitive tensor laws, and makes
no claim about constructing a Levi-Civita connection from a metric.
The converse of Theorem 1 concerns formal models only.

## Certifying a geometric lower bound

A sample can do more than refute one guessed identity. Use the actual
free columns to choose a square matrix of evaluations. A successful
full-rank test gives a result for **all** expressions that project to
the dictionary, conditional on the supplied geometric evaluations.
This route requires no count of irreducibles.

```sh
dir=target/sampled
target/release/examples/invar_replay 0,1,3 "$dir" --metrics
lean/.lake/build/bin/canon-invar-check \
  "$dir/sources" "$dir/equations" "$dir/proof" "$dir/samples"
```

The last line reports the sample rank and modulus. In this example
the matrix has 152 rows and columns. `--metrics` includes the same
stages as `--four` and additionally evaluates the free words on
polynomial metric jets at the origin. The [native evaluator](../../src/invar/geometry.rs)
uses four variables, the identity as the constant term of the metric,
and pseudorandom integral coefficients through degree two more than
the largest derivative order. It retains residues modulo $2^{61}-1$.
This calculation is separate from finding relations.

**H5.** Let $A$ be a class of assignments satisfying H2, for example
interpretations as in H4. For each supplied sample row $v$, assume
that some $f\in A$ attains those values on the listed free words
modulo $m$. Precisely, there is an integer $d$ invertible modulo
$m$ such that $z_i=d f(w_i)$ is integral for every free word and
$z_i\equiv d v_i\bmod m$. These are `Evaluates` and the hypothesis
`samples` of `sample_separator`. The native metric formulas involve
only dyadic denominators, whose common denominator is invertible
for odd $m$. The semantics of that evaluator are outside Lean's
proof. A bare matrix with invented entries would not establish H5.

**Theorem 3** (`geometric_iff`, `sample_separator`).
Assume H1–3, H5 and acceptance of the supplied matrix by `Samples.test`.
Equality of the two normal forms is equivalent to equality on all
of $A$. In case of inequality at least one of the supplied sample
rows has an interpretation in $A$ separating the expressions.

⟨1⟩1. By H5 multiply each $z$ by the chosen inverse of $d$ modulo
$m$. This gives an integral vector congruent to $v$ and a common
rational multiple of the corresponding evaluations. It suffices
to work with these scaled vectors (`explains`).

⟨1⟩2. Suppose a rational coefficient vector $c$ is orthogonal to
all these scaled vectors. Eliminate the residue rows in the given
order, using the same sparse modular operations as the linear
checker. Maintain at each stored row an integral lift perpendicular
to $c$. Addition and integer multiples preserve this invariant, so
the operations need no knowledge of the chosen lifts. Check the
leading one and all earlier zeros after every elimination. A failed
pivot proposal gives no certificate. On acceptance there are as
many triangular rows as coordinates. Apply
`Quartic.Ordinary.triangular_free` to the **transpose** of their
integral lifts. It follows that $c=0$ over the rationals. This is
[Samples.independent](../../lean/Canon/Linear/Samples.lean).

⟨1⟩3. Put $c$ equal to the difference of the two lists of
coefficients of the normal forms on the free columns. On any formal
model the query values equal the sums of these coefficients times
the free word values, by the table's fixed point property and
`expansions`. If the queries agree on $A$, ⟨1⟩2 applies.
They therefore agree on every formal model. Apply Theorem 1.
The converse uses $A$ contained in the formal models.

⟨1⟩4. **QED.** The same proof applies to the subclass consisting of
interpretations accounting for at least one of the supplied rows.
Taking the contrapositive gives the last assertion. See
[Geometry](../../lean/Canon/Covariant/Geometry.lean).
A modular residue of a query can vanish merely because its numerator
contains $m$. The conclusion here is about the rational lifts and
does not rely on testing individual query residues.

The optional file begins with `evaluations-v1`, the modulus and
the dimension $d$. Next come `columns` and exactly the $d$ free
indices in increasing order. For $j=0,\ldots,d-1$, a `sample`
record contains seed $100+j$ and $d$ nonnegative residues below
the modulus. The checker recomputes the basis from the equations
and compares the column list before testing rank. The Python test
also recomputes rank by dense elimination with row swaps and checks
rejections including a repeated row with a different seed.

## Full replay and scope

The [paper's Table 1](https://arxiv.org/pdf/0802.1274#page=8)
separates all signed canonical forms from those remaining after
removing products. Its later columns count connected survivors.
In the comparison below the product counts are recovered separately
from the actual free columns. Dimension identities may mix both
kinds. The split uses the producer's fixed column order.

| Case and type | Slot symmetries | Cyclic | Differential Bianchi | Commute | Four dimensions |
|---|---:|---:|---:|---:|---:|
| $\{0,1,3\}$ connected | 3099 | 1387 | 442 | 53 | 42 |
| $\{0,1,3\}$ products | 138 | 95 | 32 | 5 | 5 |
| $\{0,0,1,1\}$ connected | 1749 | 564 | 194 | 194 | 76 |
| $\{0,0,1,1\}$ products | 173 | 90 | 35 | 35 | 29 |
| Whole system | 5159 | 2136 | 703 | 287 | 152 |

The 3237 initial forms of the first case include 138 products.
The paper has a further stage involving products of duals. In
particular its 74 for the connected second case belongs to that
stage. This replay stops at the four-dimensional column.

```sh
python3 tests/invar_replay.py target/release/examples/invar_replay \
  lean/.lake/build/bin/canon-invar-check --full
```

The [test](../../tests/invar_replay.py) recovers connected components
by joining factors sharing a name, without using the producer's
classification. It reads the pivot sets from Lean at every prefix.
The full run checks 5,159 columns and 13,728 rows in four stages.
Smaller runs include the six-term query above, two more
commutators, and all three truncations. The test changes the order
and orientation of factors, renames dummies, splits coefficients
and separately mutates marks, equations, answers and proof data.

The checker establishes exactness relative to the **listed** columns
and sources. It neither enumerates all possible sources nor proves
the external character formula for when to stop adding dimension
rows. Regeneration catches a missing term in a supplied identity.
Omitting a whole source consistently from the statement, equations
and certificate changes the problem. A proof of generating
completeness or an independent lower bound on geometric models is
needed to go beyond this statement. Theorem 3 gives the second
route precisely for the class supplying the evaluations.
Text decoding, printing and
execution of the compiled programs are outside the typed Lean proof.

### Using the CLI or library

The native export uses short human-readable names. Ask separately for
the marked input to Lean using the same options.

```sh
cargo build --release --locked --bin canon-invar
dir=target/native-commutator
target/release/canon-invar export 0,2 "$dir" --dimension 4
target/release/canon-invar marked 0,2 --dimension 4 > "$dir/marked"
"$check" "$dir/marked" "$dir/system" "$dir/proof"
```

The replay example and `canon-invar marked` use the same
[`Hierarchy::write_marked`](../../src/invar/marked.rs). The example writes
all three inputs in one pass. It uses `sources` for the marked format
and `equations` for the linear system. The native `export` command uses
`sources` for its own human-readable list and `system` for the equations.
Use different output directories when keeping both.

### Wire format

The [exporter](../../examples/invar_replay.rs) writes `sources`,
`equations` and `proof` separately. Without an option it uses
connected nondual contractions and the first three equation stages.
`--products` includes products. `--four` includes products and a
fourth stage. Both derivative orders and commutator tails are kept.
The last two files use the [linear formats](../linear.md).

The [source parser](../../lean/Canon/Covariant/Protocol.lean) reads
ASCII whitespace separated tokens. `word` stands for a factor count,
then for each factor a slot count followed by that many names. Factor
indices and positions of derivative pairs start at zero. Use one to
eight factors with at least four slots each and at most 32 slots in
total. Ordinary names lie in $0,\ldots,15$ and occur twice when used.
On a dimension source names 14 and 15 each occur five times instead.

```text
covariant-v1 <columns> <stages>
column <word>
...
stage <count>
cyclic <factor> <word>
...
stage <count>
bianchi <factor> <pair> <word>
...
stage <count>
commute <factor> <position> <word>
...
stage <count>
dimension 4 <marked word>
...
```

Pair 1 means the first curvature pair, pair 0 the second. The last
stage is optional. A query file begins with `covariant-queries-v1`
and a query count. Each `query` gives its term count, then pairs of
a nonzero rational coefficient and an ordinary word. Zero terms in
the resulting vector disappear. The output of `project` or `reduce`
uses `linear-vectors-v1`. The command `check-answer` reads
`linear-answer-v1` and needs the source and equation files only,
besides the queries and answers.
