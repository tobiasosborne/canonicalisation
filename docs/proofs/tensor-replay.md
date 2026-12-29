# Replay of typed tensor products

**Given** a context listing spaces with pair counts and optional metric
signs, kinds with graded commutation rules and signed slot pullbacks,
a list of names, and a product in written order. Use the zero-based
indices of [the tensor format](../tensor.md). The coefficient signs are
formal bits, with true meaning minus. The order is lexicographic on
the flattened labels within a fixed frame.

**Claim.** [`Tensor.check_verified`](../../lean/Canon/TensorCheck.lean)
says that any accepted answer is well typed at input, has the checked
frame, and gives the least reachable word and **all** its attainable
signs. It includes a verified transporter of the laid-out input, full
stabiliser generators, and exact group, stabiliser and orbit orders.
For two accepted products with the same declarations, including the
pair counts, [`Verified.transport_iff`](../../lean/Canon/TensorCheck.lean)
decides transport with either prescribed sign. A zero retains its
structural key. Here transport means the direct rules of step 3 between
the two graded layouts. Step 6 explains their interpretation on written
products and the formalisation boundary.

## Validation and layout

**⟨1⟩1.** The [input checks](../../lean/Canon/TensorData.lean) decide
the stated typing and multiplicity conditions.

* **⟨2⟩1.** Compare each slot permutation with the range of its rank by
  sorting, then compare its list of retrieved types with the declared
  types wrapped in `some`. For each factor compare the types looked up
  by its labels with that same slot type list. An out-of-bounds lookup
  yields `none`, so equality checks both arity and every lookup.
* **⟨2⟩2.** Filter out fixed names. The remaining input list must
  be a permutation of the filtered range of the alphabet. Sorting
  decides permutation by uniqueness of the sorted representative.
  The range has no duplicates, hence every required name occurs once
  (`Valid.once`). Every pair contributes two required labels. The
  preliminary bound on this number follows from equality of lengths
  and prevents expansion of impossible counts.
* **⟨2⟩3.** Combine these equivalences with the explicit bounds on
  type and kind references to obtain `validate_iff`. QED.

**⟨1⟩2.** [Graded layout](../../lean/Canon/TensorLayout.lean) is a
stable sort by key, zero for ordered factors and one plus the kind
index otherwise. Its sign is the parity of the strictly inverted
pairs of odd factors.

* **⟨2⟩1.** A strict inversion can be swapped, since the larger key
  belongs to a commuting kind. No such swap changes the subsequence
  of any one key. This proves both the ordered sequence invariant and
  stability within each commuting kind by induction on the swap path.
* **⟨2⟩2.** Inserting the head into the sorted tail crosses exactly the
  factors of smaller key. The parity of the odd crossings depends only
  on the multiset in the tail. The sorted tail has that multiset by
  the permutation property. Induction constructs a signed path
  (`layout_path`) and proves sortedness.
* **⟨2⟩3.** One strict swap changes inversion parity by its crossing
  bit. Prepending a factor preserves this equality by invariance of
  the count in the tail. Compose by XOR. Thus every strict sorting
  path has this sign (`SortPath.parity`), since a sorted layout has
  no inversions (`normalized`). QED.

## Action and transport

**⟨1⟩3.** Fix the context and the laid-out list of kinds as frame.
[`Frame.rules`](../../lean/Canon/TensorAction.lean) lists four families.

1. Choose one declared move at one occurrence. Pull slots within its
   interval and toggle by the declared bit.
2. Exchange adjacent equal commuting occurrences. Swap both intervals
   and their hidden occurrence labels. Toggle by the common grade.
3. Exchange two ends of a dummy pair where the metric permits it.
   Toggle by that metric bit.
4. Exchange consecutive pairs of one type as whole two-element blocks.

The first two use position pullbacks and the last two push labels.
Every occurrence has a separate hidden label, including empty factors.
It is never an input index. Thus an empty-interval exchange remains
visible as a permutation. Three identical commuting scalars generate
six distinct occurrence permutations even on the empty word.

**⟨1⟩4.** On accepted evidence the dense tables and these interval
rules have exactly the same reachable signed words.

* **⟨2⟩1.** The [coset checker](coset-replay.md) validates all tables
  and the initial word. At a valid state each source is an existing
  position and each retrieved label indexes the label table. Evaluating
  the two maps over ranges therefore agrees pointwise with the direct
  rule (`Rule.compile_step`). The fallback index is never used.
* **⟨2⟩2.** A compiled step preserves validity. In either direction
  match each step with the corresponding member of the mapped list.
  Induct on reachability, using the compiled path to justify validity
  at every intermediate state (`action_iff`).
* **⟨2⟩3.** A constant sign twist commutes with every step and is its
  own inverse. Twisting by the layout parity identifies the positive
  action root with the written term's start (`reaches_iff`). QED.

**⟨1⟩5.** Apply `CompactCoset.check_verified` to the action derived in
step 3. Step 4 preserves the minimum and twists exactly its attainable
bits. Group orders and transporters refer to the unmodified action.

* **⟨2⟩1.** If the second layout is reached, reroot the verified orbit
  there. Uniqueness forces the same minimum and the relative sign,
  including the two layout parities. The frame is unchanged.
* **⟨2⟩2.** Conversely equality of frames gives the same generators.
  Equal minima imply some signed path by `Verified.same_image_iff` of
  the original orbit semantics. Existence of an orbit certificate here
  is a proof device. The executable never enumerates this orbit.
* **⟨2⟩3.** If the first sign is nonzero, the displayed sign relation
  fixes the path bit from step 2 uniquely. At zero, `Verified.both_iff`
  gives both choices. Taking the two terms equal gives precisely the
  odd-loop criterion (`Tensor.Verified.zero_iff`). QED.

**⟨1⟩6.** The identification with arbitrary sequences of written
interchanges is the paper argument in [the model](tensor-model.md).
In brief, track occurrences during a written derivation. A step at
one occurrence becomes a step in its layout interval. Relabellings
commute with layout. A legal adjacent exchange of unequal keys gives
the same stable layout and changes its parity by the crossing bit.
A legal equal-key exchange swaps neighbours in one commuting run.
Conversely all four rules can be performed in layout order, using the
paths from step 2 to enter and leave. Arbitrary permutations of a run
or of the pairs of a type are generated by adjacent exchanges. QED.

Lean proves steps 1–5 for the explicit frame rules. Step 6, the text
decoder, the Rust search and any separate fast path are outside those
theorems. No assertion about multi-term or dimension identities follows.
The dense checker can refuse inputs above its entry bound. Failure to
produce evidence proves nothing about the monomial.

## Reproduction

Run `make tensor-check`. The [independent oracle](../../tests/tensor_replay.py)
enumerates written products with occurrence identities, including every
legal ordering and arbitrary whole-pair transpositions. It retains the
moves reaching the frame and compares their full signed permutation
group, least word, signs and stabiliser with the computed result.

For the product of two identical even vectors contracted with one
antisymmetric rank-two tensor through a symmetric metric, slot and
vector exchanges give four choices. Dummy flips and pair renaming give
eight more independently. Of the 32 moves, two fix the word. The
nonidentity fixer swaps the tensor slots, exchanges the vectors and
renames the pairs, so the result is zero. Changing the submitted zero
to plus must fail. A different test moves an odd commuting scalar
past an odd ordered one. The underlying action and proof can be reused,
but the checker must reverse the reported sign.
