# Replay of typed tensor products

**Given** a context listing spaces with pair counts and optional metric
signs, kinds with graded commutation rules and signed slot pullbacks,
a list of names, and a product in written order. Use the zero-based
indices of [the tensor format](../tensor.md). The coefficient signs are
formal bits, with true meaning minus. The order is lexicographic on
the flattened labels within a fixed frame.

**Claim.** [`Tensor.check_verified`](../../lean/Canon/TensorCheck.lean)
and [its consequences for written products](../../lean/Canon/TensorSemantics.lean)
say that any accepted answer has a well-typed input and decoded output,
has the checked frame, and gives the least reachable word and **all**
its attainable signs. It includes a verified transporter of the laid-out input, full
stabiliser generators, and exact group, stabiliser and orbit orders.
For two accepted products with the same declarations, including the
pair counts, `Verified.written_iff` decides transport with either prescribed
sign by a sequence of moves on the original factor lists. A zero retains
its structural key. The elementary dummy moves are metric flips and
exchanges of adjacent pairs of the same type.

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

## Written moves and the decoded product

**⟨1⟩6.** Define [written derivations](../../lean/Canon/TensorWritten.lean)
by slot pullbacks anywhere in the list, adjacent equal commuting
exchanges, strict sort paths and their reverses, whole-product dummy
substitutions, and concatenation with XOR of the signs. Each derivation
preserves validity.

* **⟨2⟩1.** Two adjacent factors may interchange unless both are ordered.
  For different keys use a strict swap in one direction or the other.
  Equal keys under this condition force the same commuting kind, so
  the equal-kind rule applies. A common prefix lifts the swap to any
  position (`Written.interchange`). Conversely a strict swap has at
  least one commuting factor. A reordering merely permutes the factors
  and their flattened labels.
* **⟨2⟩2.** A declared slot table is a permutation of the positions of
  that factor, by step 1. Reading all positions of its label list gives
  the original list. Thus reading in table order permutes those labels.
  The equality of the type lists after pulling follows by indexing the
  factor type check at each table entry and using the move type check.
  This proves both typedness and usage for a slot operation.
* **⟨2⟩3.** A [dummy operation](../../lean/Canon/TensorNames.lean) swaps
  consecutive blocks of equal width, one for a flip and two for a pair
  exchange. Their combined interval has constant type. It follows
  by inspecting the four intervals of the swap that it is involutive,
  preserves type, fixes the named prefix and preserves the dummy suffix.
  Hence it permutes the filtered range of required labels. The filtered
  input labels are permuted into this same range. Combine with steps 1–2
  and induct over the derivation to obtain `Written.valid`. QED.

**⟨1⟩7.** [The path correspondence](../../lean/Canon/TensorSemantics.lean)
holds with either prescribed sign (`written_iff`).

* **⟨2⟩1.** A [local placement](../../lean/Canon/TensorIntervals.lean)
  advances the position offset by the rank of each preceding factor
  and the occurrence label by one. Induction on the list shows that the
  resulting slot and exchange rules are exactly the first two parts of
  the frame generator list. Induction on the list of pairs supplies the
  analogous result for metric flips and pair exchanges (`dummy_iff`).
* **⟨2⟩2.** In a slot interval subtract the prefix length, look up the
  pullback, and add the prefix length again. All source indices lie in
  the factor by step 6. Outside the interval the index is unchanged.
  An exchange of two equal-rank intervals adds that rank in the first
  and subtracts it in the second. Its hidden transposition fixes every
  actual label by the factor type check and the length of the type
  table. Dummy substitutions act pointwise on the flattened word.
  Consequently each direct rule is a written move in that frame,
  with the same sign, and conversely (`step_written`, `LocalMove.step`,
  `Dummy.step`).
* **⟨2⟩3.** Now allow [arbitrary written order](../../lean/Canon/TensorNormal.lean).
  Inserting two unequal keys in either order gives the same sorted
  sequence, by comparing the keys with the head of the tail and
  inducting. Thus strict swaps and their reverses leave the layout
  unchanged. Step 2 gives the change of parity. Inserting a modified
  factor places it at the same position since its key is unchanged.
  Inserting two adjacent equal keys places them together. Inserting
  an earlier factor into both lists preserves either local operation
  since it cannot land between those equal keys. Hence a local operation
  remains one local operation after layout (`LocalMove.layout_move`).
  Dummy moves commute with insertion since they preserve all keys.
  Neither kind of operation changes the orientation of the list.
* **⟨2⟩4.** By steps 2–3 each written move therefore gives a frame path
  with the two layout parities included. Concatenation cancels the
  common intermediate parity. Conversely enter the layout by step 2
  of the main proof. Lift every frame transition by substep 2 into
  a written operation. Step 6 guarantees validity at each intermediate
  factor list. The final kind sequence and word identify the target
  layout uniquely, since equal kinds impose equal ranks and one can
  split off equal first intervals successively (`flat_injective`).
  Undo the target layout. The remaining bit is the prescribed one.
  Combining with step 5 proves `Verified.written_iff` for two accepted
  proofs and `Verified.cancel_iff` for one. QED.

**⟨1⟩8.** Decode an answer by taking a prefix of each specified rank,
then continuing with the suffix and the remaining kinds. Rank zero
consumes one kind and no labels.

* **⟨2⟩1.** Every answer admits at least one sign. Lift the corresponding
  path as in step 7. The resulting valid factor list has the stated
  kinds and word. The decoder recovers it by induction on the list,
  using the validated rank at each step (`split_flat`). In particular
  no hidden label can occur in the image (`Verified.visible`).
* **⟨2⟩2.** The kinds impose sortedness by step 2. Hence the decoded
  product is its own layout with no extra parity. Steps 5 and 7 give
  exactly its attainable signs, and the image is no greater than the
  laid-out word of any written derivative (`Verified.product`,
  `Verified.least`). QED.

The Lean proofs use adjacent exchanges within each type's consecutive
pair run. The elementary argument that these generate arbitrary
same-type pair permutations is in [the model](tensor-model.md).
The text decoder and printer, Rust search and any separate fast path
are outside these theorems. No assertion about multi-term or dimension
identities follows. The dense checker can refuse inputs above its entry
bound. Failure to produce evidence proves nothing about the monomial.

## Reproduction

Run `make tensor-check`. To extract the decoded product from a checked
proof, run the following commands. The first reports the signs and orders.
The second writes a reusable `tensor-v1` document without a coefficient.
A zero still produces its structural representative.

```sh
lean/.lake/build/bin/canon-tensor-check input.tensor proof.coset
lean/.lake/build/bin/canon-tensor-check --canonical input.tensor proof.coset
```

The [independent oracle](../../tests/tensor_replay.py)
enumerates written products with occurrence identities, including every
legal ordering and arbitrary whole-pair transpositions. It retains the
moves reaching the frame and compares their full signed permutation
group, least word, signs, stabiliser and decoded factors with the computed result.

For the product of two identical even vectors contracted with one
antisymmetric rank-two tensor through a symmetric metric, slot and
vector exchanges give four choices. Dummy flips and pair renaming give
eight more independently. Of the 32 moves, two fix the word. The
nonidentity fixer swaps the tensor slots, exchanges the vectors and
renames the pairs, so the result is zero. Changing the submitted zero
to plus must fail. A different test moves an odd commuting scalar
past an odd ordered one. The underlying action and proof can be reused,
but the checker must reverse the reported sign.
