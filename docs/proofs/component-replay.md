# Replay of a component decomposition

**Given** a caller-supplied flat `network-v1` problem with typed slots,
port mates, individually numbered legs, occurrence and end marks and
a signed set of allowed moves. The boundary is pinned or free.
A separate `components-v1` file proposes representatives, their coset
proofs, slot words and a placement of each connected component.
Occurrence identity is retained for distinct kinds. An exchangeable
kind can be even or odd. The sign of a product is one XOR bit.

**Claim.** An accepted [solution](../../lean/Canon/ComponentCheck.lean)
partitions the original factors into their exact connected components,
recovers the intrinsic class by signed moves, checks the multiplicities
of the named classes and determines both the total signed symmetry
order and the pointwise boundary kernel order as symbolic products.
The sign classification is vanishing if the kernel contains an odd
element, alternating if only the total group contains one, and trivial
otherwise. The identifications of the two product models with the
geometric groups are stated separately in step 6.

## From the flat input to exact connected parts

**⟨1⟩1.** The [reader](../../lean/Canon/ComponentProtocol.lean) checks
the duality involution, every slot permutation and type, kind lookup,
mark index, internal mate in both directions and the permutation of
leg labels. Marks omitted from the sparse lists are zero. A slot table
entry is computed by a word of declared moves and their inverses,
with a bit for each generator. Inversion uses the source index of
each image in the forward table. The image and sign after an accepted
word are derivable by induction on its length
([`eval_derives`](../../lean/Canon/ComponentData.lean)).
The resulting permutation and type constraints are checked again.

**⟨1⟩2.** A checked [placement](../../lean/Canon/ComponentMatch.lean)
assigns occurrences of the prescribed kinds, ordered by kind and
frame. At each occurrence invert the submitted slot word to read
the actual flat ports in representative order.

* **⟨2⟩1.** The local and global arrays of owners are computed by
  repeating each occurrence index by its arity. Check that the owner
  of every placed port is the placement of its local owner
  (`Member.ownership_square`). Every global factor occurs exactly
  once among the placements, and likewise every global port. These
  two independent permutation checks include nullary factors.
* **⟨2⟩2.** For every local mate pair the placed ports are mates
  (`Member.linked`). Every local open end maps to an actual leg
  (`Member.open_port`). Together these give closure of the placed
  ports under internal mates (`Member.closed_ports`).
* **⟨2⟩3.** A flood from local factor zero follows the edges derived
  from mates. Its visited set contains only reachable factors by
  induction on the rounds. The class must be nonempty and every factor
  reached (`connected_paths`). A single nullary factor passes.
  Each such path lifts to the flat network by steps 1 and 2
  (`Member.lift_edge`, `Member.spans`).
* **⟨2⟩4.** Conversely take a wire leaving a factor in the placement.
  Its port belongs to some placement by port coverage. The ownership
  check puts its factor there, so uniqueness of the factor partition
  forces that same placement. By step 2 its mate stays there. Thus the
  factor set is closed under the caller's adjacency. The lifted paths
  and this closure give exactly the reachability class of its root in
  the original flat network. See
  [`Solution.connected`](../../lean/Canon/ComponentConnectivity.lean).
  QED.

## Class verification and grouping

**⟨1⟩3.** For a representative with $E$ ports reconstruct its
[action](../../lean/Canon/ComponentAction.lean). If marked, append
a second block of $E$ positions carrying end ranks. For a port
pushforward $p$ use its inverse as the position pullback on both
blocks and $p$ as label pushforward on the mate alphabet. Keep the
leg and rank labels fixed. A hidden label per occurrence carries
the occurrence permutation. This records exchanges even without ports.

* **⟨2⟩1.** For the full group use one leg colour on a free boundary.
  The permitted moves preserve port types. A move carrying the open
  set to itself therefore determines exactly one type-preserving
  permutation of the legs. On a pinned boundary the local ranks
  instead distinguish all leg names.
* **⟨2⟩2.** For the kernel give each free leg its own label. A move
  fixes this new word exactly when its induced leg permutation is
  the identity and it fixes the old word. A pinned or closed problem
  already has this property. In those cases reuse the full proof.
* **⟨2⟩3.** Replay each required [coset proof](coset-replay.md).
  No representative is required to be globally minimal. For two
  classes with the same frame the generators coincide. The equality
  of their verified minima is equivalent to a signed transport
  (`Class.key_iff`). Requiring distinct keys therefore precludes
  splitting an orbit between two records (`Solution.separate`).
  Signs remain separate from this structural key. QED.

**⟨1⟩4.** Restore actual names before grouping.

* **⟨2⟩1.** Within a kind, the frame is specified by the identity of
  a distinct occurrence, or zero otherwise, and the actual mark.
  Equal names require equal frames. Strict increases require new
  frames. Compare actual pinned leg names and end marks by increasing
  rank. Require compact ranks and a second block exactly when some
  actual end mark is nonzero.
* **⟨2⟩2.** These conditions force one name list and one frame pattern.
  Omitting a zero mark block is essential. If two encodings of all-zero
  marks were admitted, two identical components could be assigned
  different keys by adding a constant second block to just one. All
  individual coset certificates could still be valid.
* **⟨2⟩3.** Use the class index followed by frame names, pinned names
  and marks. Within a class the length of every field is fixed.
  Group equal keys, preserving order of first appearance. A hash map
  proposes the groups. Require positive counts, strict increase of
  the sorted proposed keys, and equal sorted multisets after expanding
  their multiplicities. Strict increase implies distinctness by
  transitivity. The multiset check and distinctness determine each
  multiplicity exactly ([`Grouping.count`](../../lean/Canon/ComponentPartition.lean)).
  Also reject any unused class. QED.

## Shared signs, kernels and representation boundary

**⟨1⟩5.** Let $u_i$ and $k_i$ be the unsigned orders for the two
class actions. Let $m_i$ denote multiplicity of the named class.
Let $D$ be 2 if any local stabiliser contains a bare negative identity,
and 1 otherwise. For the two products the orders are

$$
D\prod_i u_i^{m_i}m_i!
\qquad\text{and}\qquad
D\prod_i k_i^{m_i}\prod_{i\,\mathrm{closed}}m_i!.
$$

* **⟨2⟩1.** Sift the bare sign through the certified fixer chain.
  It fixes every word. Divide the signed order by two precisely when
  that sign is present. The [shared-sign theorem](power.md) proves
  the unsigned size and the flag recording ambiguity.
* **⟨2⟩2.** Repeated factors with exchange use a wreath product with
  the parity of the odd occurrences as exchange character. With no
  exchange take the ordinary product of the copies. Existence of an
  odd element is the OR of the local tests for nonempty factors and
  the odd exchange tests for multiplicity at least two. This follows
  by embedding one witness, or by observing that all component bits
  are otherwise zero.
* **⟨2⟩3.** Multiply unsigned orders. A bare sign anywhere suffices to
  toggle the one total sign at any visible element. Without one,
  sign is determined by the visible tuple. Hence use a single factor
  $D$ for each product. See
  [`Exact.product`, `Exact.copies`](../../lean/Canon/ComponentProduct.lean)
  and [`combine_verified`](../../lean/Canon/ComponentReplay.lean).
* **⟨2⟩4.** In the kernel, a whole-component exchange is permitted
  exactly for closed components. Exchanging any two open components
  moves their disjoint nonempty sets of legs. The two odd tests in
  step 2 thus distinguish an odd kernel element from an alternating
  open piece. The formal statements are `Solution.exact`,
  `Solution.vanishes` and `Solution.alternating`. QED.

**⟨1⟩6.** Interpret these products on the original network.

* **⟨2⟩1.** A move preserving all mates maps paths to paths. Its
  inverse has the same property. By step 2 it permutes connected
  components. Using the fixed placements on the source and target,
  restriction gives a local isomorphism preserving frame names, marks
  and any pinned legs. By steps 3–4 exactly the named copies of the
  same class can be exchanged.
* **⟨2⟩2.** Conversely choose any such permutation and arbitrary
  representative symmetries. Transport them through the placements.
  Source and destination components each partition the factors and
  ports. No internal mate leaves a component. Thus the union is
  bijective and respects every incidence. The leg move is forced by
  step 3. Every local slot move is legal, and adjacent exchanges of
  equal-frame occurrences generate the whole frame permutation group.
* **⟨2⟩3.** On conjugating through the placements the two placement
  signs for each copy occur once each and cancel globally. An exchange
  contributes one transposition per occurrence of the representative,
  hence the exchange bit in step 5. Restriction and union are inverse
  on visible data. Local choices differing only by bare signs with
  even total parity give the same signed move, exactly the quotient
  counted in step 5. QED.

The executable Lean contract contains the typed checks, exact connectivity,
coset replay, key separation, checked multiplicities, and signed product
orders and odd tests. Step 6 identifies the concrete representation with
the intended network semantics on paper. This note does not claim an
end-to-end Lean proof of that identification, byte decoding, Rust search
or rendering. A mark is part of the problem. Forgetting it may create
new automorphisms. Dense representative certificates can exceed search
or size limits, in which case there is no checked claim.

## Reproduction

```sh
cargo build --locked --example components
(cd lean && lake build canon-components-check)
target/debug/examples/components input.network 100000 > proof.components
lean/.lake/build/bin/canon-components-check input.network proof.components
make components-check
```

[The independent reader](../../tests/components_replay.py) checks the
exported format and enumerates small flat groups. [Direct replay
tests](../../tests/component_check.py) cover substitutions of mates,
duplicate and missing occurrences, forged mark blocks with valid coset
proofs, a disconnected representative, invalid local moves and many
individually pinned components sharing just one proof. In the two-copy
odd example, each component consists of one open slot. The exchange
is negative and swaps the two legs. The full order is two, the kernel
order one and the result alternating. Marking one end removes that
exchange and leaves the trivial group.
