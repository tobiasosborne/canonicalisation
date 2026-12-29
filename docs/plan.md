# Canonicalisation by finite group actions

This is the finite group layer of the [compiler vision](vision.md).
The numbered gates below describe the algorithms and their proof
obligations. The [handoff](handoff.md) sets the order of work.

The target is to enumerate diagrams once up to symmetry, assemble larger diagrams from those results, and recover the exact sign and symmetry factor of every term. The same engine should reduce tensor monomials with thousands of interchangeable factors. Its general interface must accept a group given by generators and a checked action.

Gate 0 is the executable reference. Gates 1–6 describe the intended design and acceptance criteria. Parts of several gates are implemented, including the twenty-port classification in gate 6. The [handoff](handoff.md) records the current boundaries and the [proof index](proofs/README.md) lists the checked theorems. Names and benchmarks below are targets unless the index records a result.

## From individual algorithms to a calculation

The long-term goal is automatic selection and discovery of reductions.
Start from the observable, the allowed changes of presentation and the
evidence the caller wants. For example, a count may admit a generating
function. Listing classes needs a way to construct representatives.
Reusing a class inside a larger diagram also needs its boundary action.

A proposed strategy may combine several gates. Recognise two sides of
unordered pairs and use gate 6 directly. For a more general gluing, try
the boundary double cosets of gate 5. If a proposed split loses a
symmetry coupling the two sides, use the whole action from gate 2.
Check the hypotheses of each choice and show how the certificates
compose. A heuristic can suggest a shortcut. Its correctness needs an
argument that also covers ties, cancellations and missing branches.

The [paired example](paired.md) already illustrates the benefit of a
specialised route. Inferring a strategy from a physical specification
and proving the resulting calculation correct remain research goals.

## Contract and proof discipline

Fix a finite group $G$, a right action on objects, an injective ordered encoding and a sign character $\chi$ with values in $\{+1,-1\}$. Return the least orbit member $c$, a generator word $t$ taking $x$ to $c$, generators and order of the full input stabiliser $G_x$, and a certificate. Products act in written order, $(x^g)^h=x^{gh}$. Preserve the orbit criterion already proved for words (`Verified.same_image_iff`).

Work over the rationals. A fixer $h$ with $\chi(h)=-1$ forces the term to equal its negative. Return zero with this witness. Otherwise return $\chi(t)$. All transports form $G_x t=tG_c$. Thus the sign is unique in this case. Preserve the group data even for zero terms.

Treat every Rust engine as untrusted. Rust chooses algorithms, layouts and heuristics. Executable Lean 4 independently decodes the problem and certificate, verifies the witnesses and computes the accepted answer. Bind every check to the caller's problem, including the ordering and sign convention. Reject malformed data. Report resource exhaustion as inconclusive. The soundness theorem concerns accepted answers. Any claim about Rust itself requires a separate correspondence proof.

For **every consequential result and algorithm**, ship a Lamport-style structured proof with numbered steps, assumptions, goals and explicit dependencies, paired with a named Lean theorem. Link each step to its lemma or prior result. Cover termination, invariants, soundness and completeness as applicable. Require kernel-checked proofs without placeholders, executable positive tests and a failing certificate mutation before closing each gate. The names below identify the main obligations, with subsidiary lemmas required throughout.

## 0. Establish the exact oracle

Start with signed words $x\in[m]^n$. A generator pulls back positions and pushes labels forward by $y[i]=q[x[p[i]]]$, XORing its parity into the accumulated bit. Rust runs BFS from $(x,0)$, deduplicating **word and bit**. Emit one parent index and generator index per discovery after the root.

The Lean checker makes three checks against the original input.

1. Validate dimensions, alphabet and permutations (`validInput_iff`). Replay each child from an earlier parent, rejecting bad indices and duplicates. Induction gives a path to every listed state (`OrbitTree.reachable`).
2. Check that every generator successor of every listed state occurs in the list. Induct on path length for coverage (`checkOrbit_exact`).
3. Verify the claimed lexicographic minimum and exactly which bits occur there (`checkAnswer_iff`). Check a transport path for each such bit (`checkPaths_iff`).

Lean proves bounded FIFO traversal (`search_exact`, `search_none_iff`), acceptance (`verify_iff`), existence (`verify_exists`) and agreement (`verify_agree`). Test the exact capacity and one state below it, empty words, no generators, noncommuting moves, repeated labels and an odd identity. Reject a forward parent and a missing closure successor. Keep BFS as the differential oracle for small instances.

## 1. Compute stabilisers and orders

Represent finite groups faithfully on auxiliary points. Allow arbitrary checked actions on the objects, including actions with a kernel. Retain the sign bit in the group representation when the same permutation occurs with opposite signs. Require action laws and character laws for each adapter. Generalise the proved inverse-path and odd-fixer results (`Verified.returnPath`, `Verified.zero_iff`) to this interface.

Choose one transport $t_v$ per unsigned orbit member with $t_x=1$. For each edge $v\overset{s}{\longrightarrow}u$, emit $t_v s t_u^{-1}$. Prove these generate $G_x$ by telescoping along a fixing word (`schreier_generates`). Build a base and strong generating set. Verify words in the original generators for every strong generator and transversal, input generator membership, sifting of every Schreier generator down the chain, and a trivial final subgroup (`chain_exact`). Multiply orbit lengths for order. Compare generators by mutual membership against exhaustive small groups, including invisible kernels and diagonal subgroups.

## 2. Replace enumeration with certified search

Start at the whole group. Search cosets $Ha$ of possible transports. Keep a witnessed incumbent. Rust may reorder branches, cache refinements or run subtrees concurrently. Lean checks a proof tree with four operations.

* Split at a moved base point $b$. Certified orbit representatives $r$ partition the node into $H_b r a$ (`split_covers`).
* Bound every possible output from below. For words, compute the orbits of incidence pairs $(j,x[j])$ under $(p^{-1},q)$ in $H$, then apply $a$. Take the least attainable label independently at each position. Prune by this bound only when it strictly exceeds the incumbent (`bound_valid`).
* Map a whole branch onto an earlier covered branch by left multiplication with a witnessed input fixer. Check coset equality and retain the fixer, including its sign (`reuse_covers`).
* Evaluate a singleton or prove the residual subgroup fixes the input. Record the transport and residual generators for a minimum leaf.

Prove `cosetSearch_exact` by induction over coverage. Every minimising transport reduces to a product of retained fixers followed by a recorded transport. Together with residual generators and differences $u t^{-1}$ for recorded minima $u$ relative to a chosen minimum $t$, these generate the entire stabiliser. Test tied minima, a hidden odd fixer, a cyclic reuse reference and a false lower bound. Require agreement with 0 and 1 on representative, sign and subgroup.

## 3. Exploit tensor and diagram structure

Compile tensor products to typed slots, local slot symmetries, interchangeable factors and dummy contractions. Pin each free index and rename dummies only within compatible types. Encode Feynman diagrams with vertex colours, distinct half-edges, incidence and an internal pairing. Pin external legs individually. Keep loop flips and parallel-edge exchanges. Prove the encodings preserve and reflect equivalence, sign and automorphisms (`tensor_action_exact`, `diagram_action_exact`). Check $A_{ij}v^iv^j=0$ for antisymmetric $A$, survival of $A_{ij}B^{ij}$ for two distinct antisymmetric factors, and two parallel lines between externally distinguished vertices with weight $1/2$.

Split colour cells by sorted multisets of typed neighbour colours until stable. Use a work queue of changed cells and undo logs for backtracking. Individualise inside unresolved cells. Prove equivariance (`refine_equivariant`) and justify each discarded branch by gate 2.

For ordered layers, reuse the [successive stabiliser theorem](proofs/composition.md). Minimise the first layer, move the second with the same transport, then minimise the second under the residual group. Split independent components, reuse canonical forms via witnessed isomorphisms and sort compatible encodings. For $r$ identical components with group $K$, lift internal generators and adjacent exchanges to obtain $K\wr S_r$. Prove independence, full exchange symmetry, sign and compatibility with the chosen global order (`components_exact`). Fall back to coset search for coupled actions. Regress on repeated disconnected bubbles and a subgroup allowing only simultaneous exchanges.

## 4. Generate one representative per orbit

Grow partial pairings one legal edge at a time. Generate one extension per parent stabiliser orbit. Certify the orbit partition of legal choices and give a rejection witness for each discarded child. Canonicalise the child, select the first admissible deletion in canonical coordinates and pull its full automorphism orbit back. Accept exactly when the new edge belongs to it. Require equivariant inverse growth and deletion, a decreasing rank and complete roots. Prove independence of transport, existence and uniqueness by induction (`canonical_parent_exact`). Keep partial objects with odd symmetry. Extension may break it. Test this case and compare every small output with exhaustive generation followed by deduplication.

## 5. Glue through boundary actions

For two distinguished pieces let their automorphism groups induce images $A,B$ on compatible ports with kernels $K_L,K_R$. Compute images with lifted generator words and kernels by stabilising ports pointwise. Enumerate compatible bijections $f$ under $f\mapsto a^{-1} f b$ (apply $a^{-1}$ first) using gate 4. For a second route, identify port sets by a fixed compatible bijection and traverse $A\backslash S/B$ in the group $S$ of type-preserving permutations. Split by successive port images and certify coverage under left and right translations. Prove both routes enumerate the same classes (`gluing_orbits`).

The stabiliser preserving the marked cut and sides consists of pairs of lifts satisfying $a f=f b$. For each generator $b$ of $B\cap f^{-1} A f$, pair a right lift of $b$ with a left lift of $f b f^{-1}$. Include both kernels. Prove that these generate the marked stabiliser of order $|K_L|\,|K_R|\,|B\cap f^{-1} A f|$ (`marked_stabiliser_exact`). Evaluate signs on lifts and kernels. An odd kernel element already cancels the marked term.

Forget the cut and canonicalise again under the full allowed action. Merge equivalent outputs and recompute automorphisms, including side exchanges and moves of the cut (`forget_cut_exact`). For scalar diagrams with factorial-normalised interactions and pinned external legs use $1/|\mathrm{Aut}|$ for the unmarked symmetry weight.

Separately accumulate labelled contributions $\sum_f w(f)\chi(t_f)$ per surviving canonical output. Compress this sum by orbit sizes only for constant signed contributions, or prove a character sum formula (`signed_sum_exact`). Compare with explicit labelled sums on small gluings with nontrivial kernels and several inequivalent cuts.

## 6. Classify twenty-port wirings

Wire ten unordered pairs on each side by a bijection of twenty ports. Each boundary group is $S_2\wr S_{10}$. Keep the sides distinct. Require **42 unsigned double cosets, 7 survivors with antisymmetry inside every left pair, and 1 connected class**, which survives. Exchanging whole pairs carries positive sign. Count survivors before summing labelled contributions.

Prove `paired_blocks_exact` before accepting these counts.

1. Contract pairs to vertices. Alternating cycles with $k$ vertices per side, including a double edge for $k=1$, classify components. Their sizes partition ten. A single part gives the connected case.
2. Colour-preserving rotations are even on edges, a reflection swaps $k$ edge pairs, and equal-component exchanges are even. The left character equals edge parity. Thus surviving partitions have only even parts and halve to partitions of five. Verify both partition counts in Lean.
3. Check each stabiliser order $\prod_k(2k)^{m_k}m_k!$ for cycle multiplicities $m_k$. Divide $(2^{10}10!)^2$ by each order and require the sum to equal $20!$ without enumerating the wirings.

## Independent linear reduction after 3

Map every term of a finite relation family to its signed orbit basis. Reduce sparse rows over the rationals. Check spans in both directions and reduced row echelon form for a fixed column order (`linear_normal_form`). Prove coverage separately for each relation generator. Start with a cyclic Bianchi identity and verify invariance under row order and dummy renaming.

## Measure from gate 0

Publish seeded families, pinned versions, hardware, flags and raw samples. Sweep repeated factors, dummy density, connectedness, parallel lines and near-symmetric cases that resist refinement. Compare BFS on small inputs, Butler–Portugal implementations on tensors, nauty or Traces on equivalent graph encodings, and GAP on group and double coset operations. Validate orbit equivalence when canonical orders differ. Match requested outputs and report missing capabilities.

Track median and 95th percentile latency, peak memory, search nodes, certificate bytes and independent Lean checking time. Report end-to-end results alongside engine time, including timeouts. Target the fastest applicable baseline on each structured family. Advance optimisations only with reproducible gains and unchanged checked answers. Measure proof size per search node and time spent on subgroup intersections. If either dominates, compare shared proof subtrees and direct unmarked search on the same inputs.
