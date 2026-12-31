# Gluing two quartic pieces and reading the result

**Namespace** [`Canon.Glued`](../../lean/Canon/Glued.lean). See the
[walkthrough](../glued.md) for a hand-checkable file and the
[Wick proof](wick.md) for assemblies with several possible cuts.

## A. The object and the acceptance claim

**Assume** two ordered lists of quartets and a complete joining of the
free slots. Within a side, slot numbers start at zero and the local
length denotes a free slot. Rank free slots in increasing order. The
joining $f$ sends a left rank to a right rank. Empty sides, loops and
disconnected matchings are allowed. The file protocol limits the total
degree $n$ to twelve. In the typed model the cut $C$ can be any set of
vertices. In a file it is the prefix of length equal to the left degree.

The closed object $M$ is a fixed-point-free involution on $4n$ slots.
Move $g$ sends each vertex to another vertex and permutes its four
slots. A pushforward $g:M\to N$ satisfies $N(g s)=g(M s)$ for every
slot $s$. Write $hg$ for `h.mul g`, applying $g$ first. The right actions
`moves` and `Descent.group` reverse this product once. In particular
the sign of a local permutation uses its **source** vertex.

**Claim** If `Protocol.replay input certificate = .ok c`, the two complete
parses give `c.supplied` and `c.answer`. The claimed word equals the
assembly of the supplied rows and is the unique matching with their
split. `Verified` holds with the same matching, cut and transport for all
the conclusions below. We assume no correctness property of the producer.

**⟨1⟩1. Reconstruct the input.**
[`Protocol.assemble`](../../lean/Canon/Glued/Protocol.lean) reads an
internal mate directly, adding $4|C|$ on the right. At a left leg of
rank $i$ it uses right slot number $R[f(i)]$ plus that offset. At a
right leg of rank $j$ it uses $L[f^{-1}(j)]$. Here $L,R$ are the
increasing lists of local free slot numbers. Replay compares the
resulting word with a range-checked, involutive, fixed-point-free
`mates` row. It also checks `split M C` against all three supplied rows.

> **⟨2⟩1.** If two matchings have that split they have the same internal
> mates, hence the same ordered lists of free slots. The joining fixes
> every remaining left mate. Involutivity fixes the remaining right mates.
> See [`split_inj`](../../lean/Canon/Glued/Input.lean).
>
> **⟨2⟩2.** Thus no fallback in an array lookup can authorise a bad
> matching. The split check requires the actual free sentinels, a
> bijection of the two leg sets (`partners`), and the right order of
> its ranks. `close_split` recovers the matching by taking the two
> internal wirings and the bridge. Relabelling all three commutes
> with this operation by `carry_close`.

**⟨1⟩2. Verify each group.** A [frame](../../lean/Canon/Glued/Frame.lean)
consists of an involutive wiring, vertex colours and pinned slots. A
free endpoint of a partial wiring is a fixed point. Check each supplied
move against the wiring, colours and pins (`Frame.accepts_iff`).

> **⟨2⟩1.** For a vertex base point, every possible image under a fixer
> of the preceding points extends to a permutation respecting colours
> and incidence counts. Use the actual fixer for each extension step
> (`Profile.possible_ok`). With all vertices fixed, an endpoint is
> locked if it or its partner is pinned or previously fixed. Otherwise
> its image must have the same vertex and partner vertex and agree on
> being a free slot (`Frame.alt_ok`). Both candidate lists have no repeats.
>
> **⟨2⟩2.** Starting at the point, spread under the supplied generators
> fixing the prefix. Induction on the steps shows each hit is attainable.
> Require every candidate of ⟨2⟩1 to be hit. Thus the orbit is exact.
> Take one generated witness per image. Composing with its inverse
> leaves a fixer of the next point. Induct up the chain, multiplying
> orbit sizes and generating every fixer, starting with the identity
> after all slots are fixed. See [`count_sound`](../../lean/Canon/Glued/Chain.lean)
> and `Frame.check_exact`. A candidate overestimate or an inadequate
> set of prefix fixers can cause rejection.
>
> **⟨2⟩3.** Use this argument for the whole matching ($G$), for it
> coloured by $C$ ($H$), and for each piece with the opposite slots
> pinned ($P_L,P_R$). On a piece rerun the argument with **all** legs
> pinned, using those submitted generators fixing them individually.
> This proves exact kernel orders $|K_L|,|K_R|$. It also checks that
> this subset generates the kernel. A generating set of the free
> group alone need not have this property. By `image_size` the checked
> products $|A||K_L|=|P_L|$ and $|B||K_R|=|P_R|$ give the orders of
> the two boundary images. See [`piece_iff` and `kernel_iff`](../../lean/Canon/Glued/Actions.lean)
> and [`PieceReport.sound`](../../lean/Canon/Glued/Check.lean).

**⟨1⟩3. Verify the representative and every transport.** The checker
requires $N(ts)=t(Ms)$ at every flag. For a vertex order, form one row
per vertex. First count the vertices reachable in at most $n$ steps
(the component size, since a shortest path has no repeated vertex).
Then list the incidence counts to all vertices in order. Count a loop twice
on the diagonal. The representative maximises the list of rows
lexicographically. Assign slots to neighbours in order by `Order.realise`,
halving the diagonal to obtain the loop count. This convention can
differ from minimising the raw mate word.

> **⟨2⟩1.** Reachability in at most $n$ steps and incidence counts
> are preserved under every allowed move (`Order.code_maps`). Sorting
> each unknown row suffix independently in descending order bounds every
> completion from above (`Order.upper_bounds`). A strict loss on the
> prefix excludes the branch.
>
> **⟨2⟩2.** A checked automorphism fixing the prefix and decreasing
> the next vertex converts every completion to one with the same
> code and a strictly smaller next vertex. Induct on that vertex
> and the remaining length. This proves `canonical_sound`.
> `Canonical.accepts` gives the converse for the canonicality test.
> Equal maximal codes give equal realised words (`Canonical.unique`).
> See [Canonical](../../lean/Canon/Glued/Canonical.lean).
>
> **⟨2⟩3.** Given a second transport $u$, the composite $t^{-1}u$
> fixes $M$. It fixes $C$ precisely when $uC=tC$. Conversely $tg$
> is a transport for each $g\in G$, preserving the reported placement
> for each $g\in H$. These are [`transports` and `marked_transports`](../../lean/Canon/Glued/Signs.lean).
> The groups of ⟨1⟩2 therefore describe **all** paths.

**⟨1⟩4. Count the lifts and the orbits.** Restricting a move which
preserves the sides and both internal wirings gives two independent
piece symmetries. Extending each by the identity off its side and
multiplying inverts restriction (`product`). A pair fixes the
joining precisely when it is marked (`marked_pair_iff` in
[Cut](../../lean/Canon/Glued/Cut.lean)).

> **⟨2⟩1.** If the leg effects are $a,b$, the condition is
> $bf=fa$. Checking just left legs suffices by involutivity, with
> internal mates handled by the piece symmetries (`compatible_iff`).
> Hence the right effects of $H$ are exactly $B\cap fAf^{-1}$ in
> function composition order (`common_iff`). In the roadmap's written
> application order the same intersection is $B\cap f^{-1}Af$.
>
> **⟨2⟩2.** A marked symmetry fixing all right legs fixes their
> partners too. Conversely the two kernels act independently. Restriction
> and extension give `pinnedProduct`. Every fibre over an effect is a
> translate of this product by `image_index`. Thus
> $|H|=|K_L||K_R||B\cap fAf^{-1}|$ by
> [`marked_order` and `Verified.boundary`](../../lean/Canon/Glued/Boundary.lean).
>
> **⟨2⟩3.** Apply the same fibre count to all quartic moves on $M$,
> to $G$ on $C$, and to $P_L\times P_R$ on the joining. The three
> stabilisers are respectively $G,H,H$. Hence
>
> $$
> \mathrm{orbit}\,|G|=24^n n!,\qquad
> \mathrm{placements}\,|H|=|G|,\qquad
> \mathrm{matchings}\,|H|=|P_L||P_R|.
> $$
>
> These are `orbit_size`, `placement_size` and `matching_size`.
> The last number counts the orbit of this attachment. Other
> attachments at the same pieces can have different orbits. Four
> parallel lines have $|P_L|=|P_R|=24$, trivial kernels and common
> image of order 24. This gives 24 matchings, marked order 24 and full
> order 48 by vertex exchange. With one loop on each vertex each piece
> has order 4 and kernel order 2. The common image has order 2, giving
> two matchings, marked order 8 and full order 16. The scalar convention
> for factorial-normalised vertices assigns the reciprocal of the
> relevant order.

**⟨1⟩5. Read the five characters.** Slot parity is the product over
the quartets. Exchange parity is the sign of the vertex permutation.
Each is multiplicative (`parity_mul`, `exchange_mul`). The left-only
slot character obeys $\chi_C(hg)=\chi_{gC}(h)\chi_C(g)$ by `selected_mul`.
It is multiplicative on $H$. For disjoint lifts the uniform signs
multiply and the mixed sign is just the left slot sign (`product_signs`).

> **⟨2⟩1.** By ⟨1⟩2 a negative generator witnesses both signs in the
> transport coset. If all generators are positive then every product
> and inverse is positive. Only the transport sign occurs.
> `reading_exact` and `Signed.paths` or `Signed.atCut` give precisely
> these alternatives. `Signed.cancel` identifies the two-sign case
> with forced zero over the rationals. A negative move in a boundary
> kernel extends by the identity (`kernel_marked`). A move of the
> legs requires a compatible opposite lift by ⟨1⟩4, whose sign can
> cancel the first.
>
> **⟨2⟩2.** Apply ⟨2⟩1 to both uniform characters on $G$, then on
> $H$, then to the left character on $H$. For the uniform characters
> erasing the cut can add an odd symmetry moving $C$ (`Signed.forget`).
> For the mixed character the side distinguishes vertex kinds.
> The marked sign is relative to the transported cut. `Verified.uniqueSigns`
> assumes equal placements for the marked comparisons.

**⟨1⟩6. Certify the curvature coordinates.** Use commuting algebraic
curvature tensors over the rationals in stable dimension. Impose factor
exchange, antisymmetry within each pair, pair exchange and algebraic
Bianchi. This is a linear quotient in addition to the invertible moves.

> **⟨2⟩1.** Conjugate the generators of $G$ by $t$. They generate
> all automorphisms of $N$ (`representative_group`). At every vertex
> choose one of three splits. In these coordinates the assignments
> satisfying Bianchi and signed invariance are `Riemann N`. The
> [ordinary basis argument](quartic-ordinary.md) proves that the number
> of live Fourier roots is the dimension and that the checked mask
> columns, independent modulo two and of this length, form a rational
> basis (`independent_basis`).
>
> **⟨2⟩2.** A live root determines a signed Fourier probe. Every
> solution over the quadratic field is a linear combination of these
> probes by synthesising its coefficients orbit by orbit. Dead roots
> contribute zero. Thus a linear residual vanishes exactly when it
> vanishes on the probes ([`probes_span` and `probes_iff`](../../lean/Canon/Glued/Spectrum.lean)).
> The tested residual is the transported all-zero split with the slot
> sign minus the proposed linear combination. Taking both coefficients
> in the rational basis of the quadratic field gives `residual_iff`, hence
> [`curvature_sound`](../../lean/Canon/Glued/Curvature.lean).
>
> **⟨2⟩3.** Any rational invariant split assignment at $N$ extends
> by zero off its orbit to a functional $F$ on literal matchings
> satisfying those identities. Conversely each such $F$ restricts to
> that space. Consequently for every `Curved F` the reported terms
> $(m_i,q_i)$ satisfy
> $F(M)=\sum_i q_i F(\operatorname{contraction}(N,m_i))$.
> Arbitrary values at the basis words separate the coefficients.
> See [`extend_literal`, `literal_iff`, `literal_free` and `literal_basis`](../../lean/Canon/Glued/Literal.lean).
> Uniqueness concerns this ordered basis. Other independent bases
> can use different coordinates.

**⟨1⟩7. QED.** The conjunction of the checks in ⟨1⟩1–6 gives
[`check_sound`](../../lean/Canon/Glued/Check.lean). Split on the two
`parseAll` results and the final comparison in `replay`. Only two
successes with the assembly equality and a successful typed check
can produce `.ok`. `Protocol.replay_sound` packages these conclusions
and the product identities. `Protocol.replay_consequences` exposes
the groups, canonical image, paths, counts, signs and literal reduction.

## B. Composition before or after reduction

**Assume** a fixed $M,C$ as above. Work in the independent relabelling
orbits of these two pieces, carrying the named free ends with each
move. The joining exhausts the two boundaries. A sum is a finite list
of rationally weighted terms. Use any sections of the specified actions
when passing to representatives. The typed results have no degree cap.

**Claim** The scalar, signed and curvature pairings respect the equations
of each input. Gluing on the corresponding reduced classes and reducing
after gluing agree. In particular the checked curvature coordinates still
evaluate the gluing after replacing either piece by any derivably equal
sum. The scalar normalisation uses the group of the closed object in A.

**⟨1⟩1. Encode labelled pieces.** Hold the other side of $M$ still.
A position of the moving piece is the matching $gM$ for a move $g$
supported on that piece. The fixed opposite endpoints name the legs
bijectively. Such a move fixes the position at $M$ exactly when it
fixes the internal wiring and every free endpoint
([`supported_loop`](../../lean/Canon/Glued/Positions.lean)).
`centreAt` gives a section at any position.

**⟨1⟩2. Join positions.** For $x=gM$ and $y=hM$ on opposite sides
put $J(x,y)=hgM$. Disjoint support gives $hg=gh$, so replacing a
witness for either position leaves $J$ unchanged (`join_eq`).
`join_slots` identifies its literal wiring with the two current internal
wirings and the transported joining by A⟨1⟩1. Acting on either piece
acts on $J$ by the same move (`join_left`, `join_right`).
In particular $J(M,M)=M$ (`join_base`).

**⟨1⟩3. Multiply the line coefficients.** Use the trivial character
for scalar terms and the five choices in A⟨1⟩5 for signed terms.
Allow all moves on the unmarked output and side-preserving moves
on the marked output. Both sides' moves are permitted.

> **⟨2⟩1.** Multiplication by a fixed opposite weight preserves addition
> and takes the signed input transport to the same signed output transport
> by ⟨1⟩2. This discharges the two defining cases of `map_rule` for
> [`Reading.side_rule`](../../lean/Canon/Glued/Lines.lean).
> `Reading.pairing` uses commutativity of rational multiplication for
> the other orientation.
>
> **⟨2⟩2.** By ⟨1⟩1 the obstruction on a piece is precisely an odd
> kernel element (`Reading.blocked_side`). On the closed object the
> obstructions are precisely the five reported zeros (`Reading.checked`),
> by A⟨1⟩5. This reasoning uses signed transport, independently of
> how many placements or labelled joinings there are.
>
> **⟨2⟩3.** In the closed system the unit term on $M$ equals $q$ times
> the reported representative exactly when the reported sign is zero or
> $q$ is that sign (`Reading.reported`). A cancelled class is zero, so
> every $q$ works there. A surviving minus sign gives $q=-1$ only. Here
> the closed transport must be an allowed move. That is automatic for the
> two unmarked readings. The marked readings keep $C$ in place, so they
> need $tC=C$. A transport that moves the cut leads to another object,
> and the marked signs of A⟨1⟩5 are relative to it.

**⟨1⟩4. Splice the curvature splits.** Keep a split at every active
vertex of each piece. Splits on the complementary vertices are padding.
Multiply the two weights and choose the split from its active side.

> **⟨2⟩1.** Transport permutes the splits and multiplies the weight
> by slot parity. The three choices at an active vertex remain distinct
> and at an active vertex (`Bianchi.moved`). For the literal order
> `abcd` either pair swap preserves its split with negative sign and
> pair exchange preserves it with positive sign. Rotating the last
> three slots carries the other two splits to literal `acdb` and `adbc`
> with positive sign. Thus the literal pair and cyclic identities are
> derived in the open quotient by
> [`pair_relations` and `cyclic_relation`](../../lean/Canon/Glued/Relations.lean).
>
> **⟨2⟩2.** Splicing ignores padding, commutes with changing a split
> at an active vertex (`splice_put`), and commutes with supported
> transports (`splice_carry`). Thus zero, addition, padding equality
> and the cyclic sum map to closed equations or reflexivity
> (`local_rule`). By ⟨1⟩2 the transport rule maps to a closed transport
> with the right sign (`side_rule`). Interchange the sides using
> `splice_other`. This constructs [`Bianchi.pairing`](../../lean/Canon/Glued/Composition.lean)
> into the actual `Curvature.equations` of
> [curvature descent](curvature-coefficients.md).

**⟨1⟩5. QED.** Apply [`Coefficients.glue_commutes`](coefficients.md#composing-before-or-after-reduction)
to ⟨1⟩3 and ⟨1⟩4. These are `Reading.commutes` and `Bianchi.commutes`.
For the original two unit terms `Reading.original` gives the closed
class by the two round trips and ⟨1⟩2. With ⟨1⟩3 this is the reported sign
times the reported representative (`Reading.composed`). The sections used
here always exist (`has_section`). For curvature use
`Pairing.respects` on the two input derivations, `Curvature.global_iff`
to evaluate the resulting equality on any `Curved F`, then A⟨1⟩6.
This proves `Bianchi.checked` and its representative specialisation
`Bianchi.reduced_checked` without assuming an atlas for other orbits.

## Scope and tests

The labels in B matter. For four lines apply the three cyclic orders on
the right. In mask 1 the coordinates are $-2,1,1$. If we silently
renumber the legs and reuse the identity joining each time, every term
would be the square and the sum would be $-6$. Free-boundary reduction
must carry the attachment. The replay test checks the three coordinates
and that the square's claim fails on both rotated joinings. No composition
on bare orders or unlabelled piece classes is proved. The Rust producer currently solves the closed
curvature problem. B proves compatibility, with no speed claim.

`make glued-check` uses [the independent enumeration](../../tests/data/README.md)
and [replay tests](../../tests/glued_replay.py). All 105 pairings split
after the first vertex. There are 24 complete four-leg joinings, 72
two-leg joinings with a loop on each side and 9 pairs of closed children
with the empty joining. The tests also compare the small marked Wick
classes, seeded cuts, double rings, repeated components and reordered
leg ranks. They corrupt the fields, delete and repeat generators, and
swap same-size certificates. The well-formed false claims and the
renumbered legs must fail in the typed check with that reason. For the
other corruptions the test requires a clean failure only, and some of
them stop in the parser. Distinct valid witnesses can certify the
same result. Acceptance does not specify the producer's discovery order.

The theorem starts at Lean strings and the given token parsers. It does
not prove a byte-level grammar, file identity, native execution or Rust
correctness. No existence theorem for a passing producer run is assumed.
A timeout, arithmetic failure, malformed file or failed check gives no
certificate. Untrusted file size, search time and memory need external
limits. There are no dimension-specific identities, partial attachments,
physical fusion rules or amplitude evaluations in these results.
