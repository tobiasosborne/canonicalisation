# Indexing a quartic atlas

**Assumptions.** Fix `0 ≤ n ≤ 12`. The [graph enumerator](quartic.md)
visits one canonical representative of every diagram. The [character
algorithm](quartic-character.md) computes its rational block dimension.
Local ranks follow the ordered compact basis of the graph proof. The
source word for a random draw is uniform on the unsigned 64-bit range.

**Claim.** [The directory](../../src/quartic/index.rs) gives inverse
scalar and curvature ranks, stable under changes of traversal order. A
uniform draw conditioned on acceptance is uniform on the requested ranks.
Verification accepts precisely the versioned directory for this degree.
Names below are in [Canon.Quartic.Index](../../lean/Canon/Quartic/Index.lean).

⟨1⟩1. A graph is recoverable from `n` bytes.

- ⟨2⟩1. Write each upper-triangular edge `(i,j)` in row order as the
  single digit `j`, once per copy. The `4n` slots give `2n` digits.
  Pack consecutive pairs as `16a+b`. By `nibbles` this is injective,
  fits in a byte and preserves lexicographic order.
- ⟨2⟩2. At every suffix, unused valence is precisely incidence in that
  suffix. The least index with positive incidence must be the first left
  endpoint, since both endpoints of every remaining edge are at least
  that index and the left endpoints never decrease. Subtracting both
  endpoint occurrences preserves the invariant, also for loops. Thus
  `decode_exact` and `quartic_round_trip` recover every edge.
- ⟨2⟩3. The implementation rejects out-of-range or decreasing right
  endpoints within a row and residual underflow. Using all `2n` edges
  leaves zero valence by ⟨2⟩1. Requiring the canonical triangle then
  accepts only graph keys and re-encoding reproduces the input by ⟨2⟩2.
- ⟨2⟩4. At a first difference of upper triangles, suppose the first
  graph has more copies of `(i,j)`. After consuming the common edge
  prefix, both have the same residuals and `i` is still positive.
  The second must therefore emit a larger right endpoint before it can
  finish the row. This proves that increasing bytes order the triangles
  in descending order. QED by ⟨2⟩1–3.

⟨1⟩2. Sorting the emitted keys therefore gives a fixed scalar rank order.
Each key occurs once by the enumeration assumption and ⟨1⟩1. The check
on the sum of labelled orbit sizes counts individual matchings. The two
[character counts](quartic-counts.md) independently check the number of
graphs and the total dimension. These totals alone would allow
compensating errors. The order and uniqueness above give `scalar_inverse`
for the sorted keys. The scalar symmetry weight is `1/|Aut_flags|` by
orbit-stabiliser applied to all labelled matchings and division by the
order of the acting group.

⟨1⟩3. Let `d_i` be block widths and `s_i` the sum of all earlier widths.

- ⟨2⟩1. For `0 ≤ j < d_i` the global rank is `s_i+j` by `at_offset`.
  The intervals are disjoint, in order and cover exactly the ranks
  strictly below the total, by `inverse`, `domain` and `order`. Empty
  blocks contribute no rank.
- ⟨2⟩2. Store the exclusive ends `s_i+d_i`. For a rank from block `i`,
  every earlier end is at most that rank, every end from `i` onwards is
  greater. Binary search returns `i` by `lower_exact`. Subtracting the
  previous end recovers `j` by ⟨2⟩1. The same binary search with a key
  comparison performs scalar lookup by ⟨1⟩2.
- ⟨2⟩3. QED. All cumulative values fit an unsigned 32-bit word for these
  degrees by the independent totals, also checked at construction.
  Reopening a key restores the same flag order and hence the same local
  basis by ⟨1⟩1 and the [basis proof](quartic.md).

⟨1⟩4. Sampling selects each index equally often. For size `m>0` and
`u=2^64`, the residue `r=u mod m` equals `(u−m) mod m`, obtained by unsigned
wrapping negation. Discard `w<r`. For rank `j<m`, the words giving `j`
are exactly `r+m·i+j` for `0≤i<floor(u/m)` by `sample_fibre` and
`sample_inverse`. The inverse quotient recovers `i` uniquely. Thus the
fibres have equal size. Retrying independently preserves this distribution.
Size zero has no possible sample. The algorithm makes one attempt per call.

⟨1⟩5. The version-one file is the eight bytes `QUARTIC` followed by
`0x01` as its eighth byte, then one degree byte, then each key followed
by its exclusive end in four-byte little-endian order. The degree
determines every record width and the number of records by ⟨1⟩2.
`Atlas::verify` rebuilds those records, compares them field by field,
and requires EOF. Consequently acceptance is equality to the deterministic
file by ⟨1⟩1–3, assuming successful I/O. `AtlasReader::open_trusted`
assumes those bytes remain unchanged and uses a seek per binary step.
The header, length, final end and local checks cannot certify ranks in
an untrusted interior. Interruption, short reads or a failed write do
not establish certification.

⟨1⟩6. QED by ⟨1⟩1–5. The Lean results concern abstract endpoints, bytes,
sorted keys, widths and draws. The triangle comparison argument, actual
Rust layout and I/O, and correspondence with the implementation are
analytic or tested. [The independent small tests](../../tests/quartic_index.rs)
sort uncompressed triangles, solve every local basis explicitly and
check both in-memory and seekable inverses. They also exhaust all two-byte
keys and mutate the small file.
