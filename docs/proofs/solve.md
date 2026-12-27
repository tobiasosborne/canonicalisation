# End-to-end correctness of the reference solver

**Module** [Canon.Solve](../../lean/Canon/Solve.lean).

**Assume** a parsed problem $P$ of word length $n$ and alphabet size $m$,
and a natural budget $B$. Count the initial state against the budget. Let
$D(P,B)$ mean that there is a duplicate-free list of more than $B$
reachable signed states (`OverBudget`).

**Prove** `solve P B` returns

- `invalid` iff $P$ is invalid,
- `exhausted` iff $P$ is valid and $D(P,B)$ holds,
- otherwise `ok C` with `Verified P C` and $|C.\mathrm{edges}|+1\le B$.

For valid $P$, $B\ge 2m^n$ suffices for success, including $n=0$.

## Proof

**⟨1⟩1. A successful search on a valid input can always issue a checked
certificate** (`produce_of_search`). Assume `search` returns $X$.

> **⟨2⟩1.** By [`search_exact` and `search_discovery`](search.md),
> $|X|\le B$ and `discoveryEdges` returns $E$ with
> `checkOrbit G r E = some X`.
>
> **⟨2⟩2.** By [`checkOrbit_iff`](orbit.md) this is a closed discovery
> tree. [`Extract.extract_verified`](extract.md) now gives a certificate
> $C$ returned by the actual extraction function and accepted by `verify`.
>
> **⟨2⟩3.** Extraction retains $E$. Hence $|C.\mathrm{edges}|+1=|X|\le B$
> by `OrbitTree.length`. Neither recovery nor extraction can fail in this case.

**⟨1⟩2. Classify the result** (`solve_spec`).

> **⟨2⟩1.** By [`validInput_iff`](action.md), the validity test rejects
> exactly invalid inputs. It precedes the budget check.
>
> **⟨2⟩2.** On valid input, failed search is equivalent to $D(P,B)$ by
> [`search_none_iff`](search.md). The optional result is then empty and
> the solver returns `exhausted`.
>
> **⟨2⟩3.** On valid input and successful search, ⟨1⟩1 gives the returned
> certificate, acceptance and budget compliance. Use
> [`verify_iff`](answer.md) for all semantic requirements.

**⟨1⟩3. Conclude both directions** (`solve_invalid_iff`,
`solve_exhausted_iff`, `solve_verified`). The cases in ⟨1⟩2 are exhaustive
and disjoint. In particular a genuine multiplicity of one state above the
limit suffices for exhaustion, regardless of how many group elements act
identically on the input.

**⟨1⟩4. Prove a sufficient budget** (`solve_sufficient`). For valid input
the [finite cover](existence.md) has length $2m^n$. Any duplicate-free
list of reachable states is contained in the cover, so has length at most
$2m^n$. If $B$ is at least this large then $D(P,B)$ is false. Apply ⟨1⟩3.

**⟨1⟩5. Read the exact threshold from any verified certificate**
(`Verified.exhausted_iff`). Write $X$ for its distinct list. If the
budget is less than $|X|$, use $X$ as a witness to $D(P,B)$. Conversely
any witness is a duplicate-free subset of $X$, so $B<|X|$. Step ⟨1⟩3
and the tree length equation yield exhaustion iff $B<|E|+1$.

**⟨1⟩6. QED.** The bound counts possible states. The algorithm allocates
as it discovers them. Termination follows from finite [validation](action.md),
fuel-bounded [search and edge reconstruction](search.md), and finite
[minimum and path extraction](extract.md).

The theorems concern the executable Lean definitions. The Rust producer
has a different representation and records edges while traversing. Its
successful answers can be checked against the same contract with `verify`.
