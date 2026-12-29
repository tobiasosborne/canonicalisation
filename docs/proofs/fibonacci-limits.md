# Bounded Fibonacci path enumeration and input checks

[Lean](../../lean/Canon/FusionBudget.lean) ·
[Path matrices](../../src/fibonacci/links.rs) ·
[Tests](../../tests/fibonacci_boundaries.rs)

**Assume** a finite set of labels, a chosen simple object, and the ordered
nonempty list $N(x)$ of possible channels after fusing that object onto
$x$. Fix an output $t$ and a path budget $B$ per output. The initial label
is the unit. All counts in this proof are natural numbers.

**Claim** The bounded counter detects exactly when there are more than
$B$ paths. Pruning by its support returns precisely the original ordered
path list. A storage or arithmetic failure is inconclusive.

**⟨1⟩1. Recurrence.** Let $P_k(x)$ be the list of paths starting at $x$
and ending after $k$ new labels at $t$. At $k=0$ the empty continuation
exists exactly for $x=t$. Otherwise concatenate, in order, the lists
obtained by prepending $y$ to each path in $P_{k-1}(y)$ for $y\in N(x)$.
This puts each continuation in exactly its first channel's block (*paths*).

**⟨1⟩2. Bounded addition.** Put $C=B+1$. For nonnegative $u,v$,

$$
\min(C,\min(C,u)+\min(C,v))=\min(C,u+v).
$$

If either summand is at least $C$, both expressions are $C$.
Otherwise both inner minima disappear. Apply this equality inductively
to a row, starting with zero, then induct on $k$ using ⟨1⟩1. The stored
entry equals $\min(C,|P_k(x)|)$ (*exact_count*). Hence it equals $C$
exactly when the budget is exceeded (*over_iff*). Even at the largest
32-bit or 64-bit machine budget, $C$ and the sum of two capped counts
fit in 128 unsigned bits (*fits*).

**⟨1⟩3. Early termination.** If the whole row reaches $C$, every new
entry has a summand equal to $C$ because $N(x)$ is nonempty. Every
later row stays saturated (*stop*). One saturated intermediate entry
alone would not justify this conclusion.

**⟨1⟩4. Enumeration.** The stored entry is positive exactly when at
least one continuation exists, even for $B=0$ (*supported_iff*). Keep
these support bits for all proper suffix lengths. At each step extend
each current prefix by the channels whose suffix support is positive.
By ⟨1⟩1 this deletes only empty blocks, so induction gives the same
paths in the same order (*prune_exact*). In the Rust loop the support
rows were pushed starting with suffix length zero. Reading them in
reverse order gives the required remaining length after each step.
QED by ⟨1⟩1–4.

## Other checked boundaries

**Claim** A representable word has a representable mirror, incompatible
modular quantities cannot be silently used for framing, and checked
conjugation does not wrap coordinates.

**⟨1⟩1.** Each [crossing](../../src/fibonacci/links.rs) has nonzero signed
index of magnitude strictly less than the strand count. Reject the unique
signed integer without a representable negative. Negation then preserves
both conditions, and negating twice is identity.

**⟨1⟩2.** [ModularData](../../src/fibonacci/modular.rs) compares fusion
rules and recomputes twists and links using the given braiding and
the stored dimensions. That constructor checks the dimension equations.
Exact equality is precisely agreement of the quantities compared.
In particular a mirror with a different twist cannot contribute the
framing correction. This is a compatibility check on derived data.
Full coherence still requires checking the F and R equations separately.

**⟨1⟩3.** In a nonreal quadratic extension of a real field with minimal
polynomial $X^2-TX+D$, conjugation sends $X$ to $T-X$. The new coordinates
of $a+bX$ are therefore $(a+bT,-b)$. The real embeddings need no change.
The checked [field implementation](../../src/fibonacci/field.rs)
propagates failure of the product or sum to the fusion, braiding and
metric verifiers. The low-level infallible conjugation convenience
method can panic at this bound. QED.

The [tests](../../tests/fibonacci_boundaries.rs) compare to independent
fusion counts at and below the path budget, exercise an empty word, and
force the maximal budget, matrix capacity, crossing, coefficient and wrong
source cases. Run them with

    cargo +1.85.0 test --locked --test fibonacci_boundaries

The mathematical Lean proofs are for clipped counts and ordered pruning.
Conditions on machine representation, storage layout, the modular
compatibility check and checked scalar arithmetic use the analytic
arguments above and Rust tests. A path budget is a row-count bound.
Memory availability for the suffix table, paths, local operators and
dense matrix remains a caller constraint. The code rejects an
unindexable table or matrix, but does not reserve a fixed memory pool.
