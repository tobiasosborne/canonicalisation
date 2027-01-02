# Exact replay from the signed inputs to T, M and N

[The checker](Replay.lean) accepts the complete [four](../background/z2.json),
[six](../background/z3.json) and [eight](../background/z4.json) photon
scalar lists, separately for AABB and ABAB. It checks all three rational
functions in each saved `masters` object over $\mathbb Q(d)$. This covers
101,862 input occurrences. The calculation ends where the
[finite-part checker](../masters/Finite.lean) begins.

Two conclusions are useful for different reasons.

* [`Cert.replay_channels`](Replay.lean) certifies each of the three
  coefficients of the formal reduction. Forward substitution on the
  generated rows gives the claimed answer for **every** assignment of the
  terminal values. This result uses no analytic or independence assumption.
* [`Cert.replay_sound`](Replay.lean) identifies that linear combination
  with the original scalar sum under the [integral laws](Rules.lean).
  Its hypotheses specify precisely which physical identities are needed.

Both results quantify over a field with an indeterminate $d$. The Lean
kernel checks the general proofs. For the six large cases the compiled
Lean program evaluates the proved Boolean checker. The distinction matters
for the [trust boundary](#what-still-has-to-be-trusted).

## Reproduction

From this directory with the repository's pinned Lean 4.37.1 and Python 3.10+,
run the following commands. The first runs the full check. The second
selects just four photons after the same build and controls.

```sh
bash check.sh
bash check.sh 2
```

The script compiles [Masters.lean](../masters/Masters.lean) and the modules
here with warnings as errors, checks the closed [examples](Examples.lean),
prints the axiom reports, runs the [oracle and corruptions](tests.py),
checks each input digest and replays both skeletons. The working files
are local to `build/`. The executable also accepts one skeleton at a time.
With the argument 2 the script also replays the four-photon claim of the
[magnetic field](../background/README.md#a-magnetic-field-of-rank-two). Its
input and scales are regenerated in `build/`.

```sh
build/replay ../background/z3.json ../masters/z3.first.json ABAB hints/z3.ABAB.json
```

Only a **single nonzero integer polynomial** is saved as a hint for each
case. The checker reads the original terms and claims, generates its own
rows, and checks its own schedule. No graph, intermediate coefficient
table, numerical samples or Laurent truncation are required on disk.
The six hints total 54,026 bytes. To regenerate one, use the optional
[scale producer](scales.py) after building.

```sh
set -o pipefail
build/replay ../background/z3.json ../masters/z3.first.json ABAB --graph |
  python3 -B scales.py > build/scale.json
cmp build/scale.json hints/z3.ABAB.json
```

`--graph` is discovery only. It emits each pivot and the numbers of its
children in forward order, with terminal number zero, followed by the
denominators and node numbers of the goals. The producer uses the existing
Python polynomial splitter. Replay never calls it.

## Why one polynomial per pending integral suffices

Write the signed input minus the proposed answer as a sum of nodes with
rational weights. Multiply by a common scale $S(d)$. Suppose a node $i$
currently has polynomial weight $p$, and its undivided row is

$$
 b_i I_i = \sum_e a_e I_{j_e}.
$$

If $b_i t=p$ **coefficient by coefficient**, remove $p I_i$ and add
$a_e t$ to each child. Process a parent before its children, so that a
shared node has received everything due to it when it is removed.
Only the aggregate weight of a node needs to be stored. There is no need
to solve for a separate three-component rational function at every node.
A closed node retains a marker to reject late contributions.

For example, let $X=I(1,1,1,0,1,0)$ and exchange the photon axes to get
$X'$. The adjacent photon row at $w=1,v=0$ gives

$$
 2(d-3) X=(2-d)T-2I(0,2,1,0,1,0).
$$

The last term vanishes by the missing photon rule. The input $3X-X'$
should therefore be $(2-d)T/(d-3)$. With scale $2(d-3)$ the weight at $X$
is $4(d-3)$, its quotient is 2, and the credit $2(2-d)$ cancels the
negative claim at T. The remaining node with weight $-4$ must still be
processed. [`Cert.Examples.accepted`](Examples.lean) checks precisely this
instance by kernel reduction. A set of orbit representatives that forgot
the signed coefficients would give the wrong factor of two.

## Proof of exact replay

**Data and hypotheses.** A node $(s,a,b,c,h,u,v)$ denotes the
[Euclidean family](../masters/README.md#reduction-theorem) at dimension
$d+2s$. The shift $s$ is natural and the six powers are signed integers in
the order A, B, C, H, U, V. Input nodes have $s=0$. Terms are a **list**
of occurrences with nonempty numerator and denominator arrays of integers,
constant coefficient first. The claim names exactly three terms, in order
T, M, N, with the indices fixed in [Indices.lean](Indices.lean).

Take a field $K$ with `P.Generic d`, meaning every integer polynomial
with a nonempty trimmed coefficient list evaluates to a nonzero element.
One can use an extension of $\mathbb Q(d)$ for the analytic interpretation.
Neither specialising to an integer dimension nor evaluating at finitely
many trial dimensions is used. For the physical conclusion alone, also
assume `Laws d J G` for the integral family $J$ and Gamma values $G$,
as detailed in ⟨1⟩3.

**Claim.** If `replay S steps xs c = true`, the count is exact, the
schedule covers the input and orders all dependencies, and the formal
reduction of `xs` has the three rational weights of `c`. Under `Laws` the
corresponding equality holds for the integrals.

### ⟨1⟩1. Certify the arithmetic in $\mathbb Z[d]$

⟨2⟩1. [`P.ev`](Polynomial.lean) is Horner evaluation. Induction on the
coefficient list proves that addition, scalar multiplication and convolution
evaluate to the corresponding field operations (`ev_add`, `ev_scale`,
`ev_mul`). Trimming discards only high zeros (`ev_trim`).

⟨2⟩2. A proposed quotient $t$ passes `divides p q t` exactly when
$\operatorname{trim}(q)$ is nonempty and the trimmed coefficient lists
of $qt$ and $p$ agree. By ⟨2⟩1 and genericity, $q(d)\ne0$ and
$q(d)t(d)=p(d)$ (`divides_sound`). This applies to every row, even a row
of zero incoming weight. The long-division routine `guess` only proposes a
quotient. The multiplication check decides whether it is exact.

⟨2⟩3. One way to find $S$ is to assign terminals scale 1, then take
$D_i=b_i\operatorname{lcm}_{e}D_{j_e}$ in child-first order, with the
empty LCM equal to 1. Take the LCM of $q D_i$ over every input and claim
denominator $q$ at node $i$. Then $S/q$ is divisible by $D_i$. If all
credits at $i$ are multiples of $D_i$, so is their sum, and division by
$b_i$ leaves a multiple of every $D_{j_e}$. Induction in parent-first
order proves sufficiency. The Python producer uses integer content and
primitive linear factors to suggest this LCM. No correctness or minimality
of that producer is required by ⟨2⟩2.

### ⟨1⟩2. Preserve all signed powers and enforce the dependency order

⟨2⟩1. [`orient`](Indices.lean) considers the two independent flips and
the photon exchange, consisting of the four flip combinations with or
without the exchange. Each permutation acts on all signed indices and
preserves the shift. The preference is lexicographic on `key`, breaking
ties to the left. It puts a missing H and then a nonpositive A first,
preferring the larger A numerator when there are two. It next prefers a
large B power and a large $|u|$. Each choice is between equal integral
values by `Symmetry`, so `prefer_eq` and `orient_eq` give invariance.
The table itself uses equality of all seven coordinates.

⟨2⟩2. [`credit` and `distribute`](Flow.lean) reject any update to a
closed slot. Every other credit creates or retains a pending slot,
including when its new total is zero. Only an identically zero **edge
coefficient** is omitted. Induction on the edge list gives
[`credit_retains` and `distribute_retains`](Order.lean). The corresponding
induction on input occurrences is `load_retains`.

⟨2⟩3. A step takes a pending nonmaster, generates its row and checks its
pivot by ⟨1⟩1. It closes the slot before distributing. By ⟨2⟩2 the slot
remains closed, so a self-edge, repeated row or backwards dependency
cannot pass. At the end `settled` permits only closed slots or a master
with identically zero weight. Induction on the schedule therefore proves
that every pending nonmaster must appear later and no closed node can
appear again (`run_order`). Applying this to the loaded table proves
`replay_order` and `replay_coverage`, including an orbit whose net weight
is zero. These statements require no field or integral hypotheses.

### ⟨1⟩3. Derive every generated equation for the physical family

⟨2⟩1. `Laws.sym` includes `Masters.Routing` at each shift, exchange of
the two photons and the two scaleless cases. A node is scaleless when
neither opposite massive pair survives, or when A and H are both
nonpositive and at least one photon is nonpositive. This is the analytic
extension to polynomial numerators.

⟨2⟩2. At shift zero the divergence equations are `Masters.IBP`.
[IBP.lean](IBP.lean) expands each actual polynomial row and proves
its undivided equality by the following earlier theorems. Here the
powers in a dot pivot are the lowered seed powers.

| Executable row | Pivot | Derivation in `Masters` | Row theorem |
|---|---|---|---|
| `cross` | $2b$ | `crossedDot` | `cross_valid` |
| `side` | $b$ | `adjacentSide` | `side_valid` |
| `centre` | $2a$ | `adjacentCentre` | `centre_valid` |
| `numerator` | $d-u-2-h$ | `adjacentNumerator` | `numerator_valid` |
| `photon`, H absent | $2(d-2w-1)$ or $1+w-d$ | `adjacentPhoton` | `photon_valid` |
| `photon`, H present | $4(d-2w-2)$ or $6+2w+2v-3d$ | `crossedPhoton` | `photon_valid` |

For $u>0$ the first pivot uses $w=u$. In the reverse direction $w=u+1$
and the pinch terms change sides. The guard checks all conditions needed
for the row even if a schedule supplies an unexpected index.

⟨2⟩3. With opposite B and C positive and both photons positive, a
remaining numerator can be oriented at A by ⟨1⟩2. The analytic input
`Schwinger` is the one-insertion identity at a signed seed $n$,

$$
 2(J_s(n-e_A)-J_s(n))
 =(d+2s)\sum_{jk} n_j n_k J_{s+1}(n+e_j+e_k).
$$

The eight pairs are BC, BH, BV, CH, CU, HU, HV, UV, the support proved
in `Masters.insertA`. [`insert_valid`](Mixed.lean) expands precisely
these pairs into the executable row. The determinant calculation alone
does not establish differentiation under the integral.

⟨2⟩4. With A and H zero, write $G(a,t)=\Gamma(a+td/2)$,
$w=u+v$, $k=b+c+2w-4s$. The [beta integral premise](Mixed.lean)
is that $J_s(0,b,c,0,u,v)$ times
$(b-1)!(c-1)!(u-1)!(v-1)!$ times the product of the starting Gamma
values equals M times the product of the ending values, with nonzero
starting product. The eight shifts follow from the
[two beta integrals](../masters/README.md#reduction-theorem).

| Starting argument | Increment |
|---|---|
| $d/2-1$ (twice) | $s-u+1$, $s-v+1$ |
| $2-d/2$ | $w-2-s$ |
| $4-3d/2$ | $b+c+w-4-3s$ |
| $3-d$ (twice) | $b+w-3-2s$, $c+w-3-2s$ |
| $s+d/2$ | $-s$ |
| $k-2d$ | $6-k$ |

The last two run backwards because their Gamma factors are in the
denominator. Assume `Recurs`, the doubled identity
$2G(a+1,t)=(2a+td)G(a,t)$. Only nonzero slopes are used, so its
unused $t=0$ slice may be set to zero. Induction on positive shifts gives
`rising_valid`. Negative shifts reverse endpoints and exchange numerator
and denominator (`ratio_valid`). Multiply the eight cross-products
(`product_valid`) and cancel the nonzero starting product against the
beta equation. This proves `mixed_valid` without a supplied rational
mixed weight.

⟨2⟩5. By cases on the executable [`rule`](Rules.lean), each successful
branch has exactly the premises of ⟨2⟩1–4 (`rule_valid`). Unsupported
nodes return no row.

### ⟨1⟩4. Relate the reverse flow to independent forward substitution

⟨2⟩1. For an arbitrary assignment $F$ to oriented nodes, define the
value of a table to be the sum of $p_i(d)F(i)$ over pending slots.
The order of the finite sum is irrelevant by [`total_perm`](Flow.lean).
A map insertion replaces one term while keeping all other keys, by the
ordered map's insertion and lookup laws (`update_value`). Thus adding
a credit at a raw node $j$ increases the value by the credit evaluated
at $d$ times $F(\operatorname{orient} j)$ (`credit_value`).
Inducting on the edge list gives `distribute_value`. By ⟨1⟩1, an edge
discarded in ⟨1⟩2 contributes zero.

⟨2⟩2. Let $F'$ agree with $F$ except at the processed node $i$, where
`fill` sets it to $\sum_e a_e(d)F(\operatorname{orient} j_e)/b_i(d)$.
The closed table is insensitive to the old value of $i$ (`fill_closed`).
By ⟨1⟩1, $p_i=b_i t$. Hence for a successful step from $m$ to $m'$,

$$
 V_{F'}(m)=V_F(m\text{ with }i\text{ closed})+p_i(d)F'(i)
          =V_F(m').
$$

The second equality is ⟨2⟩1. This is `step_value`. Composing along the
schedule gives `run_value`, where `forward` solves the rows in the
opposite order. Masters retain their initial values (`forward_master`).

⟨2⟩3. The loader memoises a checked quotient $S/q$ for every denominator
of either list. By ⟨1⟩1 and ⟨2⟩1, loading the claim with sign $-1$ and
the input with sign $+1$ gives $S(d)$ times their signed difference,
using oriented values. This is [`load_value`](Replay.lean), by induction
on the original lists, including repetitions. The three master indices
are fixed by orientation (`terminals`).

⟨2⟩4. The final value is zero by `final_value` and ⟨1⟩2. Apply ⟨2⟩2
then ⟨2⟩3, cancel $S(d)\ne0$ and use the explicit count check. This
proves `replay_result`. Taking $F$ in turn to be the indicator of each
master gives equality of the three separate weights (`replay_channels`).
There is no need for the integrals to be linearly independent.

⟨2⟩5. Now assume `Laws` and take $F$ to be $J$. By ⟨1⟩2 and ⟨1⟩3,
orientation preserves $J$ and every undivided row holds for $J$.
Every pivot is nonzero by ⟨1⟩1. Therefore `fill` preserves $J$ at each
step by `Masters.solvePivot`. Induction gives `forward_eq`. Substitution
in ⟨2⟩4 and removal of the orientation by `pull_eq` give `replay_sound`.

### ⟨1⟩5. State the completeness and resource limits

⟨2⟩1. For a fixed finite schedule and scale, [`Trace`](Order.lean)
lists the scale, count and denominator checks, successful loads, a
finished run and all residual tests. Unfolding the branches in order
proves that the checker accepts exactly when such a trace exists
(`replay_iff`). The reverse implication substitutes the intermediate
tables and the successful checks. This is completeness for the supported
trace operations. No theorem promises that discovery finds a certificate
for every mathematically valid identity.

⟨2⟩2. All checker recursions decrease finite lists or natural fuel.
[Discovery](Main.lean) uses reverse DFS postorder with depth fuel 256
and a seen set. Its order is tested by ⟨1⟩2. A missed factor, an
unsupported rule, exhausted fuel, or failure of any check gives no
certificate. Resource exhaustion is inconclusive. The graph is
regenerated row by row during replay, with one table of pending weights
and closed markers. The parsed input, schedule and table still require
memory.

**QED.**

## What still has to be trusted

* The proofs from `Polynomial` through `Replay` and `Order` use the
  pinned toolchain's Std and the existing [Masters](../masters/Masters.lean)
  module. The axiom reports for the two soundness theorems, order,
  coverage and the closed positive control contain `propext`,
  `Classical.choice` and `Quot.sound`. The closed controls use
  `by decide +kernel`. They need no compiler reduction oracle.
* For the full fixtures the evidence is six successful **executions** of
  `Cert.replay`. This relies on the Lean compiler and runtime, the C
  toolchain, the I/O driver and the translation of JSON to the Lean data
  structures. There is no closed kernel evaluation of the large lists.
  [Main.lean](Main.lean) reads the files directly using `Lean.Data.Json`,
  requires the six signed coordinates and expected keys, and preserves
  array order. It reads the requested skeleton's count and T, M, N.
  Use ordinary JSON with distinct object keys. No byte-parser theorem or
  duplicate-key check is claimed for arbitrary files. The digest check in
  the script fixes the original input bytes.
* The search schedule and scale are untrusted hints. Failed discovery
  can cause rejection. Neither the Python reduction, the scale producer,
  nor an assertion that the proposed order is topological occurs in the
  soundness hypotheses. Counts of generated edges in the report are
  instrumentation.
* The physical conclusion assumes precisely the routing, scaleless,
  divergence, insertion and beta/Gamma identities in ⟨1⟩3. This calculation
  starts after scalarisation and ends at the rational weights. It checks
  neither the physical origin of those scalar terms nor the analytic
  values of T, M or N. The saved `through` and `overGammaCubed` fields
  belong to the separate Laurent calculation. Diagram factors and
  renormalisation are outside this result.

## Controls and measurements

[Examples.lean](Examples.lean) also checks rejection of a premature
dependency, a missing row, a repeated row, an altered sign and a zero
pivot, all in the kernel. For an independent check, [tests.py](tests.py)
constructs all three weights of the
unit six-line integral using the [published formula and conventions
audited here](../masters/README.md#analytic-values-and-source-audit).
It uses short integer convolutions, without importing either reducer.
Omitting the common prefactor of M must fail.

Six further compiled tests mutate the real four-photon AABB case. They
change the signed power of its first term, remove one orbit mate **and**
adjust the count, add $(d-4)^8$ to the T numerator, set an input
denominator to zero, supply a zero scale, and supply scale 1. The T
denominator is nonzero at 4, so the third mutation would be invisible
through $\epsilon^3$. All seven corruptions must exit with the replay
rejection message. An unrelated decoder error or process crash fails
the test.

The following are individual diagnostic runs on a shared Intel Core
i7-1365U, x86-64 Linux, at `cf0b46d55ed6481a0cdfd3ca643aed8340431524`
with the [four-photon](../masters/z2.first.json),
[six-photon](../masters/z3.first.json) and eight-photon claims. The
eight-photon fixture `z4.first.json` was read from `b8a78bc377b23635b1f72e20f002d86170b2383b`.
Lean 4.37.1 ran with `LEAN_NUM_THREADS=1`, `-DwarningAsError=true` and
`leanc -O2`, with Python 3.12.3 and CPU affinity 2,3. There is no
estimate of timing variance. Each row includes file I/O, schedule discovery,
full polynomial replay and checking all three weights. The term count
comes from the original list length, rows count distinct nonterminal
indices including shifted dimensions and scaleless cases, and edges count
all nonzero right-side occurrences including repetitions. The hint column
is the size of the stored polynomial in bytes.

| Input | Terms | Rows | Edges | Degree of $S$ | Hint | Wall s | User s | System s | Max RSS KiB |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| z2 AABB | 1,293 | 4,220 | 11,507 | 53 | 3,480 | 0.99 | 0.97 | 0.01 | 87,820 |
| z2 ABAB | 3,637 | 4,099 | 17,162 | 55 | 3,511 | 1.12 | 1.11 | 0.01 | 85,308 |
| z3 AABB | 5,181 | 17,694 | 53,773 | 74 | 7,910 | 8.66 | 8.62 | 0.02 | 119,876 |
| z3 ABAB | 17,193 | 17,738 | 85,531 | 78 | 8,009 | 8.04 | 7.98 | 0.02 | 126,312 |
| z4 AABB | 15,880 | 55,301 | 179,908 | 97 | 14,860 | 44.96 | 44.08 | 0.10 | 225,024 |
| z4 ABAB | 58,678 | 60,577 | 314,721 | 106 | 16,256 | 59.57 | 58.48 | 0.25 | 338,316 |

Each row records one invocation with GNU time. The z3 ABAB command was

```sh
/usr/bin/time -f '%e %U %S %M' taskset -c 2,3 build/replay \
  ../background/z3.json ../masters/z3.first.json ABAB hints/z3.ABAB.json
```

Together the six replays checked 159,629 rows and 662,602 nonzero edge
occurrences. A separate `taskset -c 2,3 python3 -B tests.py` run, including
the oracle and all seven negative tests, used 5.35 s wall, 4.97 s user,
0.07 s system and 87,952 KiB maximum RSS.

A fresh `/usr/bin/time -v taskset -c 2,3 bash check.sh` run, including
compilation, closed examples, controls, digest checks and all six
replays, exited 0 in 138.12 s wall, 140.13 s user, 3.66 s system with
929,152 KiB maximum RSS. Hint generation is separate. Regenerating the
z3 ABAB hint by the pipeline above reproduced the saved bytes.
