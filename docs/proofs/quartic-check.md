# Certifying a complete quartic atlas

**Module** [Canon.QuarticCheck](../../lean/Canon/QuarticCheck.lean). All
local names below are in `Canon.QuarticCheck`. The program is
[quartic-check](../../lean/QuarticCheck.lean).

An atlas is a list of rows. Row $i$ gives the edge counts of a multigraph
with $n$ vertices of degree four, a number $A_i$ and a number $d_i$. The
checker takes nothing else from the producer. It wires up each graph,
finds its symmetries and recomputes both numbers.

**Assume** a vertex has four slots, so there are $4n$ slots. A diagram is a
perfect matching $M$ of the slots (`Matching`). A move permutes slots and
keeps the slots of each vertex together (`Move`). The moves form
$W=S_4\wr S_n$. Two diagrams are equivalent when a move carries one to the
other (`Same`). Write $\mathrm{Aut}(M)$ for the moves fixing $M$.

At every vertex choose one of the three ways to split the four slots into
two pairs. Number the split that puts slot $0$ with slot $a+1$ by
$a\in\mathbb Z/3$. Write $X=(\mathbb Z/3)^n$ for the set of choices. Moves act
on $X$ (`Move.carry`). A curvature invariant of $M$ is a function
$f:X\to\mathbb Q$ with two properties (`Curvature`):

- $f(x)$ summed over the three splits at any one vertex is zero.
- $f(gx)=f(x)$ for every $g\in\mathrm{Aut}(M)$.

**Prove** that acceptance of $k$ rows at degree $n$ implies the following.

- **C1** Row $i$ has the edge counts of a diagram $M_i$, and
  $A_i=|\mathrm{Aut}(M_i)|$. The same holds for every other diagram with
  these edge counts.
- **C2** The curvature invariants of $M_i$ have dimension $d_i$ over
  $\mathbb Q$.
- **C3** Every diagram with $n$ vertices is equivalent to exactly one $M_i$.
- **C4** The space of all curvature invariants of degree $n$ has dimension
  $\sum_i d_i$.

**Scope.** Lean proves C1 to C4 about typed rows (`check_sound`,
`complete_sound`, `Row.Describes.every`, `Atlas.graph`). The
[last section](#what-a-run-relies-on) lists what a compiled run needs in
addition. The converse is false in general. A hash collision or too few
refinement rounds can make the checker reject a correct atlas. It cannot
make it accept a wrong one.

*The link to metric curvature.* This step is on paper only. Let $R$ be an
algebraic curvature tensor and put
$S_{ab|cd}=R_{acbd}+R_{adbc}$. Then $S$ depends only on the split $ab|cd$,
the three splits add up to zero, and $R_{abcd}=\tfrac13(S_{ac|bd}-S_{ad|bc})$
recovers $R$. Hence a rational combination of complete contractions of $n$
curvature tensors, modulo the pair symmetries, the first Bianchi identity
and relabelling, is dual to the space in C4. We impose no identities that
depend on the metric dimension, and there are no derivatives.

## Counting diagrams

**⟨1⟩1. There are $24^n\,n!$ moves and $(4n-1)!!$ diagrams** (`move_size`,
`matching_size`, `oddProduct_spec`). A move is a permutation of the vertices
together with a bijection of four places for each vertex (`Move.bij`).
The count of matchings comes from the stabiliser of one matching of $4n$
points, which has order $2^{2n}(2n)!$
([wirings](wiring.md)).

**⟨1⟩2. The class of $M$ has $24^n\,n!/|\mathrm{Aut}(M)|$ members**
(`orbit_size`). Send $g$ to $gM$. Each fibre is a coset of
$\mathrm{Aut}(M)$. Count the moves by fibres (`Size.image`).

**⟨1⟩3. The edge counts determine the class** (`same_of_triangle`). Let $M$
and $N$ have the same edge counts.

> **⟨2⟩1.** For $v\le w$ list the slots of $v$ that are the smaller end of
> an edge to $w$. The length of the list is the edge count
> (`starts_length`). So the lists for $M$ and $N$ have equal length.
>
> **⟨2⟩2.** Send the $j$-th slot in the list for $M$ to the $j$-th slot in
> the list for $N$. Send the partner of a listed slot to the partner of
> its image. Every edge has one smaller end, so this defines a map $h$ on
> all slots. It commutes with taking partners.
>
> **⟨2⟩3.** Exchanging $M$ and $N$ gives the inverse of $h$, because the
> lists have no repetitions. Both ends of an edge stay at their vertices.
> Hence $h$ is a move with $hM=N$ that fixes every vertex.

**⟨1⟩4. C1 and C2 for one diagram give them for all diagrams with the same
edge counts** (`Row.Describes.every`). Use $h$ from ⟨1⟩3. Conjugation
matches the symmetry groups (`Same.size`). Composition with $h$ matches the
invariants, and it preserves the vertex sums because a move permutes the
three splits at a vertex (`Bianchi.carry`, `Same.dim`).

## Colours

**⟨1⟩5. Colours commute with moves** (`colour_moved`, `fingerprint_moved`).
A colour is a 64-bit word on each slot. It starts from data about marked
slots and edge multiplicities. Each round hashes the colour of a vertex
with the sum of the hashed colours of its neighbours.

> **⟨2⟩1.** The starting data and each round use only which slots share a
> vertex, which slots are partners and which slots are marked. The sum
> over neighbours does not depend on their order.
>
> **⟨2⟩2.** Suppose $gM=N$ and $g$ carries the marked slots of $M$ to those
> of $N$. By induction on the rounds, the colour of $gs$ in $N$ equals the
> colour of $s$ in $M$. This holds for every hash function and every
> number of rounds.

**⟨1⟩6. Consequences.** Adding up the slot colours gives a fingerprint.
Diagrams with different fingerprints are not equivalent (`not_same`).
A symmetry that fixes the marked slots preserves all colours
(`colour_fixed`).

## The symmetry group

**⟨1⟩7. The checker returns generators of $\mathrm{Aut}(M)$ and its exact
order** (`symmetries_exact`). Let $G_p$ be the group of symmetries fixing
each slot in the list $p$. The search builds $p$ one slot at a time. It
returns for each $p$ a set $S_p$ and a number $k_p$. Prove by induction from
the longest list that $S_p$ generates $G_p$ and $|G_p|=k_p$ (`chain_good`).

> **⟨2⟩1. All slots have different colours** (`Good.leaf`). By ⟨1⟩6 only the
> identity preserves the colours. So $G_p=1$. The checker tests all pairs of
> slots before it uses this case.
>
> **⟨2⟩2. One more slot** (`Good.step`). Let $C$ be the set of slots with the
> colour of $b$, and assume the claim for $p$ extended by $b$. The checker
> tests three facts. Every element of $S_p$ is a symmetry, checked slot by
> slot (`validate`). It fixes $p$. Every slot in $C$ is reached from $b$ by
> elements of $S_p$.
>
> > **⟨3⟩1.** By ⟨1⟩6 the orbit of $b$ under $G_p$ lies in $C$. By the third
> > test it is all of $C$.
> >
> > **⟨3⟩2.** Given $g\in G_p$ take a product $u$ of generators with
> > $ub=gb$. Then $u^{-1}g$ fixes $p$ and $b$. By assumption it is a product
> > of generators, and so is $g$.
> >
> > **⟨3⟩3.** The map $g\mapsto(gb,u^{-1}g)$ is a bijection from $G_p$ to
> > $C\times G_{p,b}$. Hence $|G_p|=|C|\,|G_{p,b}|$, the number returned.
>
> **⟨2⟩3.** Take $p$ empty.

The search for symmetries follows colours and may fail. Its proposals carry
no weight until `validate` accepts them. If a colour class is larger than
the orbit, the third test fails and the row is rejected.

## The dimension of one diagram

Let $\omega^2+\omega+1=0$ and $K=\mathbb Q(\omega)$. For a sign vector
$e\in\{1,-1\}^n$ put $\chi_e(x)=\omega^{\sum_v e_v x_v}$.

**⟨1⟩8. The $2^n$ functions $\chi_e$ are a basis of the functions
$X\to K$ with zero vertex sums** (`synth_bianchi`, `synth_inj`,
`synth_onto`). Each $\chi_e$ has zero vertex sums as
$1+\omega+\omega^2=0$. At one vertex a function with zero sum is a unique
combination of $\omega^{x}$ and $\omega^{-x}$, because $3$ is invertible.
Induct on $n$ by splitting off the last vertex.

**⟨1⟩9. A move permutes the $\chi_e$ up to powers of $\omega$**
(`phase_carry`). A permutation of four slots acts on the three splits by
$a\mapsto\pm a+t$ (`turn_affine`). Let $g$ take $v$ to $gv$ and act on the
splits at $v$ by $\varepsilon_v a+t_v$. Then
$$
\chi_e(gx)=\omega^{s_g(e)}\,\chi_{g^*e}(x),\qquad
(g^*e)_v=\varepsilon_v e_{gv},\qquad s_g(e)=\sum_v e_{gv}t_v .
$$

**⟨1⟩10. Invariance is a condition on coefficients** (`synth_invariant`,
`symm_of_gen`). By ⟨1⟩8 and ⟨1⟩9 the function $\sum_e c_e\chi_e$ is
invariant iff $c_{g^*e}=\omega^{s_g(e)}c_e$ for all $e$ and all $g$ in a
generating set. Use the generators from ⟨1⟩7.

**⟨1⟩11. The checker counts the solutions** (`dimension_eis`). Draw an arrow
from $e$ to $g^*e$ for each generator. The checker gives each $e$ a root
$r(e)$ and an exponent $t(e)$, and marks some roots as dead. It then tests
the following. Every root is its own root with exponent zero. Arrows
preserve $r$. An arrow satisfies $t(g^*e)=t(e)+s_g(e)$ unless its root is
dead. The answer is the number of roots that are not dead.

> **⟨2⟩1. The labels hold for every solution** (`label_sound`). Let $c$
> satisfy ⟨1⟩10. A label is only assigned by following an arrow from a
> labelled state. By induction on the traversal $c_e=\omega^{t(e)}c_{r(e)}$.
> A root is only marked dead after two arrows give
> $\omega^a c_r=\omega^b c_r$ with $a\ne b$. Then $c_r=0$.
>
> **⟨2⟩2. Every live root gives a solution.** Put $c_e=\omega^{t(e)}$ where
> $r(e)=r$ and zero elsewhere. The tests on the arrows say that $c$
> satisfies ⟨1⟩10.
>
> **⟨2⟩3.** By ⟨2⟩1 a solution is the combination of these with coefficients
> $c_r$. They are independent, as each is one at its own root and zero at
> the other roots.

**⟨1⟩12. The dimension over $\mathbb Q$ is the same** (`rational_dim`,
`Eis.descend`). The conditions on $f$ have rational coefficients. So
$f=a+b\,\omega$ with rational $a,b$ satisfies them iff $a$ and $b$ do. A
rational basis exists since $X$ is finite (`exists_dim`), and it is also a
basis over $K$. Dimensions are unique (`HasDim.unique`).

## The whole list

**⟨1⟩13. C1 and C2.** The checker wires up the edges of row $i$ and tests that
the result $M_i$ is a matching with the given counts (`realise`). It compares
$A_i$ and $d_i$ with the results of ⟨1⟩7 and ⟨1⟩11 (`checkRow_sound`). Apply
⟨1⟩12 and ⟨1⟩4.

**⟨1⟩14. C3** (`entries_sound`). The checker tests that the fingerprints differ
and that
$$
\sum_i \frac{24^n\,n!}{A_i}=(4n-1)!! .
$$

> **⟨2⟩1.** By ⟨1⟩6 no two rows are equivalent. So their classes are disjoint.
>
> **⟨2⟩2.** By ⟨1⟩2 the left side counts the diagrams in the union of the
> classes. By ⟨1⟩1 the right side counts all diagrams. So the classes
> cover everything (`covers`).
>
> **⟨2⟩3.** For graphs rather than diagrams use ⟨1⟩3. Up to relabelling
> every diagram has the edge counts of exactly one row (`Atlas.graph`).

**⟨1⟩15. C4** (`invariant_dim`, `Atlas.dimension`). A curvature invariant of
degree $n$ is a function $F(M,x)$ of a diagram and a choice of splits, with
zero vertex sums and $F(gM,gx)=F(M,x)$ for all $g\in W$ (`Invariant`).

> **⟨2⟩1.** The restriction $F(M_i,\cdot)$ is a curvature invariant of $M_i$.
> By ⟨1⟩14 these restrictions determine $F$.
>
> **⟨2⟩2.** Conversely extend an invariant $f$ of $M_i$ by
> $F(gM_i,x)=f(g^{-1}x)$, and by zero on the other classes. Two choices of $g$
> differ by an element of $\mathrm{Aut}(M_i)$, so $F$ is well defined.
> It has the required properties (`extend_invariant`).
>
> **⟨2⟩3.** Hence bases of the $n$-vertex invariants of all $M_i$ together
> give a basis of the whole space. Its size is $\sum_i d_i$. In particular
> any two accepted lists have the same total (`Atlas.agree`).

**⟨1⟩16. QED.** Combine ⟨1⟩13, ⟨1⟩14 and ⟨1⟩15. The program checks rows in
batches. `checkRows_append` shows that this is the same as checking the
whole list, and `complete_sound` is the statement for its output.

## Examples checked by the kernel

[Small](../../lean/Canon/QuarticCheck/Small.lean) evaluates the checker in
Lean's kernel at the first two degrees. These theorems need no compiler.

*Degree one.* The row is `1 2 8 1`. The double loop pairs slots 0, 1 and
slots 2, 3. Its eight symmetries fix split 0, and some of them exchange
splits 1 and 2. Zero sum and invariance leave the multiples of $(-2,1,1)$, so
the dimension is one. There are $24/8=3=3!!$ diagrams (`atlas_one`).

*Degree two.* The rows are `2 2 0 2 128 1`, `2 1 2 1 16 1` and
`2 0 4 0 48 1`. With $24^2\cdot 2=1152$ the classes have $9+72+24=105=7!!$
members (`atlas_two`). The three invariants are the squares of the scalar,
Ricci and Riemann tensors, so the dimension is three (`quadratic`).

*Rejected rows.* Changing the order, dimension, edge count or degree of the
first row makes `checkRow` fail (`wrong_order`, `wrong_dimension`,
`wrong_edges`, `wrong_degree`).

## Tests

[quartic_check.py](../../tests/quartic_check.py) contains an oracle that shares
no code or method with the checker or the producer.

- Through degree 3 it lists all matchings, sweeps out their orbits, lists
  every symmetry and solves the vertex and symmetry equations with rational
  elimination. The checker accepts the resulting rows. They agree with the
  Rust export up to vertex order.
- At degree 4 it recomputes both numbers of all 20 exported rows in the same
  way.
- For the total dimension it averages the character of the
  two by two Young diagram over $W$, using cycle types.

It then damages correct atlases with a fixed random seed. The cases are wrong
orders and dimensions, numbers changed by $2^{64}$, exchanged numbers,
changed edges, wrong degrees, missing rows, repeated rows and malformed
text. One case replaces a row by a relabelled copy of another row with the
same order. The total is then still right, and only the fingerprints can
detect it. Each case must fail for the stated reason. Permuting the rows
and the vertices of a correct atlas must not matter.

## What a run relies on

Each accepted run is evidence for C1 to C4 about the rows in its input. It
relies on the following beyond the theorems.

- Lean's compiler, runtime, C compiler and GMP execute `checkRows` and
  `complete` according to their definitions. This includes the native
  versions of `UInt64`, `Nat`, `Vector`, `Task` and `List.mergeSort`.
- The [command line program](../../lean/QuarticCheck.lean) reads the file
  correctly, checks every batch, joins the results and prints the totals.
  This short file has no proof.
- The operating system and the hardware work.

It does not rely on the Rust producer, on any hash being good, or on the
order of rows or vertices. The kernel only evaluates the two examples
above. All other degrees use compiled code. The checker says nothing about
the explicit bases and reductions, which
[quartic-basis](quartic.md) checks separately.

## Reproduce

```sh
cargo build --release --locked --example quartic
(cd lean && lake build Canon.QuarticCheck quartic-check)
target/release/examples/quartic export 7 > target/graphs
LEAN_NUM_THREADS=3 lean/.lake/build/bin/quartic-check 7 target/graphs
python3 tests/quartic_check.py lean/.lake/build/bin/quartic-check \
    target/release/examples/quartic
```

A row is one line of decimal numbers separated by single spaces. It holds
the degree, the upper triangle by rows with each loop counted once, the order
and the dimension. The program prints one line on success. Otherwise it
prints the reason and returns status 1.

## Completed runs

Every export was accepted in full. The matchings are the total of all orbit
sizes, which the checker compares with $(4n-1)!!$.

| Degree | Diagrams | Matchings | Curvature dimension | Wall time (s) | Processor time (s) |
|---:|---:|---:|---:|---:|---:|
| 7 | 654 | 213458046676875 | 2246 | 0.09 | 0.16 |
| 8 | 2705 | 191898783962510625 | 16396 | 0.35 | 0.97 |
| 9 | 12587 | 221643095476699771875 | 150728 | 2.20 | 6.31 |
| 10 | 67902 | 319830986772877770815625 | 1677445 | 28.51 | 83.14 |
| 11 | 417065 | 563862029680583509947946875 | 21538402 | 294.29 | 755.20 |
| 12 | 2897432 | 1192568192774434123539907640625 | 309771466 | 2961.11 | 8223.01 |

Degrees 0 to 6 were accepted as well, with 1, 1, 3, 7, 20, 56 and 187
diagrams and dimensions 1, 1, 3, 8, 26, 90 and 409.

These are single runs at revision `bf95d7f` with `LEAN_NUM_THREADS=3`, Lean
4.37.1 and a release build, on an Intel Core i7-1365U with 12 hardware
threads and 30 GiB of memory. Other jobs kept the load average between 8
and 20, so the times are upper estimates and not benchmarks. Peak memory was
280 MiB at degree 12 and at most 64 MiB before. Later revisions only add
theorems and leave the executable definitions unchanged. The degree 12 export
has 480643618 bytes and the SHA-256 digest
`06828bcba94b261b53a4af737cabf6a07c3822fd3338b881ee664e63b97d4a69`.

The character computation in the test, called as `predicted(12)`, gives the
same total dimension at every degree from 0 to 12.
