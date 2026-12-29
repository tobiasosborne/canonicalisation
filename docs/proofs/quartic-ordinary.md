# Certifying bases of single contractions

**Module** [Canon.Quartic.OrdinaryAtlas](../../lean/Canon/Quartic/OrdinaryAtlas.lean).
Local names below are in `Canon.Quartic.Ordinary`. The program is
`quartic-ordinary`, with its parser in
[OrdinaryReplay](../../lean/Canon/Quartic/OrdinaryReplay.lean). The producer is
[ordinary.rs](../../src/quartic/monomial/ordinary.rs). Contractions, the
relations R1 to R4 and signed invariant functions are those of
[compact bases](quartic-compact.md). Diagrams, moves and labels come from the
[atlas checker](quartic-check.md).

A row gives a diagram $M$ with $n$ vertices, its symmetry order $A$, a
dimension $d$ and $d$ *words* $s$ with $0\le s<2^n$. This is the output of
`quartic ordinary-basis N`. The word $s$ names one contraction $M_s$. It reads
the slots at $v$ as $acdb$ if digit $v$ of $s$ is set, and as $abcd$ otherwise
(`contraction`, `point`). So a basis element is one term with coefficient one.

## Statement

**Prove in Lean** that the following hold if every row is accepted and the
coverage test succeeds (`complete_sound`).

- **O1** Row $i$ wires up a diagram $M_i$ with symmetry order $A_i$, and every
  contraction is equivalent to exactly one $M_i$ (`Complete`).
- **O2** For any rational numbers $q_{is}$ exactly one functional that respects
  the curvature relations takes the value $q_{is}$ on word $s$ of row $i$
  (`Complete.basis`). So the listed contractions are a basis.
- **O3** Every contraction is a unique rational combination of the listed ones
  modulo the relations (`Complete.reduce`).
- **O4** Different entries of the file name different matchings
  (`Complete.word_inj`), and their number is the dimension of the space
  (`Complete.dimension`).

**Prove on paper** the following about the algorithms.

- **O5** Every diagram has a set of $d$ words that is independent modulo two.
  The producer finds the first one in lexicographic order.
- **O6** For words from O5 all coefficients in O3 have odd denominators.
- **O7** The checker accepts a set of $d$ words along a correctly described
  diagram exactly when it is independent modulo two.
- **O8** `OrdinaryBasis::solve` returns the exact coefficients or an error.

*The choice differs from* `monomials`. That command selects the first words
independent over $\mathbb Q$. At the diagram with four parallel edges it selects
$R_{abcd}R_{abcd}$, whose value is even on every integral invariant function.
The new choice is the crossed contraction, and the square is $-2$ times it. The
checker rejects correct rational bases of the first kind.

## Integral functions on one diagram

Fix $M$. Let $V$ be its space of rational signed invariant functions $f$ on
$(\mathbb Z/3)^n$, with $\dim V=d$. Then $f(x)$ is the value of $M_x$. Let
$\omega^2+\omega+1=0$ and $\chi_e(x)=\omega^{\sum_ve_vx_v}$, where $e_v=-1$ if
digit $v$ of the word $e$ is set and $e_v=1$ otherwise. The atlas labels give each
word a root $\rho(e)$ and an exponent $t(e)$. Some roots are dead. Let
$\bar r=2^n-1-r$ and let $|e|$ be the number of set digits.

**⟨1⟩1. Each root $r$ that is not dead gives two integral functions in $V$**
(`orbit_riemann`, `riemann_split`). Put
$$
F_r=\sum_{\rho(e)=r}(-1)^{|e|}\omega^{t(e)}\chi_e=A_r+B_r\,\omega .
$$

> **⟨2⟩1.** $F_r$ is signed invariant with values in $\mathbb Z[\omega]$. This is
> ⟨1⟩2 of the [compact proof](quartic-compact.md).
>
> **⟨2⟩2.** The relations have rational coefficients. So the components $A_r$
> and $B_r$ are in $V$, and their values are integers.

**⟨1⟩2. The values modulo two at all $2^n$ words come from one packed transform**
(`gather_stores`, `transform_stores`). Store the parities of $a$ and $b$ in
$a+b\omega$ as two bit strings indexed by words.

> **⟨2⟩1.** The signs do not matter. The parities of $1,\omega,\omega^2=-1-\omega$
> are $(1,0),(0,1),(1,1)$. So $a$ is odd unless $t=1$, and $b$ is odd unless
> $t=0$ (`digit_pow`, `gather_testBit`).
>
> **⟨2⟩2.** Treat one vertex at a time. Let $p$ and $q$ be the entries with digit
> zero and one there. The new entries are $p+q$ for the choice $x_v=0$ and
> $\omega p+\omega^2q$ for $x_v=1$. With parities $(p_a,p_b)$ and $(q_a,q_b)$ they
> are $(p_a+q_a,\;p_b+q_b)$ and $(p_b+q_a+q_b,\;p_a+p_b+q_a)$ modulo two
> (`Digit`, `level`).
>
> **⟨2⟩3.** Induct on the vertices. After $k$ steps the entry at $z$ is the sum
> over the first $k$ digits of the frequency, with the choices given by the
> first $k$ digits of $z$. After $n$ steps it is the value at the word $z$.
> Shifts, masks and exclusive ors do one step for all entries together.

## The checker

`checkRow` wires up the diagram and finds its symmetries and labels as in the
atlas checker. It compares the order, the dimension and the length of the list.
Then it runs `independent`:

1. Reject repeated words and words above $2^n-1$. Let $K$ be the set of claimed
   words (`select`).
2. For each root $r$ that is not dead and has $r\le\rho(\bar r)$ compute the bit
   strings of $A_r$ and $B_r$ by ⟨1⟩2 and clear all bits outside $K$.
3. Reduce each string by the stored ones. While the leading bit $s$ of the
   string has a stored row, add that row. Store a nonzero remainder under its
   leading bit (`insert`, `pivots`).
4. Accept if a row is stored under every word in $K$.

**⟨1⟩3. A stored row gives a function in $V$** (`insert_stored`,
`pivots_stored`). For each stored string there is $f\in V$ with integral values on
$K$ whose parities are the bits of the string. The leading bit is the index of
the row.

> **⟨2⟩1.** The strings from step 2 have this property by ⟨1⟩1 and ⟨1⟩2.
>
> **⟨2⟩2.** The sum of two functions in $V$ is in $V$, and its parities are the
> exclusive or (`Shadow.xor`). Clearing bits outside $K$ does not change the
> condition.

**⟨1⟩4. Triangular residues imply independence over $\mathbb Q$**
(`triangular_integral`, `triangular_free`). Let $V_{ij}$ be a square integral
matrix indexed by distinct numbers $s_i$. Let $m>1$, $V_{ii}\equiv1$ and
$V_{ij}\equiv0$ modulo $m$ for $s_i<s_j$. Then $\sum_ia_iV_{ij}=0$ for all $j$ with
rational $a_i$ implies $a=0$.

> **⟨2⟩1.** Multiply by a common denominator (`clear_denominators`). So let the
> $a_i$ be integers.
>
> **⟨2⟩2.** All $a_i$ are divisible by $m$. Induct from the largest $s_j$ down. In
> column $j$ the terms with $s_i<s_j$ vanish modulo $m$, and those with $s_i>s_j$
> vanish by induction. What remains is $a_j\equiv0$.
>
> **⟨2⟩3.** Divide all $a_i$ by $m$ and repeat. So $a_i$ is divisible by every
> power of $m$, hence zero.

**⟨1⟩5. An accepted row has a basis along its diagram** (`checkRow_sound`).

> **⟨2⟩1.** Take the function $f_s$ from ⟨1⟩3 for each $s\in K$. Its value at $s$ is
> odd, and its value at a larger word in $K$ is even.
>
> **⟨2⟩2.** By ⟨1⟩4 with $m=2$ the $f_s$ are independent. Their number is
> $d=\dim V$, which ⟨1⟩3 of the compact proof gives. So they are a basis of $V$.
>
> **⟨2⟩3.** The square matrix of their values on $K$ is invertible. Hence the
> values on $K$ can be prescribed and determine the function in $V$
> (`coordinates_of_residues`, `stored_coordinates`, `independent_basis`).

Step 2 leaves out roots with $r>\rho(\bar r)$. No proof of soundness needs them.

**⟨1⟩6. O1 to O4** (`glue_coordinates`, `complete_of_entries`). Steps ⟨1⟩7 to ⟨1⟩11
of the compact proof extend coordinates along each $M_i$ to coordinates for all
functionals that respect R1 to R4. They use only that a family of linear
functionals gives coordinates on each $V_i$. Here the family is evaluation at
the listed words. If two entries named one matching, no functional could take
the values one and zero on them. This contradicts O2 and proves the first half
of O4.

**⟨1⟩7. Files** (`checkRows_append`, `checkLines_sound`, `accepted`). If all lines
pass, then all lines parse, and the parsed rows satisfy ⟨1⟩5. With the coverage
test O1 to O4 follow. QED for the Lean part.

## Existence of the words

**⟨1⟩8. The functions $A_r$, $B_r$ from step 2 span $d$ dimensions modulo two on the
$2^n$ words.** Work over $\mathbb F_4=\mathbb F_2[\omega]$.

> **⟨2⟩1.** The matrix $\chi_e(x)$ for $x\in\{0,1\}^n$ is the $n$-th tensor power of
> $\begin{pmatrix}1&\omega\\1&\omega^2\end{pmatrix}$. The determinant
> $\omega^2-\omega$ is one in $\mathbb F_4$. So the matrix is invertible.
>
> **⟨2⟩2.** The $F_r$ have disjoint sets of frequencies and unit coefficients. So
> all $F_r$ with $r$ not dead are independent over $\mathbb F_4$. Their number is
> $d$ by ⟨1⟩3 of the compact proof.
>
> **⟨2⟩3.** Conjugation exchanges $\chi_e$ and $\chi_{\bar e}$. So $\overline{F_r}$ is
> $\pm$ a power of $\omega$ times $F_p$ for $p=\rho(\bar r)$. As
> $\overline{F_r}=A_r+B_r\omega^2$, the pairs $\{A_r,B_r\}$ and
> $\{F_r,\overline{F_r}\}$ have the same span over $\mathbb F_4$. So the roots with
> $r\le p$ give the same span as all roots.
>
> **⟨2⟩4.** Bit strings that span $d$ dimensions over $\mathbb F_4$ span $d$
> dimensions over $\mathbb F_2$.
>
> If $p=r$, the two strings span one dimension. Then
> $\overline{F_r}=\omega^kF_r$ modulo two, and $\omega^{2k}F_r$ is its own conjugate.
> So $F_r$ is a bit string times a power of $\omega$. The producer inserts one
> digit that is not zero, and the checker inserts both.

**⟨1⟩9. O5.** The producer eliminates all $2^n$ columns and stores rows by their
least set bit. A column holds a leading bit exactly when it is not in the span of
the columns before it. By ⟨1⟩8 there are $d$ such columns. These are the first
independent ones in lexicographic order.

**⟨1⟩10. A set of $d$ words is independent modulo two iff its matrix in a basis
from O5 has a determinant with odd numerator and denominator.** By ⟨1⟩8 choose $d$
functions $g_1,\dots,g_d$ among the $A_r$ and $B_r$ that are independent modulo two.
They are a basis of $V$ by ⟨1⟩3 and ⟨1⟩4. For a set $K$ put $D(K)=\det(g_i(s))_{s\in K}$.
Then $K$ is independent modulo two iff $D(K)$ is odd. If $B$ is the set from O5,
the matrix that expresses $K$ in $B$ has determinant $D(K)/D(B)$, and $D(B)$ is
odd. The tests use this form.

**⟨1⟩11. O6.** The coefficients $c_s$ of $M_x$ solve
$\sum_{s\in B}c_s\,g_i(s)=g_i(x)$ for all $i$. All entries are integers and $D(B)$
is odd. Use Cramer's rule.

**⟨1⟩12. O7.** The strings that the checker inserts span $d$ dimensions by ⟨1⟩8.
After clearing the bits outside $K$ they still span $d=|K|$ dimensions iff $K$ is
independent modulo two. Then and only then every word in $K$ holds a leading bit.
Each reduction lowers the leading bit, so $2^n$ steps are enough. QED for O5 to O7.

## Exact coefficients

`OrdinaryBasis::solve` receives the integral coordinates $v$ of a contraction on the
elements of the [compact basis](quartic-compact.md). It has the matrix $B$ whose
columns are the coordinates of the chosen words. Let $C$ be the inverse of $B$ modulo
two.

**⟨1⟩13. $B$ is integral and $\det B$ is odd.** Row by row, $B$ contains the values of
these functions at the chosen words.

> **⟨2⟩1.** For $p=\rho(\bar r)>r$ the elements $(r,1,0)$ and $(r,\omega,0)$ have the
> coordinates $A_r(x)$ and $B_r(x)$ of $M_x$. Indeed the part of $f\in V$ at $r$ and $p$
> is $\mathrm{Tr}(cF_r)=\mathrm{Tr}(c)A_r+\mathrm{Tr}(\omega c)B_r$, where $c$ is its
> coefficient at $r$. The values of $f$ on the two elements are $\mathrm{Tr}(c)$ and
> $\mathrm{Tr}(\omega c)$.
>
> **⟨2⟩2.** For $p=r$ the element $(r,\lambda,1)$ has the coordinate
> $\lambda^{-1}F_r(x)$ by the same argument. It is rational. Here $\lambda$ is a power
> of $\omega$, or that times $1+2\omega$. If $c(1+2\omega)\in\mathbb Z[\omega]$ with $c$
> rational, then $c\in\mathbb Z$. So the coordinate is an integer. As
> $1+2\omega\equiv1$, it is a power of $\omega$ times $F_r(x)$ modulo two.
>
> **⟨2⟩3.** By ⟨1⟩8 these $d$ functions are independent modulo two on all words, and by
> ⟨1⟩9 they stay so on the chosen ones.

**⟨1⟩14. Digits.** Put $r_0=v$. For $k=0,1,\dots$ let $y_k\in\{0,1\}^d$ be
$Cr_k$ modulo two and $r_{k+1}=(r_k-By_k)/2$. By induction $r_k$ is integral and
$$
v=B\sum_{j<k}2^jy_j+2^kr_k .
$$
So $\sum_{j<k}2^jy_j$ agrees with the solution $y=B^{-1}v$ modulo $2^k$. The
residues satisfy $|r_{k+1}|\le(|r_k|+d\max|B|)/2$, so they stay below
$\max(|v|,d\max|B|)$ and fit 64 bits.

**⟨1⟩15. Fractions.** Take $126$ digits. If an entry of $y$ is $a/b$ with
$|a|<2^{62}$ and $0<b\le2^{63}$, then $2\cdot2^{62}\cdot2^{63}\le2^{126}$. The
extended Euclidean algorithm on $2^{126}$ and the residue finds $a/b$ at the first
remainder below $2^{62}$.

**⟨1⟩16. O8.** The code multiplies all fractions by a common denominator and checks
$By=v$ in integers with overflow tests. $B$ is invertible, so a vector that passes
is the solution. Otherwise `solve` returns `Overflow`. The bound in ⟨1⟩15 is
therefore needed for success and not for correctness. QED.

**Cost.** One diagram needs $O(d\,n\,2^n/64)$ word operations for the transforms
and $O(d^2\,2^n/64)$ for the elimination. The solver stores $d^2$ integers of 32
bits. The selection alone does not need this matrix.

## Checked by the kernel

These cases need no compiled code.

- [OrdinarySmall](../../lean/Canon/Quartic/OrdinarySmall.lean). The row `1 2 8 1 1`
  is a basis at degree one (`basis_one`). By hand: the diagram joins slot $a$ to
  $b$ and $c$ to $d$. Word $0$ is $R_{aabb}=0$. Word $1$ is $\pm R_{abab}$, the scalar
  curvature. Word $0$ is rejected (`zero_word`). So are a word that is too large, a
  missing and a repeated word, a wrong dimension, a wrong order, a missing diagram
  and a repeated diagram.
- [OrdinarySquares](../../lean/Canon/Quartic/OrdinarySquares.lean). One contraction
  for each of the three diagrams is a basis at degree two (`basis_two`). The
  square $R_{abcd}R_{abcd}$ is rejected (`even_word`).

## Tests

[quartic_ordinary.py](../../tests/quartic_ordinary.py) uses the oracle of
[quartic_compact.py](../../tests/quartic_compact.py). It knows R1 to R4 and no
frequency, symmetry group or label.

- At degrees 1 to 3 it expands every set of $d$ words of every diagram in the
  exported words and computes the determinant. There are 17 sets with an odd
  determinant, 10 with a nonzero even one and 63 with determinant zero. The checker
  accepts the 17 and rejects the other 73, as O7 predicts.
- It accepts exports through degree 7, also with rows and words in random order.
- At degrees 1 to 6 it damages rows with a fixed seed. It changes orders, edges,
  degrees and dimensions. It repeats, drops and adds words and uses words that are
  too large or negative. It replaces a word by a smaller one that the producer
  skipped, which is dependent modulo two by ⟨1⟩9. It drops and repeats rows and
  breaks the text. Each case must fail for the stated reason. With the 73 sets
  above these are 955 files.

[quartic_ordinary.rs](../../tests/quartic_ordinary.rs) tests the producer and the
solver.

- An oracle that imposes the relations on matchings confirms the coefficients
  through degree 3 (degree 2 in debug builds).
- Through degree 7 every one of the $2^n$ words expands with odd denominators
  (degree 5 in debug builds).
- Through degree 8 the chosen columns also have full rank modulo another prime
  (degree 6 in debug builds).

## What a run relies on

An accepted run is evidence for O1 to O4 about its input. Beyond the theorems it
relies on Lean's compiler, runtime, C compiler and GMP, on the loop `stream` that
reads the file and joins the batches, on the parser `parse` reading the format as
described, and on the operating system and hardware. It does not rely on the
producer. The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound`.

O5 to O8 are not proved in Lean. The Rust code and its coefficients are covered by
the paper proofs and the tests. The link from R1 to R4 to tensors on a manifold is
discussed at the end of the [compact proof](quartic-compact.md).

## Reproduce

```sh
cargo build --release --locked --example quartic
(cd lean && lake build quartic-ordinary Canon.Quartic.OrdinarySquares)
target/release/examples/quartic ordinary-basis 9 > target/ordinary
LEAN_NUM_THREADS=2 lean/.lake/build/bin/quartic-ordinary 9 target/ordinary
python3 tests/quartic_ordinary.py lean/.lake/build/bin/quartic-ordinary \
    target/release/examples/quartic
cargo test --release --locked --test quartic_ordinary
```

The program reads standard input when no file is given. It prints one line on
success. Otherwise it prints the reason with the line number and returns status 1.

## Completed runs

Each export was accepted in full, with `LEAN_NUM_THREADS=2`.

| Degree | Diagrams | Contractions | Wall time (s) | Processor time (s) | Peak memory (MiB) | Runs |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 654 | 2,246 | 0.18 to 0.22 | 0.25 | 14 | 3 |
| 8 | 2,705 | 16,396 | 0.96 to 1.26 | 1.55 to 1.57 | 16 | 3 |
| 9 | 12,587 | 150,728 | 6.50 to 7.97 | 11.62 to 14.01 | 17 | 3 |
| 10 | 67,902 | 1,677,445 | 84.65 | 149.04 | 26 | 1 |

Degrees 0 to 6 were accepted as well. An earlier run at degree 9 took 13.33 s of wall
time and 22.10 s of processor time while the load was higher.

All runs used the same binary, built from the modules at revision `cec2e00`. The input
at degree 10 had 14,709,727 bytes and SHA-256
`f9c09978f8d7a9cc5f41d81c8545af9eef6d802dfa8679bf73d81e67b0393cb2`. The producer wrote
the same bytes in 3.33 s and later in 6.68 s. It wrote degree 9 in 0.37 to 0.68 s.

On the same degree 7 file the older `quartic-basis --ordinary` took 9.94 s and 9.49 s of
processor time in one run. It checks an exact rational inverse, so it also accepts
bases with an even determinant.

The host was a laptop with an Intel Core i7-1365U, 12 hardware threads, 30 GiB of memory
and Lean 4.37.1. Other jobs kept the load average between 14 and 20. These are
observations under load and not benchmarks.

The [larger runs](../measurements/atlas-join.md#a-second-basis-of-ordinary-contractions)
extend the ordinary replay through degree 12, including the basis of
309,771,466 single contractions. They used separate builds and thread
counts from those in the table above.
