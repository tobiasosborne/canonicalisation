# Fibonacci particles, their conjugate twin and the Jones polynomial

Take one kind of particle $\tau$. Two of them fuse to nothing or to another
$\tau$,

$$
\tau^2=1+\tau .
$$

Bring $n$ of them together. The number of ways this can end in the vacuum runs
through the Fibonacci numbers, 1, 1, 2, 3, 5, 8 from $n=2$ on. There is no way to assign each
particle a whole number of states, because $d^2=1+d$ has no integer solution. The
positive solution is the golden ratio $\varphi$.

```sh
cargo run --locked --example fibonacci
```

[Rust API](../src/fibonacci.rs) · [Example](../examples/fibonacci.rs) ·
[Structured proofs](proofs/fibonacci.md)

## Two solutions from one equation

Three particles can be fused from the left or from the right. At total charge
$\tau$ the two fusion paths give a two by two change of basis. After rescaling
the basis vectors, consistency reduces to one equation.

$$
F=\begin{pmatrix}a&1\\a&-a\end{pmatrix},\qquad a^2+a=1 .
$$

The equation has two roots. **Fibonacci** has $a=1/\varphi$ and **Yang–Lee** has
$a=-\varphi$. Both pass all 50 pentagon equations exactly. Reverse the sign in the
lower right corner and four of them fail.

Two operations look similar here, and the difference matters.

- **A change of basis** rescales the vectors. The number $a$ does not change.
- **Galois conjugation** sends $\sqrt5$ to $-\sqrt5$ in every entry. It turns one
  solution into the other.

The two normal forms satisfy the same polynomial equations over the rationals,
yet their gauge invariants differ. In the Fibonacci case one can assign
positive lengths to the basis vectors so that $F$ is an isometry. In the
Yang–Lee case an orthonormal basis would require a matrix entry of magnitude
$\varphi>1$, impossible for a unitary matrix.

```rust
use canonicalisation::fibonacci::metric::{Positivity, positivity};
use canonicalisation::fibonacci::{Species, classify, galois_conjugate, system};

let fibonacci = system(Species::Fibonacci);
let conjugate = galois_conjugate(&fibonacci)?;

let class = classify(&conjugate)?;
assert_eq!(class.species(), Some(Species::YangLee));
assert!(class.verify(&conjugate)?);

assert!(matches!(positivity(&fibonacci)?, Positivity::Positive(_)));
assert!(matches!(positivity(&conjugate)?, Positivity::Indefinite { .. }));
# Ok::<(), canonicalisation::fibonacci::FibonacciError>(())
```

`classify` accepts any consistent table and returns the change of basis to the
normal form above. `verify` checks that answer by substitution.

The table over $\mathbb Q(\sqrt5)$ is not a unitary matrix, even for Fibonacci. The
unitary one contains $\sqrt{1/\varphi}$, which is not in this field. `unitary()`
returns it over a larger field.

## Four ways to braid

Exchange two particles. Each fusion channel picks up a phase, and thirty hexagon
equations tie these phases to $F$. The solutions are the four primitive fifth roots
of unity $z$, with phases $z^2$ and $-z$.

| $z=e^{2\pi ik/5}$ | Species | Spin of $\tau$ | Central charge mod 4 |
|---|---|---|---|
| $k=1$ | Fibonacci | 3/5 | 6/5 |
| $k=2$ | Yang–Lee | 1/5 | 2/5 |
| $k=3$ | Yang–Lee | 4/5 | 18/5 |
| $k=4$ | Fibonacci | 2/5 | 14/5 |

Rows 1 and 4 are mirror images, as are rows 2 and 3.

## Knots

Close a braid of $\tau$ particles into a link. Weight each total-charge trace
by its quantum dimension and correct for the writhe. Dividing by the unknot
value $d_\tau$ gives the Jones polynomial at $t=z$ with $\sqrt t=z^3$.

```rust
use canonicalisation::fibonacci::{BraidWord, links::jones};

// The crossing i exchanges strands i and i + 1. The crossing -i undoes it.
let figure_eight = BraidWord::new(3, [1, -2, 1, -2])?;
let budget = 100;
let value = jones(&figure_eight, 1, budget)?.expect("five does not divide 1");
assert_eq!(value.to_string(), "2 - 2·φ");

// The figure eight knot is its own mirror image.
assert_eq!(jones(&figure_eight.mirror(), 1, budget)?, Some(value));
# Ok::<(), canonicalisation::fibonacci::FibonacciError>(())
```

The number of fusion paths grows like $\varphi^n$ for $n$ strands. The last
argument caps this number for each total charge. Going over the cap returns
an error. A dense matrix needs one entry for each pair of paths.

## What conjugation is good for

Does any positive power of $\sigma_1\sigma_2^{-1}$ act trivially on three
Fibonacci particles with total charge $\tau$? In an orthonormal basis this
matrix is unitary with determinant one. Its power traces stay between $-2$
and $2$. Conjugating these numbers in $\mathbb Q(\sqrt5)$ gives a useful test.

| Power | Fibonacci | Yang–Lee |
|---|---|---|
| 1 | $2-\varphi$ | $1+\varphi$ |
| 2 | $3-3\varphi$ | $3\varphi$ |
| 5 | $34-20\varphi$ | $14+20\varphi$ |
| 20 | $3336514-2062080\varphi$ | $1274434+2062080\varphi$ |

The right column starts above two and grows without bound, so the Yang–Lee
matrix has infinite order. Conjugation preserves products and the identity,
giving the same conclusion for Fibonacci. Even if a common scalar is
unobservable, the powers remain [pairwise distinct](proofs/fibonacci-projective.md).
Indeed a scalar power would have determinant one, so squaring it would
give the identity.

## What has been proved

Lean proves the classification of tables and braidings over every commutative ring
in which they make sense, the braid relations and the trace theorem for any number
of strands, and the infinite order above. The
[structured proofs](proofs/fibonacci.md) name each theorem and list the limits. Lean
does not check the Rust source. An independent Python program recomputes what the
Rust example prints:

```sh
cargo run --quiet --locked --example fibonacci -- --tables \
  | python3 tests/fibonacci_oracle.py
```
