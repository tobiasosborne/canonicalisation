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

Three particles can be fused from the left or from the right. The change of basis
is a two by two matrix, and consistency fixes it up to a rescaling of basis vectors:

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

Algebra cannot tell the two theories apart, since every equation with rational
coefficients holds in both or in neither. Positivity can. Fibonacci has basis
vectors of positive length that make $F$ an isometry. In Yang–Lee an entry of any
such matrix would have to be larger than one.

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

Close a braid of $\tau$ particles into a link and take the trace. After a correction
for twisting, the result depends only on the link. It is the Jones polynomial at
$t=z$.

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

The work grows with the number of fusion paths, about $1.618^n$ for $n$ strands. The
last argument caps it. A request beyond the cap returns an error.

## What conjugation is good for

Does some power of the braid $\sigma_1\sigma_2^{-1}$ act trivially on three Fibonacci
particles? Its matrix is unitary, so the traces of its powers stay between $-2$
and $2$, and looking at them settles nothing. Conjugate them:

| Power | Fibonacci | Yang–Lee |
|---|---|---|
| 1 | $2-\varphi$ | $1+\varphi$ |
| 2 | $3-3\varphi$ | $3\varphi$ |
| 5 | $34-20\varphi$ | $14+20\varphi$ |
| 20 | $3336514-2062080\varphi$ | $1274434+2062080\varphi$ |

The right column grows without bound, while the identity has trace 2. So no
power is trivial in Yang–Lee. Conjugation respects products, and the same is true
for Fibonacci.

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
