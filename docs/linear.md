# Quotients by linear equations

Some identities have three or more terms. Then no single term is a
canonical form, but the space of all sums still has a canonical basis. Give
the equations, and get that basis, the normal form of every vector, and
evidence that a reader can check against the equations alone.

```rust
use canonicalisation::linear::{Comparison, Prover, System, Vector};

// Three ways to pair four spinors, with <13><24> = <12><34> + <14><23>.
let (direct, nested, crossed) = (0, 1, 2);
let mut system = System::new(3);
system.push(&Vector::new([(crossed, 1), (direct, -1), (nested, -1)]))?;

let quotient = system.solve();
assert_eq!(quotient.dimension(), 2);
assert_eq!(quotient.normal_form(&Vector::unit(crossed))?.to_string(), "e0 + e1");
```

A larger example counts invariants of knots. There are 9,749 diagrams with
seven chords and 71,521 equations between them. The four-term relations
leave [33 dimensions](https://oeis.org/A007473), and
[14 remain](https://oeis.org/A007293) when isolated chords vanish. Both
agree with the published values.

```sh
cargo run --release --example linear -- 7
```

## Number the columns by preference

An equation eliminates its **greatest** column. A column belongs to the
basis exactly if it is not a combination of smaller columns. So put the
monomials that you want to keep first.

- A vector on the first $k$ columns has its normal form there too. If the
  numbering refines a degree or a number of derivatives, normal forms never
  raise it.
- Order, scale, duplicates and redundancy of the equations have no influence
  on the normal form.
- Coefficients are exact rational numbers of any size.

If symmetries relate the monomials, reduce each term first and then impose
the equations. [The coefficient theorem](proofs/coefficients.md) says
that nothing is lost. Whether the list of equations is complete is a
separate question, which no linear algebra can answer.

## What you can ask

| Call | Answer |
|---|---|
| `quotient.normal_form(&v)` | The representative on the basis columns |
| `quotient.rank()`, `dimension()`, `basis()` | Sizes and basis of the quotient |
| `quotient.functional(c)` | The functional that reads the coefficient of basis column `c` |
| `Prover::compare(&a, &b)` | [Evidence](#evidence-for-one-answer) for equality or inequality |
| `Prover::derive(&v)` | `v` as a combination of the original equations |
| `quotient.family(&vectors)` | Rank, independence, spanning, relations and coordinates of given vectors |

A `Family` answers whether a proposed basis is one, and converts to it. The
members need not be single columns.

### One kind of equation after another

`system.end_stage()` marks the end of a group of equations. The ranks after
every group then come from one solution, for example after cyclic symmetry,
after the Bianchi identity, and after exchanges of derivatives.

- `quotient.ranks()` lists them.
- `quotient.prefix(k)` is the quotient by the first `k` groups.
- `quotient.extend(&system)` continues with groups that were added later
  and does not solve the earlier ones again.

## Evidence for one answer

`Comparison` needs neither the solver nor a certificate.

- **Equal** gives coefficients $c_i$ with $\sum_i c_iA_i=a-b$. Add up the
  equations to check it.
- **Different** gives a functional $f$ with $A_i\cdot f=0$ for every
  equation $A_i$ and $f\cdot(a-b)=1$. No combination of equations can equal
  $a-b$ then.

`answer.check(&system, &a, &b)` does this. Constructing the `Prover` factors
a matrix once, so ask it many questions.

## Evidence for the whole quotient

A `Certificate` proves the basis, all normal forms and all ranks at once.
Checking it is much easier than solving.

1. **The rules hold.** Every equation becomes zero when each eliminated
   column is replaced by its normal form. Hence no equation relates the
   basis columns. This needs only sums of products.
2. **There are enough equations.** As many equations as rules are
   independent. Elimination modulo a 31-bit number shows this, since a
   dependency over the rationals would survive modulo every number.

Counting dimensions then gives everything else. The [proof](proofs/linear-native.md)
has the details and covers the solver as well. `verify` performs both steps
in Rust. [The Lean checker](../lean/Canon/Linear/Check.lean) works independently.
Its [acceptance theorem](proofs/linear.md) also connects the decision
to the original terms before transport. For an example that starts with
raw tensor indices see [the commutator replay](proofs/covariant.md).

```sh
cargo run --release --example linear_bench -- --write schouten 5 > target/s.linear
cargo run --release --bin canon-linear solve target/s.linear > target/s.proof
lean/.lake/build/bin/canon-linear-check target/s.linear target/s.proof
```

The last line prints `verified rank 903 dimension 42`.

### Shorter proofs

The rules are a table of the answer, so the certificate is large if the
normal forms are long. There are two ways out.

- Keep the row numbers of the independent equations. `System::solve_from_rows`
  recomputes the certificate from them and checks all other equations.
- Keep only the answers to the questions you have.

For a system that does not fit in memory, `Checker` takes the equations one
at a time.

## Command line

| `canon-linear` | Output |
|---|---|
| `solve <system>` | Certificate |
| `check <system> <proof>` | `verified rank ... dimension ...`, one number per stage |
| `rows <system>` | Independent equations as a compact proof |
| `expand <system> <rows>` | Certificate from a compact proof |
| `basis <system>` | Basis columns, one per line |
| `reduce <system> <vectors>` | Normal forms |
| `compare <system> <vectors>` | Evidence for or against each vector being zero |
| `check-answer <system> <vectors> <answer>` | `verified E equal D different` |

A failure has a nonzero exit status and no output. `check` does not keep the
system in memory.

## Files

Tokens are separated by ASCII whitespace. Indices start at zero and must
ascend within a vector. Values are `-3` or `-3/2`, never zero. Readers accept
fractions that are not reduced, and nothing else that a writer would not
produce.

```text
linear-v1 <columns> <rows> <stages>
row <n> <column> <value> ...
stage
```

`stage` ends a stage. The last record is always `stage`, and empty rows and
stages are legal. Rows are numbered through all stages.

```text
linear-proof-v1 <stages>
stage <rules>
rule <column> <n> <column> <value> ...
modulus <m>
pivots <r>
<row> <column>
```

A rule gives the value of its first column. Pivots are in elimination order,
stage by stage. The modulus is at least 2 and below $2^{31}$.

```text
linear-vectors-v1 <columns> <count>       linear-answer-v1 <count>
vector <n> <column> <value> ...           equal <n> <row> <value> ...
                                          different <n> <column> <value> ...
linear-rows-v1 <count>
<row>
```

To compare $a$ and $b$, write the vector $a-b$. There is one answer for each
vector, in the same order.

### Worked example

Four equations in two stages. The third is the sum of the first two.

```text
linear-v1 4 4 2                 linear-proof-v1 2
row 2 1 2 3 -1                  stage 2
row 2 0 1/2 2 1                 rule 2 1 0 -1/2
row 4 0 1/2 1 2 2 1 3 -1        rule 3 1 1 2
stage                           stage 1
row 2 0 -1 1 3                  rule 1 1 0 1/3
stage                           modulus 2147483647
                                pivots 3
                                1 2
                                0 3
                                3 1
```

The first stage gives $e_3=2e_1$ and $e_2=-\tfrac12e_0$. The second adds
$e_1=\tfrac13e_0$, and the rule for $e_3$ is not repeated. One dimension
remains. The functional $f=(\tfrac32,\tfrac12,-\tfrac34,1)$ vanishes on all four
equations and has $f(e_3)=1$, so $e_3\neq0$.

## How large

On one core of a laptop, 51,975 equations on 10,395 columns take 0.2 s to
solve and 0.06 s to check. 945,945 equations on 135,135 columns took 7.9 s and
1.5 GB. Lean replays the smaller proof in a few seconds. See
[the measurements](measurements/linear.md).

- **Fill** can dominate the cost. Local identities stay
  sparse. Random equations between arbitrary columns do not, and their
  normal forms are long.
- **Long coefficients** cost one more modular elimination per 62 bits, on
  the independent equations only.
- **Memory** grows with the equations and with the terms of all normal forms.
  Arrays with one entry for each column are used throughout.
- There is no time limit. The solver returns the exact answer or, for a
  system beyond its reach, does not return.
