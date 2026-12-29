# When does a symmetry force a coefficient to vanish?

Swap the two slots of an alternating tensor. On $A_{12}$ this changes
the sign. On $A_{11}$ it changes the sign and leaves the component in
place, forcing $A_{11}=0$. Which of these two things happened matters
more than the size of the symmetry group.

This is also the question behind a Fourier mode of a curvature contraction
and a class sum in a projective group algebra. You can run all three with
one checker.

```sh
cargo run --locked --example coefficients -- target/coefficients
(cd lean && lake build canon-lines-check)
lean/.lake/build/bin/canon-lines-check \
  target/coefficients/projective.lines target/coefficients/projective.forest
```

| Example | Variables | Free coordinates | What survived |
|---|---:|---:|---|
| `alternating` | 2 | 1 | The input and its representative have opposite signs |
| `repeated` | 2 | 0 | A negative symmetry fixes the input |
| `curvature` | 4 | 1 | One independent contraction for the four parallel edges |
| `untwisted` | 4 | 4 | All four Klein group elements are central |
| `projective` | 4 | 1 | Only the identity remains central |

In the last example the group still commutes. Its **basis elements** no
longer do. Writing $g=(a,b)$ and $h=(c,d)$ in $C_2\times C_2$, multiply
the basis elements by the extra factor $(-1)^{ad}$. The first two
generators then anticommute. Each nonidentity element has a partner
giving the same obstruction. The [example](../examples/coefficients.rs)
prints such a partner for every excluded class.

## Follow one certificate

Each variable is a vertex. The edge $u\to v$ with weight $p/q$ says

$$
z_v = e^{2\pi i p/q} z_u.
$$

These equations give $z_1=-z_0$ and $z_2=z_1$, followed by $z_0=z_2$.
Variable 3 is isolated.

```text
lines-v1 4 3
0 1 1 2
1 2 0 1
2 0 0 1
```

Save the block as `target/loop.lines` and ask for evidence.

```sh
cargo run --locked --bin canon-lines -- target/loop.lines > target/loop.forest
lean/.lake/build/bin/canon-lines-check target/loop.lines target/loop.forest
```

The result has a free coordinate at vertex 3. The forest produced by
the breadth-first search reads as follows.

```text
line-forest-v1 4
0 0 0 1 1
0 1 1 2 0
0 1 0 1 2
3 0 0 1 -
```

Each row holds the root, depth, phase numerator, phase denominator and
a witness. All numbering starts at zero.

- Vertex 1 uses edge 0 forward, accumulating half a turn.
- Vertex 2 uses edge 2 backwards, accumulating zero turns.
- Root 0 cites edge 1. Its equality contradicts the two accumulated
  phases, so this component vanishes.
- Root 3 has a dash for its witness. Its value can be prescribed freely.

A different spanning tree can put the conflict on a different edge.
The [checker proof](proofs/line-check.md) shows that the roots and all
surviving phases are independent of this choice.

## Pick an entry point

| Starting point | Call | Output |
|---|---|---|
| [Signed coset answer](coset.md) | `answer.coefficient_system()` | The chosen witness and all input stabiliser generators on two variables |
| [Quartic topology](quartic.md) | `topology.curvature_system()` | Explicit Fourier equations before pairing complex conjugates |
| [Pointed module](fusion.md) | `module.inertia()?` | Loops indexed by source and degree, with conjugation equations |
| Two modules over the same action and associator | `left.relative_inertia(&right)?` | Equations for the difference of the two composition tables |
| Original phase equations | `lines::System::new(n, relations)?` | An arbitrary directed multigraph with exact rational turns |

The first two calls return a `lines::System`. The next two expose one
through `system()` and also provide `centre()?` to recover class sums
and commutator witnesses. For a single module, this ordinary algebra
centre requires a trivial ambient associator. The relative version
works when the same twist cancels from both tables. An equal centre
dimension alone does not classify modules. Use `compare_by_stabilisers`
for the gauge question.

Call `system.solve()?` for a certificate and `solution.coordinate(i)?`
to query one variable. An answer `Some((j, p))` means the variable is
the $j$th independent coordinate multiplied by phase $p$. Its root
vertex is `solution.roots()[j]`. An answer `None` is a forced zero.
An error conveys no such verdict.

## Where the method stops

Use the compact [rational curvature basis](quartic-index.md) for repeated
atlas queries. The explicit phase graph is useful for independent inspection.
A three-term equation in the original coordinates requires either a
change of basis, as in curvature, or [sparse linear elimination](../src/linear.rs).

The CLI takes ASCII decimal tokens. Each phase is a reduced fraction in
$[0,1)$ with unsigned 64-bit numerator and denominator. `canon-lines`
defaults to a million variables. Supply the limit as a second argument
to change it. The Lean checker takes the caller's equations and an
untrusted forest as separate inputs. It proves properties of those
equations after decoding. A producer's translation from a higher-level
problem needs its own justification.

[Mathematical proof](proofs/line-check.md) ·
[Scalar quotients](proofs/lines.md) · [Twisted centres](proofs/inertia.md) ·
[Rust API](../src/lines.rs) ·
[Independent elimination tests](../tests/line_replay.py)
