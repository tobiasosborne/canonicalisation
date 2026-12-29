# Checking signed agreement with SymPy

The [reproduction script](../../benches/sympy_replay.py) compares
SymPy's `tensor_can.canonicalize` with the [typed tensor checker](../proofs/tensor-replay.md).
It uses the common fragment of one index type, commuting kinds, declared
slot groups, optional signed metric and free names before the dummy ends.
Each word is a permutation of all the labels. Two extra points implement
the sign in the SymPy call. Ordered products and repeated fixed components
are outside this experiment.

| Cases | Identical sign and word | Both zero | Different words, signed relation verified |
|---|---:|---:|---:|
| 60 closed | 40 | 20 | 0 |
| 120 with free names | 87 | 19 | 14 |

Each row of the [record](sympy-replay.csv) gives one input.
All 180 Rust fast answers agree with complete coset replay from the same
typed input. For zeros the SymPy API returns only the zero, so the shared
claim there is cancellation. Of the 141 nonzero results, 127 give the
same signed word directly. The remaining 14 have different representatives
in a common signed orbit, including the first such case `open_2`.

**Given** a checked input $x$ with answer $(s,c)$, a SymPy result $(t,y)$
with $t≠0$, and the same frame and declarations.

**Claim.** Replaying the result as a new input decides the signed relation.

**⟨1⟩1.** Keep the declarations and ordered list of kinds. Replace the
label word by $y$. Obtain and independently check a fresh certificate
with answer $(u,d)$. This uses the same generators since they depend
only on the frame.

**⟨1⟩2.** Require $d=c$ and $t u=s$. By
[`Tensor.Verified.written_iff`](../../lean/Canon/TensorSemantics.lean),
these equalities are equivalent to a derivation of sign $t$ between
the two written products, with $-1$ encoded as true. The check would
fail for a change of sign alone, a zero disagreement, or a different orbit. QED.

The 60 closed inputs use five seeded notations of each conventional
benchmark with at most sixteen slots, including curvature, field,
vector and antisymmetric contractions. The 120 further inputs use seed
14702, two or four free names, one of six group templates and all three
metric conventions. These are comparison tests. No timing ratio or
general claim about either solver follows. The Python conversion is
part of the experimental harness.

## Reproduction

Python 3.12.3 with SymPy 1.12, Rust release profile, Lean 4.37.1.
SymPy is optional and is never imported by the core build or `make check`.

```sh
cargo build --release --locked --bin canon-tensor
(cd lean && lake build canon-tensor-check)
python3 benches/sympy_replay.py target/release/canon-tensor lean/.lake/build/bin/canon-tensor-check
```

A budget failure, replay failure or disagreement stops the script.
There were 194 accepted proofs, one per input plus one for each
distinct alternative representative.
