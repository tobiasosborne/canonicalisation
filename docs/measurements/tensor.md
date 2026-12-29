# Tensor monomials, with SymPy for comparison

Of 491 completed timed calls to SymPy 1.12, 324 returned the same signed
word as `canon-tensor` and 167 gave a common zero. Five further calls hit
the time limit. Compare how the times grow more than single ratios. The
timings compare compiled Rust with interpreted Python on a busy laptop.

## Is it the same problem?

SymPy's `tensor_can.canonicalize` takes a permutation, the symmetry of the
metric and strong generators for each tensor. It returns zero, or a sign and
a word.

| | SymPy | `canonicalise` | `certify` |
|---|:---:|:---:|:---:|
| Sign, or zero | yes | yes | yes |
| Canonical word | yes | yes | yes |
| Where each slot and factor went | | yes | yes |
| Generators and order of all symmetries | | yes | yes |
| Evidence for a separate checker | | | yes |

- **Without free indices** both return the least word in the same order of
  labels. Words and signs have to be equal.
- **With free indices** the two words can differ. The scripts for this page
  then compare only whether the answers are zero, and do not show that the
  words belong to the same class. The [signed replay](sympy-replay.md) does so.
  It found 14 different words among 120 inputs with free names, and Lean
  verified the signed relation for each of them.
- Ordered factors, named components and equal scalars without slots are left
  out. The comparison has one index type.

Both programs also ran on 4,500 random products with up to 16 slots, and
again on a random rewriting of each. They agreed on zero in all 9,000 runs,
and on word and sign in all 2,148 without free indices. With free
indices the words differed in 144 of 6,852 runs, for which nothing but zero
was compared. Neither program's result depended on the notation, and the
signs of the two notations were related as the rules demand.

## Time for one call

Medians in milliseconds. Every case has five notations, which apply random
rules to one product. Neither side counts the preparation of the slot groups.

- **`canonicalise` and `certify`** have five batches for each notation and a
  budget of 200,000 nodes. The time of the first call sets the number of calls
  in a batch, aiming at 2 ms. Later calls are often faster, so 53 percent of
  the batches were shorter, and the shortest took 0.03 ms.
- **SymPy** has three calls for each notation, 15 in all. A case ends early
  if a call takes 20 s, or once its calls add up to 20 s. The number of calls
  is in brackets if there are fewer. A median of two calls says little.

† marks a case in which some notations ran out of nodes. An empty field
under `certify` means that all of them did.

| Case | Zero | `canonicalise` | SymPy | Ratio | `certify` |
|---|:---:|---:|---:|---:|---:|
| `riemann_2` |  | 0.055 | 1.33 | 24 | 0.295 |
| `riemann_4` | 0 | 0.039 | 1.45 | 38 | 1.17 |
| `riemann_8` | 0 | 0.051 | 5.33 | 104 | 4.20 |
| `riemann_16` | 0 | 0.097 | 30.0 | 309 | 51.4 |
| `riemann_24` |  | 0.213 | 226 | 1,063 |  |
| `riemann_48` |  | 0.928 | 2,521 (9) | 2,716 |  |
| `riemann_100` | 0 | 18.3 | 13,777 (2) | 753 |  |
| `riemann_free_8` | 0 | 0.055 | 7.97 | 146 | 3.22 |
| `riemann_squares_2` |  | 0.464 | 5.88 | 13 | 1.16 |
| `riemann_squares_4` |  | 2.04 | 55.3 | 27 | 4.19 |
| `riemann_squares_8` |  | 8.13 | 911 | 112 | 18.4 |
| `riemann_ring_8` |  | 0.403 | 36.7 | 91 | 4.08 |
| `field_squares_4` |  | 0.098 | 7.33 | 75 | 0.621 |
| `field_squares_8` |  | 0.381 | 297 | 779 | 2.41 |
| `field_squares_16` |  | 1.67 | > 20,000 (1) |  | 12.0 |
| `field_ring_8` |  | 0.037 | 5.65 | 153 | 0.589 |
| `field_ring_9` | 0 | 0.043 | 8.53 | 198 | 0.734 |
| `field_ring_32` |  | 0.217 | 183 | 844 | 10.2 |
| `field_ring_33` | 0 | 0.266 | 214 | 805 | 10.7 |
| `spinors_4` |  | 0.064 | 2.00 | 31 | 0.430 |
| `spinors_16` |  | 0.864 | > 20,000 (1) |  | 7.52 |
| `spinors_zero_4` | 0 | 0.054 | 0.515 | 10 | 0.396 |
| `spinors_zero_16` | 0 | 0.785 | 14.7 | 19 | 6.98 |
| `petersen_f` | 0 | 0.144 | 243 | 1,691 | 2.60 |
| `petersen_d` |  | 0.140 | 257 | 1,837 | 2.41 |
| `cube_f` |  | 0.087 | 21.3 | 246 | 1.57 |
| `prism_d_16` |  | 0.590 | 1,031 | 1,748 | 70.7 † |
| `hypercube_4` |  | 0.401 | > 20,000 (1) |  |  |
| `vectors_6` |  | 0.062 | 34.2 | 550 | 0.658 |
| `vectors_8` |  | 0.098 | 1,090 | 11,074 | 1.17 |
| `vectors_zero_6` | 0 | 0.062 | 26.1 | 420 | 0.711 |
| `epsilon_6` |  | 0.008 | 44.0 | 5,367 | 0.337 |
| `epsilon_zero_6` | 0 | 0.008 | 29.5 | 3,585 | 0.330 |
| `epsilon_16` |  | 0.022 | > 20,000 (1) |  | 2.83 |
| `chern_simons_11` |  | 0.020 | > 20,000 (1) |  |  |
| `symmetric4_12` |  | 0.167 | 44.9 | 269 | 70.7 |
| `symmetric6_6` |  | 0.046 | 25.5 | 557 | 123 |
| `symmetric8_4` |  | 0.046 | 17.1 | 374 | 28.0 |
| `symmetric8_6` |  | 0.072 | 305 | 4,231 |  |

Raw samples are in nanoseconds, for [`canonicalise` and
`certify`](tensor-calls.csv) and for [SymPy](tensor-sympy.csv).

| Case | Product |
|---|---|
| `riemann_n` | A random contraction of $n$ curvature tensors. `free` has four free indices, `ring` is a closed chain with two lines per link. |
| `riemann_squares_n`, `field_squares_n` | $n$ separate squares such as $F_{ab}F^{ab}$ |
| `field_ring_n` | The trace of $n$ antisymmetric matrices. It vanishes if $n$ is odd. |
| `spinors_n` | $n$ separate $ψ^αψ_α$ with an antisymmetric metric. They vanish for even $ψ$. |
| `petersen`, `cube`, `prism`, `hypercube` | One tensor on each vertex of a graph, antisymmetric for `f` and symmetric for `d` and `hypercube_4` |
| `vectors_r` | A symmetric tensor of rank $r$ with the same vector in each slot, or an antisymmetric one for `zero` |
| `epsilon_r` | $ε_{a…}ε^{a…}$ of rank $r$, or $ε$ with a symmetric tensor for `zero` |
| `chern_simons_11` | $ε_{11}F_4F_4C_3$ |
| `symmetricr_n` | A random contraction of $n$ symmetric tensors of rank $r$ |

## Certificates

Medians of three new processes for each program, with times in milliseconds
and peak memory in KiB. The budget was a million nodes. Lean
reads the tensors, builds the action itself and accepted every certificate.
[Raw samples](tensor-processes.csv) are in microseconds and KiB.

| Case | Nodes | Bytes | Rust, ms | Lean, ms | Rust, KiB | Lean, KiB |
|---|---:|---:|---:|---:|---:|---:|
| `riemann_4` | 24 | 1,499 | 3.9 | 24.7 | 3,080 | 12,632 |
| `riemann_8` | 84 | 4,676 | 7.0 | 331 | 3,760 | 16,664 |
| `riemann_16` | 217 | 13,189 | 57.9 | 7,292 | 7,264 | 59,532 |
| `riemann_free_8` | 38 | 3,514 | 8.7 | 263 | 3,612 | 14,636 |
| `field_ring_8` | 17 | 1,523 | 5.6 | 45.5 | 3,168 | 12,544 |
| `field_squares_8` | 33 | 7,020 | 11.3 | 484 | 3,936 | 14,632 |
| `spinors_4` | 12 | 991 | 5.1 | 17.9 | 3,044 | 12,592 |
| `petersen_f` | 137 | 5,475 | 10.5 | 500 | 3,760 | 16,780 |
| `petersen_d` | 137 | 5,283 | 10.3 | 502 | 3,748 | 16,724 |
| `epsilon_6` | 17 | 1,300 | 5.4 | 24.3 | 3,096 | 12,624 |
| `vectors_8` | 23 | 2,321 | 6.5 | 54.8 | 3,008 | 12,600 |
| `symmetric6_6` | 308 | 9,141 | 201 | 2,355 | 4,536 | 26,728 |

Evidence is the expensive part. It took 32 s to replay
[`chern_simons.tensor`](../../examples/chern_simons.tensor), whose answer
takes 0.02 ms. For that file, the 200,000-node certificate budget failed.
A budget of one million produced 380,676 bytes with 29,405 search records.
Lean decoded the same factors as the fast solver.
Two larger certificates, for `riemann_24` and `hypercube_4`,
did not finish within 55 s and 100 s. No certificate for `riemann_48` was
found with three million nodes.

## Limits of this comparison

- The products are few and chosen by hand. Random contractions are easy for a
  search that starts from local differences.
- The first version of the search failed on `symmetric8_6`, which SymPy
  solves in 0.2 s. Tensors with all slot permutations now have their own
  rule. Large groups of another kind still use the general search.
- Hard regular graphs were not tried. Both methods can take exponential time.
- xPerm, Cadabra and Redberry were not installed and are not compared.

## Reproduction

The machine was an Intel Core i7-1365U (10 cores, 12 threads) with Linux
7.0.0-44-generic x86_64. Tools were Rust 1.99.1, Lean 4.37.1, Python 3.12.3
and SymPy 1.12. The load average was about 20 on 12 threads. SymPy
ran in four processes on different cores.

The solver is revision `cfde4c9`, with the default release profile and
overflow checks.

```sh
cargo build --release --locked --example tensor_bench --bin canon-tensor
python3 benches/tensor_sympy.py write target/tensor-cases
taskset -c 0 target/release/examples/tensor_bench \
    target/tensor-cases/*.tensor > calls.csv
for i in 0 1 2 3; do
    taskset -c $((2 * i)) python3 benches/tensor_sympy.py time \
        target/release/canon-tensor --part $i --parts 4 > sympy.$i.csv &
done; wait
for seed in 1 2 3; do
    python3 benches/tensor_sympy.py check target/release/canon-tensor \
        --count 1500 --seed $seed
done
python3 benches/coset_process.py target/release/canon-tensor \
    lean/.lake/build/bin/canon-tensor-check --samples 3 \
    target/tensor-cases/{riemann_4,petersen_f}.0.tensor > processes.csv
```

The last command shows two of the twelve cases. The four parts of SymPy's
output are joined and sorted by case.
