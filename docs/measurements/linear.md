# Linear quotients

These times were taken at commit `688cafb`, on one core of an Intel
i7-1365U that was busy with other work (load average 9 to 11). The compiler was
rustc 1.99.1 in release mode with overflow checks. The raw samples are in
[linear.csv](linear.csv).

```sh
cargo build --release --example linear_bench --bin canon-linear
taskset -c 9 target/release/examples/linear_bench schouten 6 local 30000
```

## The families

| Family | Equations | What is known |
|---|---|---|
| `schouten n` | Every crossing in a product of $n$ spinor brackets, three terms each | The dimension is the Catalan number $C_n$ |
| `local n` | $4n$ random equations with up to six terms among twelve neighbouring columns | |
| `scattered n` | $n/2$ random equations with up to four terms anywhere | |
| `dense n` | $n$ random equations with a nonzero digit in all $n+1$ columns | |

The program checks each certificate before it prints a time. `solve` includes
the same check. Neither includes the generation of the equations.

## Solving and checking

Medians of five runs in milliseconds.

| Case | Columns | Equations | Rank | Terms in rules | Bits | Solve | Check |
|---|---:|---:|---:|---:|---:|---:|---:|
| `schouten 5` | 945 | 3,150 | 903 | 10,306 | 2 | 6.5 | 1.7 |
| `schouten 6` | 10,395 | 51,975 | 10,263 | 297,012 | 4 | 201 | 59 |
| `local 3000` | 3,000 | 12,000 | 3,000 | 0 | 0 | 12 | 2.9 |
| `local 30000` | 30,000 | 120,000 | 30,000 | 0 | 0 | 179 | 45 |
| `scattered 1000` | 1,000 | 500 | 500 | 23,715 | 11 | 12 | 1.7 |
| `scattered 3000` | 3,000 | 1,500 | 1,500 | 179,590 | 15 | 85 | 11 |
| `scattered 6000` | 6,000 | 3,000 | 3,000 | 741,507 | 27 | 515 | 48 |
| `dense 60` | 61 | 60 | 60 | 60 | 285 | 15 | 3.7 |
| `dense 120` | 121 | 120 | 120 | 120 | 626 | 109 | 18 |
| `dense 200` | 201 | 200 | 200 | 200 | 1,119 | 638 | 60 |

- **Bits** is the length of the longest numerator or denominator in a rule.
- The slowest of five runs took up to 1.6 times the median to solve, and up
  to 2.1 times to check. Other programs were running.
- `schouten 7` ran once. It has 945,945 equations on 135,135 columns and
  10,885,059 terms in its rules. It took 7.9 s to solve, 2.4 s to check and
  1.5 GB of memory. The dimension is 429, as it should be.

## In Lean

The [Lean checker](../../lean/Canon/Linear/Check.lean) read the same files and
printed the same line as `canon-linear check`. Each ran four times. The range
is that of the whole process, and its width comes from other programs.

| Case | System | Certificate | Lean |
|---|---:|---:|---:|
| `schouten 5` | 81 kB | 66 kB | 0.09 to 0.31 s |
| `schouten 6` | 1.5 MB | 1.8 MB | 2.3 to 5.4 s |
| `scattered 3000` | 52 kB | 1.4 MB | 0.35 to 0.84 s |
| `dense 100` | 55 kB | 33 kB | 0.19 to 0.46 s |

## Against SymPy

SymPy 1.12 has exact elimination for sparse matrices, `DomainMatrix.rref`. It
returned the same echelon form in all nine cases, entry by entry.

| Case | `canon-linear` | SymPy |
|---|---:|---:|
| `schouten 4` | 1.8 | 4.3 |
| `schouten 5` | 10 | 128 |
| `schouten 6` | 243 | 9,893 |
| `local 1000` | 13 | 48 |
| `local 10000` | 128 | 180 |
| `scattered 600` | 19 | 152 |
| `scattered 1000` | 29 | 180 |
| `dense 30` | 7.0 | 51 |
| `dense 60` | 27 | 528 |

Milliseconds for one run of each. **The comparison is not even.** The Rust
time is that of a process that reads the text, solves, checks and writes the
certificate. SymPy's time is that of the elimination only, without evidence.
SymPy used Python's own integers and fractions here, and would be faster with
`gmpy2`. [The script](../../benches/linear_sympy.py) repeats this.

```sh
python3 benches/linear_sympy.py target/release/examples/linear_bench \
    target/release/canon-linear schouten 6 dense 60
```
