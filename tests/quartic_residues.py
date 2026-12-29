"""Check quartic counts modulo primes that the Rust engine never uses.

Run with python3 tests/quartic_residues.py PRODUCER [--degree N] [--prime P],
where PRODUCER is the built quartic_counts example. This check needs numpy.

The generating function is computed again from its definition as a formal
Gaussian integral. The code shares nothing with the engine and avoids its
shortcuts: it stores odd powers, multiplies by one monomial at a time and
keeps exponents in plain dictionaries. Every degree through N is compared.
The scalar run to degree 100 takes about a minute.
"""

import argparse
from collections import defaultdict
from collections.abc import Iterator
import subprocess
import sys

import numpy as np

# Class sizes times characters on the cycle types 1111, 211, 22, 31 and 4.
KINDS = {"scalar": (1, 6, 3, 8, 6), "riemann": (2, 0, 6, -8, 0)}

# Exponents of the variables that occur, in ascending order.
Key = tuple[tuple[int, int], ...]


class Series:
    """The generating function through z^degree modulo a prime."""

    def __init__(self, kind: str, degree: int, prime: int) -> None:
        self.p1111, self.p211, self.p22, self.p31, self.p4 = KINDS[kind]
        self.degree = degree
        self.prime = prime

    def exponential(self, weight: int, r: int, count: int) -> list[int]:
        """Return (weight / 24r)^i / i! for i through count."""
        terms = [1]
        for i in range(1, count + 1):
            terms.append(terms[-1] * weight * pow(24 * r * i, -1, self.prime) % self.prime)
        return terms

    def moments(self, j: int, top: int) -> list[int]:
        """Return the moments of a Gaussian with mean [2 | j] and variance j."""
        moments = [1, 1 - j % 2]
        for e in range(2, top + 1):
            value = (1 - j % 2) * moments[-1] + (e - 1) * j * moments[-2]
            moments.append(value % self.prime)
        return moments

    def components(self) -> Iterator[list[int]]:
        """Yield the sets of variables that share a monomial, in ascending order."""
        waiting = set(range(1, 4 * self.degree + 1))
        while waiting:
            stack = [min(waiting)]
            waiting.discard(stack[0])
            component = []
            while stack:
                j = stack.pop()
                component.append(j)
                near = []
                for weight, factor in ((self.p211, 2), (self.p31, 3)):
                    if weight and j <= self.degree:
                        near.append(factor * j)
                    if weight and j % factor == 0 and j // factor <= self.degree:
                        near.append(j // factor)
                for other in near:
                    if other in waiting:
                        waiting.discard(other)
                        stack.append(other)
            yield sorted(component)

    def integrate(self, state: dict[Key, np.ndarray], j: int) -> dict[Key, np.ndarray]:
        """Integrate over X_j, the least variable present."""
        prime, degree = self.prime, self.degree
        highest = 4 * degree // j
        groups = defaultdict(list)
        for key, row in state.items():
            if key and key[0][0] == j:
                groups[key[1:]].append((key[0][1], row))
            else:
                groups[key].append((0, row))

        links = degree // j
        doubles = self.exponential(self.p211, j, links if self.p211 else 0)
        triples = self.exponential(self.p31, j, links if self.p31 else 0)
        added = 2 * (len(doubles) - 1) + len(triples) - 1
        moments = self.moments(j, highest + added)
        hankel = np.array([moments[a : a + highest + 1] for a in range(added + 1)], dtype=np.int64)
        local = [
            (self.exponential(weight, r, degree // r), r, power)
            for weight, r, power, exact in (
                (self.p1111, j, 4, True),
                (self.p22, j // 2, 2, j % 2 == 0),
                (self.p4, j // 4, 1, j % 4 == 0),
            )
            if weight and exact and r <= degree
        ]

        d = np.arange(len(triples))
        weights = np.array(triples, dtype=np.int64)[:, None]
        result = defaultdict(lambda: np.zeros((len(triples), degree + 1), dtype=np.int64))
        for rest, rows in groups.items():
            table = np.zeros((highest + 1, degree + 1), dtype=np.int64)
            for power, row in rows:
                table[power] = row
            for terms, r, power in local:
                product = table.copy()
                for i in range(1, min(len(terms) - 1, highest // power) + 1):
                    shifted = table[: highest + 1 - i * power, : degree + 1 - i * r]
                    product[i * power :, i * r :] += terms[i] * shifted % prime
                table = product % prime
            integrals = hankel @ table % prime
            for c, double in enumerate(doubles):
                source = np.arange(degree + 1)[None, :] - (j * (c + d))[:, None]
                block = np.where(
                    source >= 0, integrals[2 * c + d[:, None], np.maximum(source, 0)], 0
                )
                if not block.any():
                    continue
                exponents = dict(rest)
                if c:
                    exponents[2 * j] = exponents.get(2 * j, 0) + c
                key = tuple(sorted(exponents.items()))
                result[key] = (result[key] + block * weights % prime * double) % prime
        # X_{3j} first occurs here, above every variable already present.
        return {
            key + (((3 * j, power),) if power else ()): row
            for key, block in result.items()
            for power, row in enumerate(block)
            if row.any()
        }

    def coefficients(self) -> list[int]:
        total = [1] + [0] * self.degree
        for component in self.components():
            one = np.zeros(self.degree + 1, dtype=np.int64)
            one[0] = 1
            state = {(): one}
            for j in component:
                state = self.integrate(state, j)
            factor = [int(value) for value in state[()]]
            total = [
                sum(total[i] * factor[n - i] for i in range(n + 1)) % self.prime
                for n in range(self.degree + 1)
            ]
        return total


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("producer")
    parser.add_argument("--degree", type=int, default=40)
    parser.add_argument("--prime", type=int, default=1_000_003)
    parser.add_argument("--kind", choices=KINDS, action="append")
    arguments = parser.parse_args()
    degree, prime = arguments.degree, arguments.prime
    # Sums of at most 4N + 1 products must fit a signed 64-bit word.
    if not 0 <= degree <= 200 or not 4 * degree + 24 < prime < 1 << 26:
        parser.error("need 0 <= degree <= 200 and 4 * degree + 24 < prime < 2^26")
    if any(prime % d == 0 for d in range(2, int(prime**0.5) + 1)):
        parser.error("the modulus must be prime")

    for kind in arguments.kind or KINDS:
        output = subprocess.run(
            [arguments.producer, kind, str(degree), "3"],
            capture_output=True, check=True, text=True,
        ).stdout.splitlines()[1:]
        counts = [int(line.split(",")[1]) for line in output]
        if len(counts) != degree + 1:
            print(f"{kind}: expected {degree + 1} rows, found {len(counts)}")
            return 1
        for n, (count, residue) in enumerate(zip(counts, Series(kind, degree, prime).coefficients())):
            if count % prime != residue:
                print(f"{kind}: {count} at {n} is not {residue} modulo {prime}")
                return 1
        print(f"{kind}: {degree + 1} counts agree modulo {prime}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
