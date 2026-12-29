#!/usr/bin/env python3
"""Check defect traces without using any code or tables of the Rust crate.

    cargo build --locked --example defect
    python3 tests/defect_oracle.py target/debug/examples/defect
    target/debug/examples/defect --trace 1000000 | python3 tests/defect_oracle.py -

With a program as argument this requests traces for all 16 theories. Small
traces are compared with exact amplitudes on fusion trees. The trees here fuse
from the right, so they use other F entries than the Rust tests. Larger traces
are replayed with oriented arcs. With - it reads one trace from standard input.
"""

import random
import subprocess
import sys


class Rejected(Exception):
    """The trace is malformed or false."""


def require(condition, message):
    if not condition:
        raise Rejected(message)


def parse(text):
    """Return the theory, initial bits, operations, halvings and final rows."""
    tokens = iter(text.split())

    def word(*allowed):
        token = next(tokens, None)
        require(token in allowed, f"expected one of {allowed}, found {token}")
        return token

    def number():
        token = next(tokens, "")
        require(token.isascii() and token.isdigit(), f"expected a number, found {token}")
        return int(token)

    def pair():
        i, j = number(), number()
        require(i < j, "a pair must be increasing")
        return i, j, int(word("0", "1"))

    word("defect-v1")
    count = number()
    require(count % 2 == 0, "odd number of defects")
    theory = [1 if word("+", "-") == "+" else -1 for _ in range(4)]
    steps = number()
    bits = [int(word("0", "1")) for _ in range(count // 2)]
    operations = []
    for _ in range(steps):
        kind = word("+", "-", "m")
        if kind == "m":
            operations.append((kind, *pair(), int(word("0", "1"))))
            require(operations[-1][2] < count, "defect out of range")
        else:
            operations.append((kind, number()))
            require(operations[-1][1] + 1 < count, "crossing out of range")
    word("final")
    halvings = number()
    rows = [pair() for _ in range(count // 2)]
    require(next(tokens, None) is None, "trailing tokens")
    return theory, bits, operations, halvings, rows


# Elements of Z[zeta] with zeta^8 = -1 are lists of eight integers.


def turn(number, power):
    """Multiply by zeta^power."""
    power %= 16
    result = [0] * 8
    for k, value in enumerate(number):
        target = (k + power) % 16
        result[target % 8] = value if target < 8 else -value
    return result


def add(left, right):
    return [x + y for x, y in zip(left, right)]


def norm(vector):
    """Sum of |amplitude|^2, exactly."""
    total = [0] * 8
    for number in vector.values():
        for i, x in enumerate(number):
            for j, y in enumerate(number):
                # zeta^i times the conjugate of zeta^j
                power = (i - j) % 16
                total[power % 8] += x * y if power < 8 else -x * y
    return total


def trees(theory, bits, operations, halvings, rows):
    """Compare a trace with amplitudes on right combs.

    The key of an amplitude lists the charge y[i] of defects i, i+1, ... with
    the vacuum at the end. Charges of an even number of defects are 0 or 1 for
    the vacuum or psi. Odd numbers fuse to the defect, written s.

    F(s, s, y) from y[i+1] on the right to the channel of defects i, i+1 is 1
    if y is the vacuum or psi. For y = s it is kappa (-1)^(e f) / sqrt(2).
    Every operator below is doubled to avoid fractions.
    """
    kappa, _, s_psi, species = theory
    count = 2 * len(bits)
    x = species * s_psi
    # t = sqrt(kappa) zeta^s_psi, R_1 = t^species and R_psi = t^(-3 species).
    t = s_psi + (0 if kappa == 1 else 4)
    phases = [species * t, -3 * species * t]

    def local(i, eigenvalues, vector):
        """Twice the operator with eigenvalue zeta^k in each channel."""
        image = {}

        def put(key, number):
            image[key] = add(image[key], number) if key in image else number

        for key, number in vector.items():
            if key[i + 2] != "s":
                channel = key[i] ^ key[i + 2]
                put(key, [2 * c for c in turn(number, eigenvalues[channel])])
                continue
            e = key[i + 1]
            for new in (0, 1):
                other = key[: i + 1] + (new,) + key[i + 2 :]
                for f in (0, 1):
                    # kappa appears twice and cancels.
                    sign = 8 * ((e * f + new * f) % 2)
                    put(other, turn(number, eigenvalues[f] + sign))
        return image

    def cross(i, sign, vector):
        return local(i, [sign * k for k in phases], vector)

    def channel(i, j, vector):
        """4^(j-i-1) * 2 times the channel operator of defects i and j."""
        for at in range(j - 1, i, -1):
            vector = cross(at, x, vector)
        vector = local(i, [0, 8], vector)
        for at in range(i + 1, j):
            vector = cross(at, -x, vector)
        return vector

    def project(i, j, bit, vector):
        """The same factor times twice the projection."""
        scale = 2 * 4 ** (j - i - 1)
        image = {key: turn(number, 8 * bit) for key, number in channel(i, j, vector).items()}
        for key, number in vector.items():
            scaled = [scale * c for c in number]
            image[key] = add(image[key], scaled) if key in image else scaled
        return image, 2 * scale

    key = [0]
    for bit in reversed(bits):
        key = [key[0] ^ bit, "s"] + key
    vector = {tuple(key): [1] + [0] * 7}
    found = 0
    for operation in operations:
        if operation[0] != "m":
            vector = cross(operation[1], 1 if operation[0] == "+" else -1, vector)
            continue
        _, i, j, bit, halved = operation
        before = norm(vector)
        vector, scale = project(i, j, bit, vector)
        after = norm(vector)
        require(any(after), "impossible outcome")
        expected = [scale**2 * c for c in before]
        require([c << halved for c in after] == expected, "wrong probability")
        found += halved
    require(found == halvings, "wrong total probability")
    check_rows(rows, count)
    for i, j, bit in rows:
        image, scale = project(i, j, bit, vector)
        clean = {key: number for key, number in image.items() if any(number)}
        expected = {key: [scale * c for c in n] for key, n in vector.items() if any(n)}
        require(clean == expected, "wrong final channel")


def arcs(theory, bits, operations, halvings, rows):
    """Replay a trace of any size with arrows instead of signs.

    An arrow a -> b means that -i g_a g_b fixes the state. The number ahead[a]
    is b and behind[b] is a. Every defect has one arrow, in or out.
    """
    _, _, s_psi, species = theory
    x = species * s_psi
    count = 2 * len(bits)
    ahead, behind = [None] * count, [None] * count

    def draw(tail, head):
        ahead[tail], behind[tail] = head, None
        behind[head], ahead[head] = tail, None

    def detach(defect):
        """Return the partner and whether the arrow leaves the defect."""
        out = ahead[defect] is not None
        return (ahead[defect] if out else behind[defect]), out

    def attach(defect, partner, out):
        draw(defect, partner) if out else draw(partner, defect)

    for j, bit in enumerate(bits):
        attach(2 * j, 2 * j + 1, bit == 0)
    found = 0
    for operation in operations:
        if operation[0] != "m":
            i = operation[1]
            positive = (operation[0] == "+") == (x == 1)
            k, k_out = detach(i)
            l, l_out = detach(i + 1)
            if k == i + 1:
                continue
            # g_i becomes -x g_{i+1} and g_{i+1} becomes x g_i.
            attach(i, l, l_out == positive)
            attach(i + 1, k, k_out != positive)
            continue
        _, i, j, bit, halved = operation
        k, k_out = detach(i)
        l, l_out = detach(j)
        require(halved == (k != j), "wrong probability")
        if k == j:
            require(k_out == (bit == 0), "impossible outcome")
            continue
        # An even number of arrows against the path k, i, j, l gives k -> l.
        against = k_out + bit + (not l_out)
        attach(i, j, bit == 0)
        attach(k, l, against % 2 == 0)
        found += 1
    require(found == halvings, "wrong total probability")
    check_rows(rows, count)
    for i, j, bit in rows:
        require((ahead[i] if bit == 0 else behind[i]) == j, "wrong final channel")


def check_rows(rows, count):
    require([i for i, _, _ in rows] == sorted(i for i, _, _ in rows), "unsorted rows")
    members = sorted(d for i, j, _ in rows for d in (i, j))
    require(members == list(range(count)), "the final rows are not a matching")


def verdict(check, text):
    try:
        check(*parse(text))
    except Rejected:
        return False
    return True


def main():
    if sys.argv[1:] == ["-"]:
        text = sys.stdin.read()
        arcs(*parse(text))
        print(f"verified {text.split(None, 2)[1]} defects")
        return
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    program = sys.argv[1]

    def trace(count, seed):
        command = [program, "--trace", str(count), str(seed)]
        return subprocess.run(command, check=True, capture_output=True, text=True).stdout

    def accepted(text):
        done = subprocess.run([program, "--check"], input=text, capture_output=True, text=True)
        return done.returncode == 0

    rng = random.Random(1)
    checked, rejected = 0, 0
    for count in (2, 4, 6, 8):
        for seed in range(16):
            text = trace(count, seed)
            for check in (trees, arcs):
                check(*parse(text))
            checked += 1
            # All three implementations must agree about corrupted traces.
            tokens = text.split()
            for _ in range(3):
                changed = list(tokens)
                position = rng.randrange(len(changed))
                changed[position] = rng.choice(["+", "-", "m", "0", "1", "2", "3", "5"])
                changed = " ".join(changed)
                verdicts = [verdict(trees, changed), verdict(arcs, changed), accepted(changed)]
                require(len(set(verdicts)) == 1, f"{verdicts} for {changed}")
                rejected += not verdicts[0]
    for seed in range(16):
        text = trace(1000, seed)
        arcs(*parse(text))
        # Reverse the species and hence the chirality. Small traces can hide
        # this, but these do not.
        header, rest = text.split("\n", 1)
        fields = header.split()
        fields[5] = "-" if fields[5] == "+" else "+"
        changed = " ".join(fields) + "\n" + rest
        require(not verdict(arcs, changed), "the chirality has no effect")
        require(not accepted(changed), "the chirality has no effect in Rust")
    print(f"defect traces: {checked} exact, 16 large, {rejected} corruptions rejected")


if __name__ == "__main__":
    main()
