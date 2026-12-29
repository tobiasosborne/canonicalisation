"""Independent paired-wiring oracle and Rust-to-Lean certificate tests."""

from itertools import permutations, product
from math import factorial
from pathlib import Path
import random
import subprocess
import sys
import tempfile


def right_map(w, p, image):
    """A fixed pullback leaves at most one possible label map."""
    q = [0] * len(w)
    for i, j in enumerate(p):
        q[w[j]] = image[i]
    return q


def boundary(q):
    return all(q[i ^ 1] == (j ^ 1) for i, j in enumerate(q))


def oracle(w, image):
    """Exhaust every pair-preserving pullback, without using the cycle formula."""
    n = len(w) // 2
    signs = set()
    order = 0
    for blocks in permutations(range(n)):
        for flips in product([0, 1], repeat=n):
            p = [2 * b + (d ^ f) for b, f in zip(blocks, flips) for d in (0, 1)]
            if boundary(right_map(w, p, image)):
                order += 1
                signs.add("+-"[sum(flips) % 2])
    if not order:
        raise AssertionError("image is unreachable")
    return "0" if len(signs) == 2 else signs.pop(), order, (2**n * factorial(n))**2 // order


def main(producer, checker):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "in.wiring"
        proof = Path(directory) / "out.paired"
        seen = {}
        rng = random.Random(631)
        total = 0
        rejected = 0

        def run(exe, *args, valid=True):
            r = subprocess.run([exe, *args], capture_output=True, timeout=30)
            if r.returncode != (0 if valid else 1):
                raise AssertionError((exe, path.read_bytes(), r.returncode, r.stdout, r.stderr))
            if not valid:
                assert not r.stdout and r.stderr, r
            return r.stdout.decode()

        def check(w):
            nonlocal total
            n = len(w) // 2
            path.write_text(f"wiring-v1 {n}\n" + " ".join(map(str, w)) + "\n")
            text = run(producer, path)
            proof.write_text(text)
            lines = text.splitlines()
            assert lines[0] == "paired-v1"
            parts = list(map(int, lines[1].split()[2:]))
            assert sum(parts) == n and all(k > 0 for k in parts)
            assert parts == sorted(parts, reverse=True)
            _, sign, *tokens = lines[2].split()
            image = list(map(int, tokens))
            p, q = (list(map(int, line.split()[1:])) for line in lines[3:5])
            order, orbit = (int(line.split()[1]) for line in lines[5:7])
            assert boundary(p) and boundary(q)
            assert right_map(w, p, image) == q
            if n <= 4:
                assert (sign, order, orbit) == oracle(w, image)
            assert order * orbit == (2**n * factorial(n))**2
            assert seen.setdefault(tuple(parts), image) == image
            result = run(checker, path, proof)
            want = f"verified {sign} {image} (parts {parts}, stabiliser {order}, orbit {orbit})\n"
            assert result == want, (result, want)
            total += 1
            return text

        for n in range(3):
            for w in permutations(range(2 * n)):
                check(w)
        for n in (3, 4, 5, 6, 8, 10, 20, 32):
            for _ in range(8):
                check(rng.sample(range(2 * n), 2 * n))
        # Orders here exceed machine integers. Include all double edges
        # and a single long component, so the two extreme profiles are covered.
        check(list(range(128)))
        check([v for j in range(64) for v in (2*j, (2*j - 1) % 128)])

        def reject(text):
            nonlocal rejected
            proof.write_text(text)
            run(checker, path, proof, valid=False)
            rejected += 1

        text = check([0, 2, 1, 3])
        for old, new in [
            ("paired-v1", "orbit-v1"), ("parts 1 2", "parts 2 1 1"),
            ("parts 1 2", "parts 1 0"), ("result -", "result +"),
            ("result -", "result 0"), ("0 3 2 1", "0 2 3 1"),
            ("positions 0 1 3 2", "positions 0 2 1 3"),
            ("positions 0 1 3 2", "positions 0 1 2 3"),
            ("labels 0 1 3 2", "labels 0 1 2 3"),
            ("labels 0 1 3 2", "labels 0 0 3 2"),
            ("labels 0 1 3 2", "labels 0 1 4 2"),
            ("stabiliser 4", "stabiliser 5"), ("orbit 16", "orbit 15"),
            ("orbit 16", "orbit 1_6"), ("orbit 16", "orbit"),
        ]:
            assert old in text
            reject(text.replace(old, new))
        reject(text + "garbage")
        # A different valid transporter is accepted for the very same claim.
        proof.write_text(text.replace("positions 0 1 3 2", "positions 1 0 2 3")
                         .replace("labels 0 1 3 2", "labels 3 2 0 1"))
        run(checker, path, proof)
        text = check([0, 1, 2, 3])
        for sign in "+-":
            reject(text.replace("result 0", "result " + sign))
        proof.write_text(text)
        for bad in ["", "wiring-v2 0", "wiring-v1 2 0 2 2 3",
                    "wiring-v1 2 0 4 1 3", "wiring-v1 1 -0 1",
                    "wiring-v1 1 0", "wiring-v1 0 extra",
                    "wiring-v1 18446744073709551615 0", "wiring-v1 2 0 1 2 3!"]:
            path.write_text(bad)
            run(producer, path, valid=False)
            run(checker, path, proof, valid=False)
            rejected += 1
        print(f"Paired replay passed for {total} wirings, another witness and {rejected} rejections.")


if __name__ == "__main__":
    main(*sys.argv[1:])
