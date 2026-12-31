"""Enumerate signed maps for two rank-two factors without a graph compiler."""

from itertools import product
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
KERNEL = """tensor-v1
types 1
+ 1
kinds 2
commuting + 1 0 1
- 0
commuting + 1 0 0
names 0
factors 2
0 1
1 0
"""
NAMES = """tensor-v1
types 2
0 1
- 1
kinds 3
commuting - 3 0 0 0 2
- 1 0 2
- 0 2 1
ordered + 1 0 0
commuting - 2 1 1 1
- 1 0
names 2
fixed 0
free 0
factors 4
2 5 4
0 0 2 0
1 1
1 3
"""


def all_moves(metric, odd, alternating, kernel):
    """Choose row order, slot pulls, pair order, flips and sign kernel directly."""
    bits = (0, 1)
    flips = (0,) if metric == "0" else bits
    for swap, left, right, rename, first, second, extra in product(
            bits, bits, bits, bits, flips, flips, bits if kernel else (0,)):
        positions = tuple(2 * (i ^ swap) + (j ^ local)
                          for i, local in enumerate((left, right)) for j in bits)
        labels = tuple(2 * (i ^ rename) + (j ^ flip)
                       for i, flip in enumerate((first, second)) for j in bits)
        labels += (4 + swap, 5 - swap)
        negative = (swap & odd) ^ ((left ^ right) & alternating) ^ extra
        if metric == "-":
            negative ^= first ^ second
        yield positions, labels, negative


def apply(word, g):
    p, q, _ = g
    return tuple(q[word[i]] for i in p)


def then(a, b):
    p, q, bit = a
    u, v, neg = b
    return tuple(p[i] for i in u), tuple(v[i] for i in q), bit ^ neg


def signed(row):
    bit, *values = row.split()
    assert bit in ("+", "-") and len(values) == 10
    return tuple(map(int, values[:4])), tuple(map(int, values[4:])), int(bit == "-")


def compare(raw, original, moves):
    lines = raw.splitlines()
    target = tuple(map(int, lines[3].split()[1:]))
    route = signed(lines[4].removeprefix("transport "))
    fixers = [signed(row) for row in lines[6:lines.index("sparse-cover-v1")]]
    identity = (tuple(range(4)), tuple(range(6)), 0)
    generated = set()
    todo = [identity]
    while todo:
        g = todo.pop()
        if g not in generated:
            generated.add(g)
            todo.extend(then(g, h) for h in fixers)
    assert generated == {g for g in moves if apply(original, g) == original}
    routes = {g for g in moves if apply(original, g) == target}
    assert routes == {then(g, route) for g in generated}
    signs = {neg for _, _, neg in routes}
    sign = "0" if len(signs) == 2 else "-" if 1 in signs else "+"
    assert lines[1:3] == [f"sign {sign}", f"order {len(generated)}"]


def check_tensors(producer, checker, out):
    source, proof = out / "input.tensor", out / "tensor.cover"
    n = edits = 0

    def solve(text):
        nonlocal n
        source.write_text(text)
        raw = subprocess.check_output([producer, "--tensor", source, "1000"],
                                      text=True, stderr=subprocess.PIPE, timeout=20)
        proof.write_text(raw)
        result = subprocess.check_output([checker, "--tensor", source, proof],
                                         text=True, timeout=20)
        _, sign, order, *_ = raw.splitlines()
        assert result.startswith(f"verified canonical sparse tensor, {sign}, {order}, ")
        n += 1
        return raw

    def reject(raw, reason="invalid signed tensor coverage proof", *limit):
        nonlocal edits
        proof.write_text(raw)
        p = subprocess.run([checker, "--tensor", source, proof, *limit],
                           capture_output=True, text=True, timeout=20)
        assert p.returncode == 1 and not p.stdout and reason in p.stderr, (raw, p)
        edits += 1

    # Compare entire subgroups and both signs in every transport fibre.
    for metric, odd, alt, kernel in product(("+", "-", "0"), range(2), range(2), range(2)):
        moves = set(all_moves(metric, odd, alt, kernel))
        for a, b, c, d in ((1, 0, 3, 2), (0, 2, 1, 3), (2, 1, 3, 0)):
            extra = f"{'+' if alt else '-'} 1 0\n" if kernel else ""
            raw = solve(f"""tensor-v1
types 1
{metric} 2
kinds 1
commuting {'-' if odd else '+'} 2 0 0 {1 + kernel}
{'-' if alt else '+'} 1 0
{extra}names 0
factors 2
0 {a} {b}
0 {c} {d}
""")
            compare(raw, (a, b, c, d), moves)

    solve("tensor-v1 types 0 kinds 0 names 0 factors 0\n")
    # The unique frame map is positive. Only the graded layout contributes.
    ordered = ("tensor-v1 types 0 kinds 2 commuting - 0 0 commuting - 0 0 "
               "names 0 factors 2 1 0\n")
    raw = solve(ordered)
    assert raw.startswith("sparse-tensor-cover-v1\nsign -\norder 1\nword\ntransport + 0 1\n")
    source.write_text(ordered.replace("factors 2 1 0", "factors 2 0 1"))
    reject(raw)
    for example in ("scalars", "chern_simons", "petersen"):
        solve((ROOT / f"examples/{example}.tensor").read_text())
    raw = solve(NAMES)
    assert raw.startswith("sparse-tensor-cover-v1\nsign 0\norder 4\n")
    # Keep every vertex and edge count but reverse the two ordered places.
    source.write_text(NAMES.replace("1 1\n1 3\n", "1 3\n1 1\n"))
    reject(raw)
    source.write_text(NAMES.replace("0 1\n- 1\nkinds", "+ 1\n- 1\nkinds"))
    reject(raw)

    raw = solve(KERNEL)
    assert raw.startswith("""sparse-tensor-cover-v1
sign 0
order 2
word 0 1
transport + 0 1 1 0 2 3
fixers 1
- 0 1 0 1 2 3
sparse-cover-v1
order 1
""")
    # All graph lifts are present and the sign fits the empty list. With the
    # full order only the search for a listed pure negative identity fails.
    omitted = raw.replace("fixers 1\n- 0 1 0 1 2 3", "fixers 0")
    reject(omitted.replace("sign 0", "sign +"))
    # A true subgroup and its own order. The order is wrong as well, since
    # the checker decides itself whether the kernel doubles the graph count.
    reject(omitted.replace("sign 0\norder 2", "sign +\norder 1"))
    # Identity really reaches this different word. The graph reader must
    # still force a unique canonical word, even on cancellation.
    reject(raw.replace("word 0 1", "word 1 0").replace("transport + 0 1 1 0", "transport + 0 1 0 1"))
    reject(raw.replace("order 2", "order 1"))
    reject(raw.replace("sign 0", "sign +"))
    reject(raw.removesuffix("leaf\n"), "inconclusive")
    reject(raw, "inconclusive", "0")
    source.write_text(KERNEL.replace("- 0\n", "+ 0\n"))
    reject(raw)

    text = (ROOT / "examples/zero.tensor").read_text()
    raw = solve(text)
    assert "fixers 1\n- " in raw
    reject(raw.replace("fixers 1\n- ", "fixers 1\n+ "))
    reject(raw.replace("transport + ", "transport - "))
    # Legal transport, trivial subgroup, unchanged complete graph proof.
    head, tail = raw.split("sparse-cover-v1")
    reject(head.split("fixers")[0].replace("sign 0\norder 2", "sign +\norder 1")
           + "fixers 0\nsparse-cover-v1" + tail)
    reject(raw.replace("leaf\n", "cut\n"))
    source.write_text(text.replace("- 1 0", "+ 1 0"))
    reject(raw)
    exhausted = subprocess.run([producer, "--tensor", source, "1"],
                               text=True, capture_output=True, timeout=20)
    assert exhausted.returncode == 1 and "inconclusive" in exhausted.stderr and not exhausted.stdout
    print(f"verified {n} covered tensors including 72 exhaustive signed map sets, "
          f"rejected {edits} edits or limits and checked producer exhaustion")
