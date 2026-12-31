"""Replay DIMACS search proofs against independently supplied quartic slots."""

from collections import Counter
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from quartic_reference import IDENTITY, moved, quartic_moves, topology_words

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "benches"))
from glued_reference import FIXTURES


def run(*args, reject=None):
    p = subprocess.run(list(map(str, args)), text=True, capture_output=True, timeout=30)
    if reject:
        expected = f"canon-flag-check: {reject}"
        if p.returncode != 1 or p.stdout or p.stderr.strip() != expected:
            raise ValueError(f"expected a rejected check for {args}, got {p}")
    elif p.returncode:
        raise ValueError(f"{args} failed with {p.stderr}")
    return p.stdout


def part(word, first, last):
    """The local sentinel is the width of this side, even on the right."""
    lo, hi = 4 * first, 4 * last
    return tuple(i - lo if lo <= i < hi else hi - lo for i in word[lo:hi])


def problem(word, cut):
    """Write the caller's gluing file without the library's exporter."""
    left, right = part(word, 0, cut), part(word, cut, len(word) // 4)
    free = [i for i, j in enumerate(right) if j == len(right)]
    joining = [free.index(j - len(left)) for j in word[:len(left)] if j >= len(left)]
    rows = (("quartic-gluing-v1", cut, len(word) // 4 - cut),
            ("left", *left), ("right", *right), ("joining", len(joining), *joining))
    return "".join(" ".join(map(str, row)) + "\n" for row in rows)


def representative(proof):
    return [s for s in proof.read_text().splitlines() if s.startswith(("colours ", "row "))]


def group(proof, word):
    """Read the actual slot generators and close them without a group library."""
    n = len(word) // 4
    gens = []
    for line in proof.read_text().splitlines():
        if line.startswith("gen "):
            image = tuple(map(int, line.split()[1:]))
            p = tuple(x - n for x in image[n:])
            assert sorted(p) == list(range(4 * n))
            for i, j in enumerate(word):
                assert image[i // 4] == p[i] // 4
                assert word[p[i]] == (len(word) if j == len(word) else p[j])
            gens.append(p)
    return closure(len(word), gens)


def closure(width, gens):
    pending = [tuple(range(width))]
    elements = set(pending)
    while pending:
        p = pending.pop()
        for g in gens:
            q = tuple(g[i] for i in p)
            if q not in elements:
                elements.add(q)
                pending.append(q)
    return elements


def boundary(elements, legs):
    ranks = {slot: i for i, slot in enumerate(legs)}
    effects = {tuple(ranks[p[i]] for i in legs) for p in elements}
    kernel = {p for p in elements if all(p[i] == i for i in legs)}
    assert len(effects) * len(kernel) == len(elements)
    return effects, kernel


def glued_image(report, side, local):
    """Project the glued claim's piece generators before closing on leg ranks."""
    start = next(i for i, line in enumerate(report) if line.startswith(side + "-generators "))
    count = int(report[start].split()[1])
    legs = [j for j, k in enumerate(local) if k == len(local)]
    rank = {s: i for i, s in enumerate(legs)}
    gens = []
    for line in report[start + 1:start + 1 + count]:
        g = tuple(map(int, line.split()))
        assert len(g) == len(local)
        gens.append(tuple(rank[g[s]] for s in rank))
    return closure(len(rank), gens)


class Replay:
    def __init__(self, directory, glued, cover, checker, graph_checker, glued_checker):
        self.directory = directory
        self.glued = glued
        self.cover = cover
        self.checker = checker
        self.graph_checker = graph_checker
        self.glued_checker = glued_checker
        self.counts = Counter()
        self.images = {}

    def produce(self, graph):
        self.counts["proofs"] += 1
        path = self.directory / "input.dimacs"
        path.write_text(graph)
        proof = self.directory / f"proof-{self.counts['proofs']}.cover"
        proof.write_text(run(self.cover, path, 10000))
        return proof

    def export(self, word, cut, kind):
        return run(self.glued, "graph", kind, cut, *word)

    def closed(self, word, cut, order, *, full=False, expected=None):
        proof = self.produce(self.export(word, cut, "full" if full else "cut"))
        n = len(word) // 4
        left = n if full else cut
        result = run(self.checker, "closed", left, proof, *word)
        scope = "full" if left == n else f"cut {left}"
        assert result == (f"verified closed quartic, {n} vertices, {scope}, "
                          f"order {order}\n"), (word, left, result)
        actual = group(proof, word)
        assert len(actual) == order
        if expected is not None:
            assert actual == expected
        self.counts["closed"] += 1
        return proof, actual

    def piece(self, word, cut, side, expected):
        n = len(word) // 4
        local = part(word, 0, cut) if side == "left" else part(word, cut, n)
        free, pinned = (self.produce(self.export(word, cut, kind))
                        for kind in (side, side + "-pinned"))
        result = run(self.checker, "piece", free, pinned, *local)
        total, kernel, image = expected
        assert result == (f"verified quartic piece, {len(local) // 4} vertices, order {total}, "
                          f"kernel {kernel}, boundary {image}\n"), (local, result)
        elements = group(free, local)
        legs = [i for i, j in enumerate(local) if j == len(local)]
        effects, fixed = boundary(elements, legs)
        assert fixed == group(pinned, local)
        assert (len(elements), len(fixed), len(effects)) == expected
        self.images[local] = effects
        self.counts["pieces"] += 1
        return local, free, pinned

    def agree(self, word, cut, full, marked, left, right):
        """Compare the verified orders and the two sets of boundary permutations."""
        source, claim = (self.directory / f"glued.{s}" for s in ("input", "claim"))
        run(self.glued, "export", source, claim, cut, *word)
        # Bind the claim to the same slots and cut as the two coverage proofs.
        source.write_text(problem(word, cut))
        rows = (s.split() for s in run(self.glued_checker, source, claim).splitlines())
        found = {row[0]: row[1:] for row in rows if row[0] in ("orders", "left", "right")}
        orders = [int(found["orders"][i]) for i in (0, 2)]
        pieces = [(int(a), int(k), int(b)) for a, b, k in (found["left"], found["right"])]
        assert (*orders, *pieces) == (full, marked, left, right), (word, cut, found)
        report = claim.read_text().splitlines()
        for side, local in (("left", part(word, 0, cut)), ("right", part(word, cut, len(word) // 4))):
            assert glued_image(report, side, local) == self.images[local], (word, cut, side)
        self.counts["claims"] += 1

    def reject(self, *args, reason=None):
        run(self.checker, *args, reject=reason or f"invalid {args[0]} sparse coverage proof")
        self.counts["rejections"] += 1


def pairings(replay):
    # The JSON records orbits. Enumerate their labelled words and the
    # stabilisers independently in all 2 * 24^2 block permutations.
    data = json.loads((ROOT / "tests/data/quartic_reference.json").read_text())
    groups = topology_words()
    moves = quartic_moves()
    words = 0
    for fixture in data["fixtures"]:
        orbit = groups[fixture["crossing_edges"]]
        assert len(orbit) == fixture["labelled_pairings"]
        orders = fixture["scalar"]
        child = fixture["child_boundary"]
        k, b = child["boundary_kernel_order"], child["boundary_image_order"]
        for word in sorted(orbit):
            words += 1
            full = {p for _, _, p in moves if moved(word, p) == word}
            marked = {p for v, _, p in moves if v == IDENTITY and p in full}
            assert len(full) == orders["full_order"] and len(marked) == orders["marked_order"]
            for cut in range(3):
                allowed = marked if cut == 1 else full
                replay.closed(word, cut, len(allowed), expected=allowed)
                sizes = [(1, 1, 1), (b * k, k, b), (len(full), len(full), 1)]
                for side, size in (("left", cut), ("right", 2 - cut)):
                    replay.piece(word, cut, side, sizes[size])
                replay.agree(word, cut, len(full), len(allowed), sizes[cut], sizes[2 - cut])
    assert words == data["labelled_pairings_total"] == 105


def fixtures(replay):
    # For a proper segment of the double ring, internal double bundles
    # flip independently. A segment with two distinct ends also reverses.
    pieces = {
        "parallel-four": ((24, 1, 24), (24, 1, 24)),
        "loops-and-parallels": ((4, 2, 2), (4, 2, 2)),
        "double-ring-3": ((24, 1, 24), (16, 2, 8)),
        "double-ring-8": ((64, 8, 8), (64, 8, 8)),
    }
    found = {}
    for case in FIXTURES:
        if case.name not in pieces:
            continue
        word, cut = case.mate, case.cut
        full, marked, image = case.expected
        f, _ = replay.closed(word, cut, full, full=True)
        c, group_at_cut = replay.closed(word, cut, marked)
        legs = [i for i in range(4 * cut) if word[i] >= 4 * cut]
        effects, kernel = boundary(group_at_cut, legs)
        assert len(effects) == image and len(kernel) == marked // image
        left, right = pieces[case.name]
        assert len(kernel) == left[1] * right[1]
        l, a, b = replay.piece(word, cut, "left", left)
        replay.piece(word, cut, "right", right)
        replay.agree(word, cut, full, marked, left, right)
        found[case.name] = (word, f, c, l, a, b)
    assert found.keys() == pieces.keys()
    replay.closed((), 0, 1)
    replay.piece((), 0, "left", (1, 1, 1))
    return found


def mutations(replay, proof):
    # Preserve record shapes and table bijectivity. All runs must reach the
    # typed check, so a syntax failure or process crash cannot pass a test.
    rows = proof.read_text().splitlines()
    for tag in ("order", "image", "colours", "row", "trace", "gen", "split"):
        changed = rows.copy()
        idx = next(i for i, row in enumerate(rows) if row.startswith(tag + " "))
        fields = rows[idx].split()
        if tag in ("image", "gen"):
            first = 2 if tag == "image" else 1
            fields[first], fields[-1] = fields[-1], fields[first]
        elif tag == "split":
            fields[fields.index("visit") + 1] = "999"
        else:
            fields[-1] = str(int(fields[-1]) + 1)
        changed[idx] = " ".join(fields)
        path = replay.directory / "changed.cover"
        path.write_text("\n".join(changed) + "\n")
        yield path


def malformed(replay, found):
    word, full, _, _, free, pinned = found["parallel-four"]
    replay.reject("closed", 3, full, *word, reason="left vertex count exceeds total")
    for args, limit in [(("closed", 1, full), 4), (("piece", free, pinned), 5)]:
        replay.reject(*args, 1, 0, 3, reason="mate word length must be a multiple of four")
        for bad, reason in [
            ((0, 1, 3, 2), "slot 0 mated to itself"),
            ((1, 0, 1, 2), "slot 1 does not point back to 2"),
            ((limit, 0, 3, 2), f"slot {limit} out of range"),
        ]:
            replay.reject(*args, *bad, reason=f"invalid {args[0]} mate word: {reason}")


def substitutions(replay, found):
    p, full, cut, _, _, _ = found["parallel-four"]
    q, loops, _, piece, free, pinned = found["loops-and-parallels"]
    replay.reject("closed", 2, full, *q)
    replay.reject("closed", 2, loops, *p)
    # Same topology, same order and colours, different input pairing.
    replay.reject("closed", 2, full, 5, 4, 6, 7, 1, 0, 2, 3)
    replay.reject("closed", 1, full, *p)
    replay.reject("closed", 2, cut, *p)
    replay.reject("piece", pinned, free, *piece)
    for proof, left in ((full, 2), (cut, 1)):
        for bad in mutations(replay, proof):
            replay.reject("closed", left, bad, *p)
    for bad in mutations(replay, free):
        replay.reject("piece", bad, pinned, *piece)
    for bad in mutations(replay, pinned):
        replay.reject("piece", free, bad, *piece)

    # Move the loop past the legs. The two increasing lists correspond,
    # hence identical pinned representatives but different input proofs.
    other, f, d = replay.piece((4, 5, 3, 2, 0, 1, 7, 6), 1, "left", (4, 2, 2))
    assert representative(d) == representative(pinned)
    replay.reject("piece", f, pinned, *other)
    replay.reject("piece", free, d, *piece)


def lost_kernel(replay, found):
    # Remove the loop flip from both proofs and halve both orders. The
    # quotient 2 / 1 is still the true boundary order, so the arithmetic
    # looks right. Skip the flipped branch, or visit it as a separate leaf.
    _, _, _, piece, free, pinned = found["loops-and-parallels"]
    flip, copy = "gen 0 2 1 3 4\n", "split 2 visit 1 copy 2 1 0"

    def damaged(proof, name, branch, *changes):
        text = proof.read_text()
        for old, new in (*changes, (copy, branch)):
            assert text.count(old) == 1, (old, text)
            text = text.replace(old, new)
        path = replay.directory / name
        path.write_text(text)
        return path

    for branch, more in (("split 1 visit 1", 0), ("split 2 visit 1 visit 2", 1)):
        tail = "leaf\n" * (1 + more)
        f = damaged(free, "lost-free.cover", branch, ("order 4\n", "order 2\n"),
                    ("generators 2\n" + flip, "generators 1\n"), ("copy 4 3 1", "copy 4 3 0"),
                    ("nodes 3\n", f"nodes {3 + more}\n"), ("leaf\n", tail))
        d = damaged(pinned, "lost-pinned.cover", branch, ("order 2\n", "order 1\n"),
                    ("generators 1\n" + flip, "generators 0\n"),
                    ("nodes 2\n", f"nodes {2 + more}\n"), ("leaf\n", tail))
        for proofs in ((f, d), (f, pinned), (free, d)):
            replay.reject("piece", *proofs, *piece)


def ranks(replay):
    # A vertex with three free legs is joined to a loop vertex with
    # one free leg. Exchanging vertex blocks changes which ranks share
    # an owner. No rank-preserving isomorphism exists.
    word = (4, 8, 9, 10, 0, 11, 7, 6, 1, 2, 3, 5)
    exchanged = moved(word, (4, 5, 6, 7, 0, 1, 2, 3, 8, 9, 10, 11))
    p, f, d = replay.piece(word, 2, "left", (12, 2, 6))
    q, g, e = replay.piece(exchanged, 2, "left", (12, 2, 6))
    assert representative(f) == representative(g)
    assert representative(d) != representative(e)
    # Both images have order six. Their fixed leg has a different rank.
    assert replay.images[p] != replay.images[q]
    replay.reject("piece", f, e, *p)
    replay.reject("piece", g, d, *q)

    # Keep even the literal slots and edges. Swap only the colours of
    # ranks 0 and 3. Check that the proof is good for that other DIMACS
    # graph before presenting it with the original caller's free proof.
    graph = replay.export(word, 2, "left-pinned")
    changed = []
    for line in graph.splitlines():
        fields = line.split()
        if fields[0] == "n":
            fields[2] = {"3": "6", "6": "3"}.get(fields[2], fields[2])
        changed.append(" ".join(fields))
    bad = replay.produce("\n".join(changed) + "\n")
    run(replay.graph_checker, replay.directory / "input.dimacs", bad)
    assert representative(bad) != representative(d)
    replay.reject("piece", f, bad, *p)

    # Permuting distinct ranks alone cannot change either order. Mix in
    # a different four-leg piece whose kernel gives the plausible but
    # false exact quotient 12 / 4 = 3 instead of 12 / 2 = 6.
    loops = (1, 0, 8, 9, 5, 4, 10, 11, 2, 3, 6, 7)
    _, _, wrong = replay.piece(loops, 2, "left", (32, 4, 8))
    replay.reject("piece", f, wrong, *p)


def main():
    with TemporaryDirectory(prefix="flag-replay-") as directory:
        replay = Replay(Path(directory), *sys.argv[1:])
        found = fixtures(replay)
        malformed(replay, found)
        substitutions(replay, found)
        lost_kernel(replay, found)
        ranks(replay)
        pairings(replay)
        counts = replay.counts
        print(f"105 pairings at all 3 cuts, 4 named fixtures and edge cases. "
              f"{counts['proofs']} proofs, {counts['closed']} closed and "
              f"{counts['pieces']} piece replays, {counts['claims']} glued claims in "
              f"agreement, {counts['rejections']} rejections.")


if __name__ == "__main__":
    main()
