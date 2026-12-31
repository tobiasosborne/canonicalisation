"""Cross-check fixed-label, single-fermion-loop QED diagrams against chord words."""

import argparse
import subprocess
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path


def matchings(positions):
    """List each pairing once, with pairs ordered by their first endpoint."""
    if not positions:
        yield ()
        return
    first, *rest = positions
    for i, second in enumerate(rest):
        for pairs in matchings(rest[:i] + rest[i+1:]):
            yield ((first, second),) + pairs


def rotations(word):
    """Rotate a vacuum word and name chords again in first-occurrence order."""
    for i in range(len(word)):
        names = {}
        yield tuple(names.setdefault(chord, -1-len(names)) for chord in word[i:] + word[:i])


def expected_words(p, k, *, furry=True):
    n = p + 2*k
    if not n or (furry and n % 2):
        return {}  # The empty graph is excluded and Furry requires even length.
    if p == 0:
        # Count the distinct rooted matchings in each rotation orbit. The
        # orbit size times the number of rotations fixing a matching is n.
        orbits = Counter()
        for pairs in matchings(range(n)):
            word = [0] * n
            for name, (a, b) in enumerate(pairs, 1):
                word[a] = word[b] = -name
            orbits[min(rotations(word))] += 1
        return {word: n // size for word, size in orbits.items()}

    # Photon 0 pins the origin. Read in the fermion direction. The remaining
    # slots admit C(n-1, 2k) choices of chord endpoints, (p-1)! orders of
    # external labels, and (2k)!/(2^k k!) matchings. Their product is
    # (n-1)!/(2^k k!). Every word has symmetry order one.
    words = {}
    for ends in combinations(range(1, n), 2*k):
        external = [i for i in range(1, n) if i not in ends]
        for pairs in matchings(ends):
            word = [0] * n
            for name, (a, b) in enumerate(pairs, 1):
                word[a] = word[b] = -name
            for labels in permutations(range(1, p)):
                for position, label in zip(external, labels):
                    word[position] = label
                words[tuple(word)] = 1
    return words


def numbers(field):
    return tuple(map(int, field.split()))


def single_cycle(successors, n):
    if len(successors) != n or set(successors) != set(range(n)):
        raise ValueError("fermion successors are not a permutation of the vertices")
    if not n:
        return None
    cycle = [0]
    while successors[cycle[-1]] != 0:
        cycle.append(successors[cycle[-1]])
    return cycle if len(cycle) == n else None


def photon_word(cycle, photon, p):
    n = len(cycle)
    if len(photon) != n or sorted(mate for mate in photon if mate >= n) != list(range(n, n+p)):
        raise ValueError("wrong photon table size or external labels")
    for vertex, mate in enumerate(photon):
        if mate < 0 or (mate < n and (mate == vertex or photon[mate] != vertex)):
            raise ValueError("invalid internal photon pairing")
    if p:
        pivot = cycle.index(photon.index(n))
        cycle = cycle[pivot:] + cycle[:pivot]
    names = {}
    word = []
    for vertex in cycle:
        mate = photon[vertex]
        if mate >= n:
            word.append(mate - n)
        else:
            chord = min(vertex, mate)
            word.append(names.setdefault(chord, -1-len(names)))
    return tuple(word) if p else min(rotations(word))


def read_record(line, p, loops):
    fields = line.rstrip("\n").split("|")
    if len(fields) != 12 or fields[0]:
        raise ValueError("expected a pure-photon certificate record")
    n = p + 2*(loops - 1)
    cycle = single_cycle(numbers(fields[1]), n)
    if cycle is None:
        return None
    word = photon_word(cycle, numbers(fields[2]), p)

    canonical_cycle = single_cycle(numbers(fields[4]), n)
    if fields[3] or canonical_cycle is None:
        raise ValueError("canonical graph has different fermion flow")
    if photon_word(canonical_cycle, numbers(fields[5]), p) != word:
        raise ValueError("input and canonical graph words differ")

    # One closed fermion loop supplies the minus sign. The fermion circle
    # spans the vertices and deleting one of its edges leaves a spanning
    # path. Deleting a photon leaves the full circle. Each chord adds one
    # to the loop rank, so the summary must give L = 1 + k.
    order, rank, negative, proper = numbers(fields[8])
    if n % 2 or (rank, negative, proper) != (loops, 1, 1):
        raise ValueError("wrong Furry parity, loop rank, sign or 1PI flag")
    if fields[9] or fields[10] or numbers(fields[11]) != (n,):
        raise ValueError("wrong fermion flow summary")
    return word, order


def compare(rows, expected, p, loops):
    seen = set()
    for row, line in enumerate(rows, 1):
        try:
            result = read_record(line, p, loops)
            if result is None:
                continue
            word, order = result
            if word in seen:
                raise ValueError(f"duplicate word {word}")
            if word not in expected:
                raise ValueError(f"unexpected word {word}")
            if order != expected[word]:
                raise ValueError(f"order {order} for {word}, expected {expected[word]}")
            seen.add(word)
        except ValueError as exc:
            raise ValueError(f"row {row}: {exc}") from exc
    missing = expected.keys() - seen
    if missing:
        raise ValueError(f"missing {len(missing)} words, including {min(missing)}")


def check_mutations(rows, expected):
    # The p=2, L=3 stream contains multiple fermion cycles as well. Choose
    # a rooted word with consecutive external photons for the label test.
    decoded = [read_record(row, 2, 3) for row in rows]
    i = next(i for i, entry in enumerate(decoded) if entry and entry[0][1] == 1)
    same_skeleton = next(
        j for j, entry in enumerate(decoded)
        if j != i and entry and skeleton(entry[0]) == skeleton(decoded[i][0])
    )
    other_sector = rows[decoded.index(None)]
    fields = rows[i].rstrip("\n").split("|")
    n = 6

    def replace(line):
        return rows[:i] + [line] + rows[i+1:]

    def reject(data, message):
        try:
            compare(data, expected, 2, 3)
        except ValueError as exc:
            if message not in str(exc):
                raise
        else:
            raise ValueError(f"mutation should have failed with {message!r}")

    # Reverse the numbering of input vertices, keeping external labels fixed.
    renamed = fields.copy()
    for index in (1, 2):
        renamed[index] = " ".join(
            str(n-1-v if v < n else v) for v in reversed(numbers(fields[index]))
        )
    renamed[6] = " ".join(reversed(fields[6].split()))
    renamed_line = "|".join(renamed) + "\n"
    compare(replace(renamed_line), expected, 2, 3)
    reject(rows + [renamed_line], "duplicate word")
    reject(replace(rows[same_skeleton]), "duplicate word")

    # Reconnect both chords into a different valid matching on the same vertices.
    photon = list(numbers(fields[2]))
    a = next(v for v, mate in enumerate(photon) if mate < n)
    b = photon[a]
    c = next(v for v, mate in enumerate(photon) if mate < n and v not in (a, b))
    d = photon[c]
    photon[a], photon[b], photon[c], photon[d] = d, c, b, a
    changed = fields.copy()
    changed[2] = " ".join(map(str, photon))
    reject(replace("|".join(changed)), "graph words differ")

    changed[2] = " ".join(str(v if v < n else 2*n+1-v) for v in numbers(fields[2]))
    reject(replace("|".join(changed)), "graph words differ")

    # A same-size replacement advertises one cycle but has two in its input.
    changed = other_sector.rstrip("\n").split("|")
    changed[11] = str(n)
    reject(replace("|".join(changed)), "missing 1 word")


def skeleton(word):
    """Classify the two-chord vacuum skeleton after erasing external labels."""
    a, _, c, _ = (token for token in word if token < 0)
    return "alternating" if a == c else "adjacent"


def check_case(exe, p, loops, total, split=None):
    expected = expected_words(p, loops - 1)
    if len(expected) != total:
        raise ValueError(f"oracle expected {total} words, enumerated {len(expected)}")
    if split is not None:
        counts = Counter(map(skeleton, expected))
        if counts != dict(zip(("adjacent", "alternating"), split)):
            raise ValueError(f"wrong skeleton counts {counts}")
        if p == 0 and {skeleton(word): order for word, order in expected.items()} != {
            "adjacent": 2, "alternating": 4,
        }:
            raise ValueError("wrong vacuum skeleton orders")

    cmd = [exe, "0", str(p), str(loops), "--proper", "--furry", "--certify"]
    try:
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, encoding="ascii") as process:
            rows = list(process.stdout) if (p, loops) == (2, 3) else process.stdout
            compare(rows, expected, p, loops)
            if process.wait():
                raise ValueError(f"qed exited with status {process.returncode}")
        if (p, loops) == (2, 3):
            check_mutations(rows, expected)
    except ValueError as exc:
        raise ValueError(f"p={p}, L={loops}: {exc}") from exc

    detail = "" if split is None else f" ({split[0]:,} adjacent, {split[1]:,} alternating)"
    print(f"p={p}, L={loops}: {total:,} single-cycle words matched{detail}", flush=True)


def replay(checker, n, p, lines, error=None):
    """The dimensions exclude the distinguished vertex and photon."""
    run = subprocess.run(
        [checker, str(n), str(p)], input="".join(lines), capture_output=True, encoding="ascii",
    )
    if error is None:
        expected = (f"verified all {len(lines)} rooted circles" if lines else
                    "no rooted circles: dimensions admit no diagram")
        if run.returncode or run.stdout.strip() != expected:
            raise ValueError(f"rooted replay failed: {run.stdout} {run.stderr}")
    elif run.returncode != 1 or error not in run.stderr:
        raise ValueError(f"expected rejection containing {error!r}, got {run.stdout} {run.stderr}")


def replay_mutations(checker, lines):
    # Hold the count and dimensions fixed. In particular the unrooted
    # substitute is a rotation of the very same labelled diagram.
    row = "|1 2 3 4 5 0|6 3 4 1 2 7|1\n"
    i = lines.index(row)
    for replacement in [
        "|1 0 3 4 5 2|6 3 4 1 2 7|1\n",  # Two cycles, joined by one chord.
        "|1 2 3 4 5 0|6 1 4 3 2 7|1\n",  # Self-paired tips.
        "|1 2 3 4 5 0|6 3 4 1 2 6|1\n",  # Repeated photon name.
        "|1 2 3 4 5 0|7 6 4 5 2 3|1\n",  # Correct circle, wrong root.
        "|1 2 3 4 5 0|6 3 4 1 2 7|0\n",  # False skeleton bit.
        lines[i-1],                        # Repeated class at unchanged count.
    ]:
        replay(checker, 5, 1, lines[:i] + [replacement] + lines[i+1:], "invalid or repeated")
    replay(checker, 5, 1, lines[:-1], "expected 15 circles")
    replay(checker, 5, 1, lines + ["|bad|row|\n"], "malformed")
    replay(checker, 5, 3, lines, "invalid or repeated")
    replay(checker, 7, 1, lines, "invalid or repeated")
    for token in ("0_5", "05"):
        replay(checker, token, 1, lines, "usage:")
        replay(checker, 5, 1, [row.replace("5", token, 1), *lines[1:]], "malformed record 1")
    replay(checker, 5, 1, list(reversed(lines)))
    replay(checker, 1, 0, [])  # One unpaired vertex.
    replay(checker, 1, 2, [])  # More names than positions.
    print("Lean accepted reordered circles, explained empty dimensions and rejected mutations")


def check_direct(exe, checker, p, k):
    """Choose subsets, pair the first free tip, and permute the names independently."""
    n = p + 2*k
    expected = expected_words(p, k, furry=False)
    output = subprocess.check_output([exe, str(p), str(k)], encoding="ascii")
    lines = output.splitlines(keepends=True)
    seen = set()
    for i, line in enumerate(lines, 1):
        incoming, successors, photon, bit = line.rstrip("\n").split("|")
        if incoming or numbers(successors) != (*range(1, n), 0):
            raise ValueError(f"row {i}: not a circle in arrow order")
        mates = numbers(photon)
        if not mates or mates[0] != n:
            raise ValueError(f"row {i}: missing root")
        word = photon_word(list(range(n)), mates, p)
        if word in seen or word not in expected:
            raise ValueError(f"row {i}: repeated or unexpected word {word}")
        seen.add(word)
        wanted = str(int(skeleton(word) == "alternating")) if k == 2 else ""
        if bit != wanted:
            raise ValueError(f"row {i}: wrong skeleton for {word}")
    if seen != expected.keys():
        raise ValueError(f"p={p}, k={k}: missing {len(expected)-len(seen)} rooted circles")
    if checker:
        replay(checker, n-1, p-1, lines)
        if (p, k) == (2, 2):
            replay_mutations(checker, lines)
    detail = " and replayed" if checker else ""
    print(f"p={p}, k={k}: {len(lines):,} direct circles matched{detail}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("qed", type=Path, help="path to the release qed example executable")
    parser.add_argument("--full", action="store_true", help="also compare 45,360 six-photon words")
    parser.add_argument("--direct", type=Path, help="path to the qed_chords example")
    parser.add_argument("--checker", type=Path, help="also replay with canon-qed-chords-check")
    args = parser.parse_args()
    exe = args.qed.resolve()

    # Preserve the original invocation on a standalone qed executable.
    direct = args.direct or exe.with_name("qed_chords")
    if args.direct or args.checker or direct.is_file():
        if not args.checker:
            print("Skipped Lean chord replay (--checker omitted)", flush=True)
        for p, k in [(1, 0), (2, 0), (1, 2), (2, 2), (3, 1), (3, 2),
                     (4, 0), (4, 1), (4, 2), (2, 3)]:
            check_direct(direct.resolve(), args.checker, p, k)
        if args.full:
            check_direct(direct.resolve(), args.checker, 6, 2)
    else:
        print("Skipped direct chord comparison (--direct omitted and no sibling qed_chords)", flush=True)

    check_case(exe, 0, 3, 2, (1, 1))
    check_case(exe, 2, 3, 15, (10, 5))
    check_case(exe, 3, 2, 0)
    check_case(exe, 4, 1, 6)
    check_case(exe, 4, 2, 60)
    check_case(exe, 4, 3, 630, (420, 210))
    if args.full:
        check_case(exe, 6, 3, 45360, (30240, 15120))
    print("Checked vertex renumbering and rejection of changed edges, labels, and repeated classes")
    print("Checked same-size substitutions within and outside the single-cycle sector")


if __name__ == "__main__":
    main()
