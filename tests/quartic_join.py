"""Cross-check an on-disk atlas against a separately verified graph census.

The census has one upper triangle, flag order and block width per line.
An index instead has sorted packed keys and cumulative ends. Check the
bijection and *every* block interval without sorting millions of triangles.
The census should already have passed quartic-check. This check compares
two formats and does not itself establish graph canonicity or completeness.
"""

import argparse
from array import array
from bisect import bisect_left, bisect_right
from itertools import combinations_with_replacement
from pathlib import Path
from struct import Struct
from subprocess import check_output


def directory(path):
    with path.open("rb") as source:
        if source.read(8) != b"QUARTIC\x01" or len(degree := source.read(1)) != 1:
            raise ValueError("invalid index header")
        n = degree[0]
        if n > 12:
            raise ValueError("unsupported degree")
        record = Struct(f"<{n}sI")
        data = source.read()
    if not data or len(data) % record.size:
        raise ValueError("missing or incomplete index record")
    keys = []
    ends = array("I")
    for key, end in record.iter_unpack(data):
        if keys and (key <= keys[-1] or end < ends[-1]):
            raise ValueError(f"out of order at diagram {len(keys)}")
        keys.append(key)
        ends.append(end)
    return n, keys, ends


def join(path, rows, ranks=()):
    """Return size, dimension and the graph data for selected basis ranks."""
    n, keys, ends = directory(path)
    pairs = list(combinations_with_replacement(range(n), 2))
    wanted = {}
    for rank in ranks:
        if not 0 <= rank < ends[-1]:
            raise ValueError(f"rank {rank} outside 0..{ends[-1]}")
        wanted.setdefault(bisect_right(ends, rank), []).append(rank)
    answers = {}
    seen = bytearray(len(keys))
    for line, row in enumerate(rows, 1):
        fields = row.split()
        if len(fields) != len(pairs) + 3 or int(fields[0]) != n:
            raise ValueError(f"wrong shape or degree on line {line}")
        # Produce the endpoint string from the upper triangle only.
        # The valence test makes the omitted endpoints recoverable.
        counts = [0] * n
        digits = []
        for (i, j), raw in zip(pairs, fields[1:-2], strict=True):
            if raw != b"0":
                count = int(raw)
                if not 0 <= count <= 4:
                    raise ValueError(f"invalid multiplicity on line {line}")
                counts[i] += count
                counts[j] += count
                digits.extend([j] * count)
        if counts != [4] * n:
            raise ValueError(f"not quartic on line {line}")
        key = bytes(16 * a + b for a, b in zip(digits[::2], digits[1::2], strict=True))
        index = bisect_left(keys, key)
        if index == len(keys) or keys[index] != key or seen[index]:
            raise ValueError(f"absent or duplicate key on line {line}")
        seen[index] = 1
        start = ends[index - 1] if index else 0
        if ends[index] - start != int(fields[-1]):
            raise ValueError(f"different dimension on line {line} at diagram {index}")
        for rank in wanted.get(index, ()):
            answers[rank] = (index, rank - start, key, int(fields[-2]))
    if 0 in seen:
        raise ValueError(f"missing graph for diagram {seen.index(0)}")
    return len(keys), ends[-1], answers


def compare_queries(binary, path, answers):
    for rank, (index, local, key, order) in sorted(answers.items()):
        output = check_output([binary, "basis", path, str(rank)], text=True).splitlines()
        expected = f"basis @{rank}  diagram {index}  local {local}  descriptor "
        encoded = "key [" + ", ".join(f"{b:02x}" for b in key) + "]"
        if (len(output) != 4 or not output[0].startswith(expected)
                or output[1] != encoded or output[3] != f"symmetry 1/{order}"):
            raise ValueError(f"query mismatch at rank {rank}")
        print(f"@{rank} diagram {index} local {local} weight 1/{order}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path)
    parser.add_argument("graphs", type=Path)
    parser.add_argument("--queries", type=Path, help="quartic_index executable")
    parser.add_argument("--ranks", type=int, nargs="+", default=[])
    args = parser.parse_args()
    if bool(args.queries) != bool(args.ranks):
        parser.error("supply --queries and --ranks together")
    with args.graphs.open("rb") as source:
        size, dimension, samples = join(args.index, source, args.ranks)
    print(f"matched {size} graph keys and block widths covering {dimension} ranks")
    compare_queries(args.queries, args.index, samples)
