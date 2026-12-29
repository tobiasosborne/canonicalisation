"""Replay packed quartic directories and test the public CLI end to end.

Run with python3 tests/quartic_index.py INDEX PRODUCER CHECKER [MAX_DEGREE].
"""

from itertools import combinations_with_replacement
from pathlib import Path
import subprocess
import sys
import tempfile
from quartic_join import compare_queries, join


def run(*command, data=b"", expect=True):
    done = subprocess.run([str(x) for x in command], input=data, capture_output=True)
    if expect != (done.returncode == 0):
        raise AssertionError((command, data[:100], done.stdout, done.stderr))
    return done.stdout


def pack(n, lines):
    """Sort uncompressed triangles, then independently pack the sorted rows."""
    buf = bytearray(b"QUARTIC\x01" + bytes([n]))
    rows = sorted([list(map(int, row.split())) for row in lines], reverse=True)
    end = 0
    for degree, *row in rows:
        assert degree == n
        end += row[-1]
        pairs = combinations_with_replacement(range(n), 2)
        digits = [j for (_, j), m in zip(pairs, row[:-2], strict=True) for _ in range(m)]
        assert len(digits) == 2*n
        buf.extend(bytes.fromhex("".join(format(x, "x") for x in digits)))
        buf.extend(end.to_bytes(4, "little"))
    return bytes(buf), len(rows), end


def main(index, producer, checker, maximum=7):
    with tempfile.TemporaryDirectory() as directory:
        for n in range(int(maximum)+1):
            path = Path(directory) / f"atlas-{n}.idx"
            run(index, "build", n, path)
            graphs = run(producer, "export", n).splitlines()
            expected, rows, end = pack(n, graphs)
            assert path.read_bytes() == expected
            size, dimension, answers = join(path, reversed(graphs), [0, end//2, end-1])
            assert (size, dimension) == (rows, end)
            compare_queries(index, path, answers)
            for bad in [graphs[:-1], graphs + graphs[:1],
                        [graphs[0].rsplit(b" ", 1)[0] + b" 999999"] + graphs[1:]]:
                try:
                    join(path, bad)
                except ValueError:
                    continue
                raise AssertionError("invalid graph census matched index")
            run(index, "verify", path)
            for k in sorted({0, end//2, end-1} if n < 6 else {end//2}):
                rust = run(index, "basis", path, k).splitlines()[0]
                lean = run(checker, path, k).splitlines()
                assert lean == [f"indexed degree {n}  diagrams {rows}  basis {end}".encode(), rust]
                # Feed the actual mate words of an expanded element back as
                # raw input. The right-hand side uses just its global rank.
                terms = run(index, "expand", path, k).splitlines()[4:]
                eq = b"\n".join(terms) + f"\n=\n1 @{k}\n".encode()
                assert run(index, "compare", path, data=eq) == b"identity\n"
            print(f"degree {n}  diagrams {rows}  basis {end}", flush=True)

        # The three hand-checked degree-two rows all have width one.
        # Swapping keys preserves all local numbers and the orbit sum.
        path = Path(directory) / "quadratic.idx"
        header = b"QUARTIC\x01\x02"
        a, b, c = b"\x00\x11", b"\x01\x11", b"\x11\x11"
        one, two, three = (i.to_bytes(4, "little") for i in [1,2,3])
        good = header + a + one + b + two + c + three
        path.write_bytes(good)
        run(index, "verify", path)
        run(checker, path)
        run(checker, path, 3, expect=False)
        crossed = [4, 7, 5, 6, 0, 2, 3, 1]
        assert run(index, "rank", path, *crossed).splitlines()[:4] == (
            run(index, "diagram", path, 2).splitlines())
        run(index, "rank", path, 1, 0, 3, 2, expect=False)
        for word in [0, 1, 2, (1 << 64)-1]:
            # For three choices the rejection cut is exactly one.
            for cmd, lookup in [("sample", "basis"), ("sample-diagram", "diagram")]:
                if word:
                    assert run(index, cmd, path, word) == run(index, lookup, path, (word-1) % 3)
                else:
                    run(index, cmd, path, word, expect=False)
        assert run(producer, "ordinary-reduce", 4, 5, 6, 7, 0, 1, 2, 3).splitlines()[-1] == (
            b"-2/1 * [4, 6, 7, 5, 0, 3, 1, 2]")
        assert run(index, "compare", path, data=b"1 4 7 5 6 0 2 3 1\n") == (
            b"separating @2  -1/1 != 0/1\n-1/1 @2\n")
        for bad in [b"", good[:-1], good[:-6], good+b"\x00", good + c + three,
                    header + b + one + a + two + c + three,
                    header + a + one + a + two + c + three,
                    header + a + two + b + two + c + three,
                    header + a + one + b + two + c + one,
                    header + b"\x02\x11" + one + b + two + c + three,
                    b"QUARTIC\x02" + good[8:]]:
            path.write_bytes(bad)
            run(checker, path, expect=False)
            run(index, "verify", path, expect=False)


if __name__ == "__main__":
    main(*sys.argv[1:])
