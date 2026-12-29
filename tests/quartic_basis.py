"""Cross-language checks for each quartic topology and rational basis.

Build the release Rust example and both Lean executables first.
Pass the producer, basis checker, atlas checker, and optionally a maximum
degree (default 7).
"""

from pathlib import Path
import subprocess
import sys
import tempfile


def main(producer, checker, atlas, maximum=7):
    expected = [(1, 1), (1, 1), (3, 3), (7, 8), (20, 26), (56, 90),
                (187, 409), (654, 2246), (2705, 16396), (12587, 150728)]
    if not 0 <= int(maximum) < len(expected):
        raise ValueError("the cross-check has fixtures for degrees 0 through 9")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "rows.basis"

        def verify(degree, data, accepted, ordinary=False):
            path.write_bytes(data)
            mode = ["--ordinary"] if ordinary else []
            result = subprocess.run([checker, *mode, str(degree), path], capture_output=True)
            if accepted:
                if result.returncode:
                    raise RuntimeError(result.stderr.decode())
                rows, dimension = expected[degree]
                message = f"checked {rows} rows, {dimension} basis elements"
                if result.stdout.decode().strip() != message:
                    raise RuntimeError(result.stdout.decode())
                print(degree, "ordinary" if ordinary else "Fourier", message, flush=True)
            elif result.returncode == 0 or b"basis row" not in result.stderr:
                raise RuntimeError(f"mutation check failed for {data!r}: {result.stderr!r}")

        # The double loop has order eight and multiplier 1 + 2 omega.
        verify(1, b"1 2 8 1 0 1 2 1\n", True)
        for bad in [b"1 2 4 1 0 1 2 1", b"1 1 8 1 0 1 2 1", b"1 2 8 0",
                    b"1 2 8 1 1 1 2 1", b"1 2 8 1 0 1 1 1", b"1 2 8 1 0 1 2 0",
                    b"1 2 8 1 0 1 2 2", b"1 2 8 1 0 1 2", b"1 2 8 1 0 1 2 1 junk"]:
            verify(1, bad + b"\n", False)
        # Each line is a valid contraction basis, but neither a duplicated
        # row nor the empty file is a complete degree-one atlas.
        for data in [b"", b"1 2 8 1 0 1 2 1\n"*2]:
            path.write_bytes(data)
            result = subprocess.run([checker, "1", path], capture_output=True)
            if result.returncode == 0 or b"atlas coverage failed" not in result.stderr:
                raise RuntimeError(f"coverage mutation failed for {data!r}")
        # Mask zero vanishes on the double loop. The other mutations
        # test an out-of-domain word and a repeated dependent column.
        verify(1, b"1 2 8 1 1\n", True, True)
        verify(1, b"1 2 8 1 0\n", False, True)
        verify(1, b"1 2 8 1 2\n", False, True)
        verify(3, b"3 0 2 2 0 2 0 48 2 0 0\n", False, True)
        for n in range(int(maximum)+1):
            data = subprocess.check_output([producer, "basis", str(n)])
            export = subprocess.check_output([producer, "export", str(n)])
            width = 3 + n*(n+1)//2
            ordinary = subprocess.check_output([producer, "monomials", str(n)])
            for certificate in (data, ordinary):
                projected = [b" ".join(line.split()[:width]) for line in certificate.splitlines()]
                if projected != export.splitlines():
                    raise RuntimeError(f"basis and topology exports disagree at {n}")
            subprocess.run([atlas, str(n)], input=export, check=True)
            verify(n, data, True)
            verify(n, ordinary, True, True)


if __name__ == "__main__":
    main(*sys.argv[1:])
