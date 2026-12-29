"""Compare the census with the periods published by Paul-Hermann Balduf.

The data are at https://doi.org/10.5683/SP3/NLEDGH under CC BY 4.0. They are
not part of this repository. This program downloads them on request, verifies
their digests and passes the graphs to the primitive_census example. Through
13 loops the files claim to contain all completed primitive graphs. The later
ones are samples, of which a prefix can be used.

Each graph occurs in the data as a list of edges and as a Nickel index. Both
are read and compared. The published group order, the number of decompletions
and the number of 3-vertex cuts are compared with the values computed here.
"""

import argparse
import bz2
from hashlib import md5, sha256
from pathlib import Path
import re
import subprocess
import sys
import urllib.request

URL = "https://borealisdata.ca/api/access/datafile/"
COMPLETE = 13
# Loops: file number, name and MD5 digest in the catalogue of the repository.
FILES = {
    3: (719015, "periods_03.csv", "dd92820459da7238c32baa787e07eca7"),
    4: (719013, "periods_04.csv", "ff1f909fcd4c5a5dc5782355ffd02599"),
    5: (719019, "periods_05.csv", "5c12475daf202d7f94260315afa6a571"),
    6: (719014, "periods_06.csv", "b0e4b387477225967f13f408ec7219ef"),
    7: (719018, "periods_07.csv", "ca7315f86697e85706512d5e4fc0ea5c"),
    8: (719016, "periods_08.csv", "97727a2f73b2541d2f336b9dc67b321a"),
    9: (719017, "periods_09.csv", "26187aac60627e6b42e108d9bb4fe7ab"),
    10: (719007, "periods_10.csv", "192acd538c9dda46a96118f961a98966"),
    11: (719006, "periods_11.csv.bz2", "fec495c203e36237ec386de9f2077983"),
    12: (719008, "periods_12.csv.bz2", "d36ecd1dd5eebcb5eabbc0705f16772b"),
    13: (719002, "periods_13.csv.bz2", "9473eb0afd76340ed5c7b104b3902e0d"),
    14: (718998, "periods_14.csv.bz2", "691b123d825af2a719402908f3525344"),
    15: (719000, "periods_15.csv.bz2", "cb6e2d40799ccdf9557e1890acf97e02"),
    16: (718999, "periods_16.csv.bz2", "0c2814a3c68af81257c843a66931557b"),
    17: (718997, "periods_17.csv.bz2", "1ae860ebac4010aab5906b38bcc85db4"),
    18: (718996, "periods_18.csv.bz2", "bdb720f1f2900b8e8b8497eeb4dd30f4"),
}
# SHA-256 digests of the first PREFIX bytes of the largest files.
PREFIX = 8 << 20
PREFIXES = {
    15: "8f83a71b7b998c6af60137961e2e9b56123e0ce5c4d900917168adb7f01f5d1c",
    16: "5c69f8a496df2cbdc51270a0581cf531d6d6f1c77daa5114d2f514adc53eb7f5",
    17: "cc14c2b003ccb82a684bbe7570408a0ff9e3f3a9bbeea2601e651b2ce6ddbd31",
    18: "2c3dcff374f3488d0b5078377b373a9f4d047c8a5b0b27e78f1ac71dfa48f8ce",
}
EDGE = re.compile(r"\[\{(\d+),(\d+)\},1\]")


def fetch(url, path, limit=None):
    """Stream to a temporary name, so that an interrupted file is not reused."""
    print(f"fetching {url}", file=sys.stderr)
    headers = {"Range": f"bytes=0-{limit - 1}"} if limit else {}
    request = urllib.request.Request(url, headers=headers)
    partial = path.with_suffix(path.suffix + ".part")
    left = limit or float("inf")
    with urllib.request.urlopen(request, timeout=120) as source, partial.open("wb") as out:
        while left and (block := source.read(min(1 << 20, left))):
            out.write(block)
            left -= len(block)
    partial.rename(path)


def digest(path, method):
    state = method()
    with path.open("rb") as file:
        while block := file.read(1 << 20):
            state.update(block)
    return state.hexdigest()


def locate(cache, loops, download):
    """A verified file and whether it is only a prefix."""
    number, name, checksum = FILES[loops]
    prefix = loops in PREFIXES and not (cache / name).exists()
    path = cache / (name + ".prefix" if prefix else name)
    if not path.exists():
        if not download:
            raise SystemExit(f"{path} is missing, use --fetch")
        cache.mkdir(parents=True, exist_ok=True)
        fetch(f"{URL}{number}", path, PREFIX if prefix else None)
    found = digest(path, sha256 if prefix else md5)
    if found != (PREFIXES[loops] if prefix else checksum):
        raise SystemExit(f"{path} has the unexpected digest {found}")
    return path, prefix


def lines(path, prefix):
    """Decoded complete lines. A prefix usually ends within a line."""
    if prefix:
        decoder, rest = bz2.BZ2Decompressor(), b""
        with path.open("rb") as file:
            while block := file.read(1 << 18):
                *whole, rest = (rest + decoder.decompress(block)).split(b"\n")
                yield from (line.decode() for line in whole)
    else:
        with (bz2.open if path.suffix == ".bz2" else open)(path, "rt") as file:
            yield from file


def nickel(text):
    """Edges u-v with u < v from the lists of neighbours not named before."""
    rows = text.strip().removeprefix("/").split("/")
    return sorted((i, int(c, 36)) for i, row in enumerate(rows) for c in row)


def record(line, complete):
    """Order, number of decompletions, product flag and edges of one graph."""
    fields = [field.strip() for field in line.split(";")]
    edges = sorted(tuple(map(int, edge)) for edge in EDGE.findall(fields[4]))
    if edges != nickel(fields[0]) or fields[4].count("{") != len(edges):
        raise ValueError(f"two different graphs in {line[:200]}")
    triples = int(fields[11].split(",")[0])
    # Zero can also mean that the number of cuts was not computed.
    product = 1 if triples else 0 if complete else "?"
    words = [f"{a}-{b}" for a, b in edges]
    return " ".join([fields[7], fields[8], str(product), *words])


def compare(binary, path, loops, prefix):
    complete = loops <= COMPLETE
    command = [binary, "check", str(loops + 2)] + ["--complete"] * complete
    with subprocess.Popen(command, stdin=subprocess.PIPE, text=True) as process:
        try:
            for line in lines(path, prefix):
                if not line.startswith("#"):
                    process.stdin.write(record(line, complete) + "\n")
        except BrokenPipeError:
            pass
        finally:
            try:
                process.stdin.close()
            except BrokenPipeError:
                pass
    if process.returncode:
        raise SystemExit(f"disagreement at {loops} loops")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("binary", help="primitive_census example")
    parser.add_argument("--loops", type=int, nargs="*", default=list(range(3, 12)))
    parser.add_argument("--cache", type=Path, default=Path("target/periods-data"))
    parser.add_argument("--fetch", action="store_true", help="download missing files")
    args = parser.parse_args()
    for loops in args.loops:
        path, prefix = locate(args.cache, loops, args.fetch)
        kind = "prefix" if prefix else "all" if loops <= COMPLETE else "sample"
        print(f"{loops} loops, {kind} of {FILES[loops][1]}", flush=True)
        compare(args.binary, path, loops, prefix)


if __name__ == "__main__":
    main()
