"""Optional graph-by-graph comparison with two independent arXiv ancillary files.

Read only the graph field of the Maple tables. Never run downloaded code.
"""

import argparse
import ast
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tarfile
import urllib.request

CACHE = Path("target/primitive-reference")
ARCHIVES = {
    "1603.04289": (
        "d34bc7c5aac50271a2ac2a3661851f274a6576b778eac508d4717840ffa95811",
        "anc/Periods",
        "093d458994903b3b397f3ce3cd5cc9578221c065e5a6b3fb0947abf1b2ddce19",
    ),
    "1812.08751": (
        "01cd7ce9a75618a4c5facbc86402e3c5732dc66c00fb7877931d86fca7c3f55d",
        "anc/graph_transforms_results.txt",
        "ab109b311ab7fd2e8175227ffb0fc2d5eb14bf33568653d41569b8d5a558a7bf",
    ),
}


def source(paper, fetch):
    digest, member, expected = ARCHIVES[paper]
    path = CACHE / f"{paper}.tgz"
    if fetch and not path.exists():
        CACHE.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(f"https://arxiv.org/src/{paper}", timeout=60) as f:
            data = f.read(16 * 1024 * 1024)
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"{paper} source digest changed")
        path.write_bytes(data)
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"bad archive {path}")
    with tarfile.open(path) as archive:
        data = archive.extractfile(member).read()
    if sha256(data).hexdigest() != expected:
        raise ValueError(f"bad member {member}")
    return data.decode().splitlines()


def input_graphs(periods, loops):
    rows = []
    for line in periods:
        if not line.startswith(f"Period[{loops},"):
            continue
        i = len(rows) + 1
        prefix = f"Period[{loops},{i}]:=[["
        assert line.startswith(prefix)
        field = line[len(prefix):].split("]", 1)[0]
        edges = re.findall(r"\{(\d+), (\d+)\}", field)
        assert ", ".join("{" + u + ", " + v + "}" for u, v in edges) == field
        assert len(edges) == 2 * (loops + 2)
        row = [loops + 2] + [int(v) - 1 for edge in edges for v in edge]
        rows.append(" ".join(map(str, row)) + "\n")
    return rows


def references(lines, loops, size):
    def index(label):
        l, i = map(int, label.split(","))
        assert l == loops and 1 <= i <= size
        return i

    ref = {i: [set(), set(), set(), {i}] for i in range(1, size + 1)}
    seen = set()
    for line in lines:
        if line.startswith(f"'{loops},"):
            name, *classes = ast.literal_eval(line.strip())
            i = index(name)
            assert i not in seen and len(classes) == 4
            seen.add(i)
            ref[i] = [set(map(index, group)) for group in classes]
    return ref


def components(ids, maps):
    result = {v: {v} for v in ids}
    for graph in maps:
        for i in ids:
            for j in graph[i]:
                union = result[i] | result[j]
                for v in union:
                    result[v] = union
    return result


def compare(binary, periods, transforms, loops, size, extra_count):
    rows = input_graphs(periods, loops)
    assert len(rows) == size
    ref = references(transforms, loops, size)
    data = subprocess.run(
        [binary, "relations"], input="".join(rows), text=True, capture_output=True
    )
    if data.returncode:
        raise ValueError(data.stderr)
    links = {kind: {v: set() for v in ref} for kind in ("fourier", "twist", "split")}
    words = {}
    for line in data.stdout.splitlines():
        op, label, *fields = line.split()
        i = int(label) + 1
        assert i in ref
        if op == "W":
            assert i not in words and len(fields) == 1
            words[i] = int(fields[0]) + 1
        else:
            assert op == "M"
            target, kind = fields
            j = int(target) + 1
            assert j in ref and i != j and j not in links[kind][i]
            links[kind][i].add(j)
    assert len(words) == size
    f = components(ref, [links["fourier"]])
    t = components(ref, [links["twist"]])
    all_moves = components(ref, links.values())
    extras = []
    for i, (fourier, twist, split, group) in ref.items():
        assert f[i] == fourier | {i}, (loops, i, "fourier")
        assert t[i] == twist | {i}, (loops, i, "twist")
        assert all_moves[i] == group and words[i] == min(group), (loops, i, "class")
        assert split <= links["split"][i], (loops, i, "split")
        extras.extend((i, j) for j in links["split"][i] - split)
    assert len(extras) == extra_count
    print(f"{loops} loops, {size} graph labels, {len(set(words.values()))} classes,"
          f" {len(extras)} extra directed splits within published classes")


def compare_extended(binary, fetch):
    # A separate numbering and separate source. Do not feed any period
    # or error field into the solver. Group exact printed strings only
    # after all the witnessed classes have been produced.
    import primitive_census_data as data

    cache = Path("target/periods-data")
    for loops, size in enumerate([11, 41, 190, 1182, 8687], 7):
        path, prefix = data.locate(cache, loops, fetch)
        assert not prefix
        graphs = []
        estimates = []
        for line in data.lines(path, prefix):
            if line.startswith("#"):
                continue
            _, _, product, *edges = data.record(line, True).split()
            if product != "0":
                continue
            graphs.append(str(loops + 2) + " " + " ".join(edges).replace("-", " ") + "\n")
            estimates.append(tuple(s.strip() for s in line.split(";")[2:4]))
        assert len(graphs) == size
        result = subprocess.run(
            [binary, "extended"], input="".join(graphs), text=True, capture_output=True
        )
        if result.returncode:
            raise ValueError(result.stderr)
        reps = []
        for line in result.stdout.splitlines():
            if line.startswith("W "):
                _, i, root = line.split()
                assert int(i) == len(reps) and 0 <= int(root) <= int(i)
                reps.append(int(root))
        assert len(reps) == size
        first = {}
        for i, pair in enumerate(estimates):
            assert reps[i] == first.setdefault(pair, i), (loops, i, reps[i], first[pair])
        print(f"{loops} loops, {size} irreducibles, {len(first)} extended classes"
              " agree with grouping by stored (estimate, uncertainty)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--fetch", action="store_true")
    parser.add_argument("--balduf", action="store_true",
                        help="also check the extended partition against the period data")
    args = parser.parse_args()
    periods, transforms = [source(paper, args.fetch) for paper in ARCHIVES]
    for loops, (count, extras) in enumerate(
        [(11, 2), (41, 0), (190, 18), (1182, 20), (8687, 46)], 7
    ):
        compare(args.binary, periods, transforms, loops, count, extras)
    if args.balduf:
        compare_extended(args.binary, args.fetch)


if __name__ == "__main__":
    main()
