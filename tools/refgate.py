#!/usr/bin/env python3
"""Compare the C path to the sealed Julia records without a Julia dependency.

Default: replay a fixed cross-section of the frozen corpus, including the two
historically slow T3 paths. --full replays each case in the corpus manifest
(after make corpus). --live also reruns ref-b and checks its records, using
the Julia executable named by JULIA. No packages are installed.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import gen_cases

ROOT = Path(__file__).resolve().parents[1]
VECTORS = ROOT / "refs/vectors"
SAMPLE = VECTORS / "ref-b-sample.tsv"
# From refs/compare/runs/2026-10-19-m0/README.md. ref-a adds a comment
# header. The seven fields in every actual record must match byte for byte.
SEALED = {
    "golden": "45a2dbb5cbf47b8173578128174bf134c187fb8c12aca335ae69ebb4d2a77bab",
    "T1": "53a77cf67d269a613797dd27606fbaf6559640573e5476df4d8aaacd99e2716a",
    "T2": "8f4ccf0ac60cb4d8311c6cf2e05284611b835d307a2c32b8e1fc4263695467e6",
    "T3": "5aae28567574e480174d755c5ffbc13404bf4dacdaf0ed0d28a844e70b85b080",
}


def sample_cases():
    """Four cases per (objective, root kind) plus golden and T3 regressions."""
    cases = json.loads((VECTORS / "golden.json").read_text())["p1_cases"]
    seen = Counter()
    # The first ten groups are the same prefix as the 200-group T2 file.
    for case in gen_cases.generate("T2", 20261013, 10)["cases"]:
        key = case["objective_tag"], case["object"]["kind"]
        if seen[key] < 4:
            seen[key] += 1
            cases.append(case)
    if len(seen) != 28 or min(seen.values()) != 4:
        raise ValueError(f"T2 sample lost coverage: {seen}")
    t3 = gen_cases.generate("T3", 20261013, 50)["cases"]
    cases.extend(t3[i - 1] for i in (1, 38, 77, 535, 536, 923, 924))
    return cases


def records(argv, cases, env=None):
    """Reject duplicate, malformed, missing, reordered and unexpected records."""
    raw = subprocess.check_output(argv, env=env)
    rows = [line for line in raw.splitlines() if not line.startswith(b"#")]
    ids = [c["id"].encode() for c in cases]
    if (len(set(ids)) != len(ids) or any(row.count(b"\t") != 6 for row in rows) or
            [row.split(b"\t", 1)[0] for row in rows] != ids):
        raise ValueError(f"invalid or incomplete output from {argv[0]}")
    return b"\n".join(rows) + b"\n"


def compare_records(expected, actual):
    if actual == expected:
        return
    names = ("case", "objective", "status", "trace", "bytes", "witness/sign", "group")
    for a, b in zip(expected.splitlines(), actual.splitlines()):
        if a != b:
            left, right = a.split(b"\t"), b.split(b"\t")
            diff = [k for k, x, y in zip(names, left, right) if x != y]
            raise ValueError(f"{left[0].decode()}: mismatching fields {diff}")
    raise ValueError("record count or framing mismatch")


def check(cli, live, tier, path, cases):
    actual = records([sys.executable, ROOT / "refs/ref-a/run_cases.py", "--cli", cli, path], cases)
    digest = hashlib.sha256(actual).hexdigest()
    if live:
        env = dict(os.environ, JULIA_PKG_OFFLINE="true", JULIA_NUM_THREADS="1")
        julia = os.environ.get("JULIA", "julia")
        independent = records([julia, "--startup-file=no", ROOT / "refs/ref-b/run.jl", path],
                              cases, env)
        compare_records(independent, actual)
    if tier == "sample":
        compare_records(SAMPLE.read_bytes(), actual)
    elif digest != SEALED[tier]:
        raise ValueError(f"{tier} disagrees with sealed ref-b, got {digest}. "
                         "Run with --live for field diagnostics.")
    print(f"{tier}: {len(cases)} records match sealed ref-b, SHA-256 {digest}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cli", type=Path, default=os.environ.get("CANON_CLI",
                                                                  ROOT / "build/make/canon-cli"))
    parser.add_argument("--live", action="store_true")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    cli = args.cli.resolve()
    try:
        if args.full:
            manifest = VECTORS / "generated/MANIFEST.json"
            if gen_cases.check_manifest(manifest):
                return 1
            golden = VECTORS / "golden.json"
            check(cli, args.live, "golden", golden, json.loads(golden.read_text())["p1_cases"])
            for entry in json.loads(manifest.read_text())["files"]:
                path = manifest.parent / entry["file"]
                check(cli, args.live, entry["tier"], path, json.loads(path.read_text())["cases"])
        else:
            with tempfile.TemporaryDirectory(prefix="canon-refgate-") as workdir:
                path = Path(workdir) / "cases.json"
                cases = sample_cases()
                path.write_text(json.dumps({"schema": "cases-1", "cases": cases}))
                check(cli, args.live, "sample", path, cases)
    except (OSError, ValueError, subprocess.CalledProcessError) as err:
        print(f"refgate: {err}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
