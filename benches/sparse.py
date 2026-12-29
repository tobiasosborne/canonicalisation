#!/usr/bin/env python3
"""Measure graph labelling, signed witness production and written replay on Linux.

Generate the pinned inputs afresh. Setup, generation and output comparisons
are outside process timings. The optional Traces comparison uses the input
generator of frontier_reference.py. No graph solver calls another.
"""
import argparse
import contextlib
import csv
from decimal import Decimal
import io
import os
from pathlib import Path
import random
import re
import signal
import subprocess
import sys
import tempfile
import time

from frontier import Graph, emit, public, synthetic
from frontier_reference import dreadnaut

ROOT = Path(__file__).resolve().parents[1]


def measure(command, rss_sample, stdin=None):
    """Use regular files for both programs, and collect per-child CPU via wait4."""
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        if stdin:
            stdin.seek(0)
        start = time.perf_counter_ns()
        process = subprocess.Popen(command, stdin=stdin or subprocess.DEVNULL,
                                   stdout=out, stderr=err)
        try:
            signal.alarm(900)
            _, status, usage = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
        except BaseException:
            process.kill()
            process.wait()
            raise
        finally:
            signal.alarm(0)
        wall = (time.perf_counter_ns() - start) / 1e6
        cpu = (usage.ru_utime + usage.ru_stime) * 1e3
        out.seek(0)
        err.seek(0)
        data, diagnostic = out.read(), err.read()
        if process.returncode or diagnostic.strip():
            raise RuntimeError(f"{command} failed ({process.returncode}): {diagnostic[:400]}")
        # On Linux wait4's high-water mark can include the Python image
        # inherited before exec. Take a separate GNU time sample instead.
        peak = ""
        if rss_sample:
            if stdin:
                stdin.seek(0)
            memory = subprocess.run(["/usr/bin/time", "-f", "%M", *command],
                                    stdin=stdin or subprocess.DEVNULL,
                                    capture_output=True, check=True, timeout=900)
            peak = int(memory.stderr.strip())
        return data, (f"{wall:.3f}", f"{cpu:.3f}", peak, len(data))


def relabel(g, seed):
    rng = random.Random(seed)
    p = list(range(len(g.colours)))
    rng.shuffle(p)
    colours = [0] * len(p)
    for x, y in enumerate(p):
        colours[y] = g.colours[x]
    edges = [(p[u], p[v]) for u, v in g.edges]
    rng.shuffle(edges)
    return Graph(g.name, tuple(colours), tuple(edges))


def key(g, data, order):
    tag, count, image, gens, *records = data.decode("ascii").splitlines()
    assert tag == "sparse-graph-v1" and count == f"order {order}"
    assert gens == f"generators {len(records)}"
    n = len(g.colours)
    assert image.split()[:2] == ["image", str(n)]
    p = list(map(int, image.split()[2:]))
    assert sorted(p) == list(range(n))
    colours = [0] * n
    for i, j in enumerate(p):
        colours[j] = g.colours[i]
    return colours, sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in g.edges)


def traces_check(data, order):
    result = re.search(rb"grpsize=([.e+\d]+); (\d+) gens?;", data)
    assert result
    # CFI orders are rounded by dreadnaut. The independent exact group
    # comparison is separate from this timing harness.
    printed = Decimal(result[1].decode("ascii"))
    assert Decimal(order).quantize(printed) == printed


def timeout(*_):
    raise TimeoutError("900 second child time limit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--public", action="store_true", help="measure the six pinned large cases")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--seed", type=int, default=617)
    parser.add_argument("--producer", type=Path, default=ROOT / "target/release/canon-sparse")
    parser.add_argument("--checker", type=Path, default=ROOT / "lean/.lake/build/bin/canon-sparse-check")
    parser.add_argument("--cache", type=Path, default=ROOT / "target/frontier")
    parser.add_argument("--dreadnaut", type=Path, help="also time Traces via this executable")
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    signal.signal(signal.SIGALRM, timeout)
    with (ROOT / "docs/data/frontier.csv").open() as source:
        expected = {r["case"]: r for r in csv.DictReader(source)}
    graphs = public(args.cache, False) if args.public else synthetic()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "input", "sample", "operation", "sign", "order", "wall_ms",
                     "cpu_ms", "separate_maxrss_kib", "output_bytes"])
    with tempfile.TemporaryDirectory() as output:
        out = Path(output)
        for g in graphs:
            order = int(expected[g.name]["order"])
            with contextlib.redirect_stdout(io.StringIO()):
                emit(out, g, args.seed)
            canonical = None
            first = {}
            for suffix, graph in [("", g), ("-moved", relabel(g, args.seed))]:
                dimacs = out / (g.name + suffix + ".dimacs")
                dimacs.write_text(graph.dimacs())
                dre = dimacs.with_suffix(".dre")
                dre.write_text(dreadnaut(graph))
                for i in range(1, args.repeat + 1):
                    def record(operation, sign, sample):
                        writer.writerow([g.name, "moved" if suffix else "original", i, operation,
                                         sign, order, *sample])
                        sys.stdout.flush()

                    data, sample = measure([args.producer, "--graph", dimacs], i == 1)
                    rep = key(graph, data, order)
                    if canonical is None:
                        canonical = rep
                    assert canonical == rep
                    record("graph", "", sample)
                    if args.dreadnaut:
                        with dre.open("rb") as stream:
                            data, sample = measure([args.dreadnaut], i == 1, stdin=stream)
                        traces_check(data, order)
                        record("traces", "", sample)
                    for mode in ("symmetric", "alternating"):
                        file = out / f"{g.name}-{mode}{suffix}.tensor"
                        proof = file.with_suffix(".witness")
                        data, sample = measure([args.producer, "--witness", file], i == 1)
                        proof.write_bytes(data)
                        tag, result, word, *_ = data.decode("ascii").splitlines()
                        assert tag == "sparse-tensor-v1"
                        sign = result.split()[1]
                        alt = mode == "alternating"
                        assert (sign == "0") == (alt and expected[g.name]["alternating_zero"] == "1")
                        before, representative = first.setdefault(mode, (sign, word))
                        assert representative == word
                        assert sign == ({"+": "-", "-": "+", "0": "0"}[before]
                                        if suffix and alt else before)
                        record(mode, sign, sample)
                        data, sample = measure([args.checker, file, proof], i == 1)
                        outcome = "zero" if sign == "0" else "transport " + sign
                        assert data.startswith(f"verified {outcome}, ".encode("ascii"))
                        assert data.rstrip().endswith(f"at least {order} vertex maps".encode("ascii"))
                        record("replay-" + mode, sign, sample)


if __name__ == "__main__":
    main()
