#!/usr/bin/env python3
"""Measure Traces flag automorphism groups of closed quartic mate words."""

import argparse
import csv
from dataclasses import dataclass
import json
from math import factorial, isfinite
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
import tempfile
import time

from frontier_reference import dreadnaut, traces_generators


@dataclass(frozen=True)
class Case:
    name: str
    mate: tuple[int, ...]
    cut: int
    # Exact orders of FULL, CUT and the CUT action on the left cut flags.
    expected: tuple[int, int, int] | None = None

    @property
    def vertices(self):
        return len(self.mate) // 4


def double_ring(n):
    """Slots 0,1 join slots 2,3 at the next vertex."""
    mate = [0] * (4 * n)
    for v in range(n):
        for s in range(2):
            i, j = 4 * v + s, 4 * ((v + 1) % n) + 2 + s
            mate[i], mate[j] = j, i
    return tuple(mate)


FIXTURES = (
    Case("parallel-four", (4, 5, 6, 7, 0, 1, 2, 3), 1, (48, 24, 24)),
    Case("loops-and-parallels", (1, 0, 6, 7, 5, 4, 2, 3), 1, (16, 8, 2)),
    Case("double-ring-3", double_ring(3), 1, (6 * 2**3, 2 * 2**3, 8)),
    Case("double-ring-8", double_ring(8), 4, (16 * 2**8, 2 * 2**8, 8)),
    Case("double-ring-16", double_ring(16), 8, (32 * 2**16, 2 * 2**16, 8)),
    Case("double-loops-12", tuple(i ^ 1 for i in range(48)), 6,
         (8**12 * factorial(12), 8**12 * factorial(6)**2, 1)),
)


@dataclass(frozen=True)
class FlagGraph:
    case: Case
    marked: bool

    @property
    def name(self):
        return f"{self.case.name}-{'cut' if self.marked else 'full'}"

    @property
    def colours(self):
        n = self.case.vertices
        vertices = tuple(int(self.marked and v >= self.case.cut) for v in range(n))
        return vertices + (2,) * len(self.case.mate)

    def adjacency(self):
        n = self.case.vertices
        blocks = [range(n + 4 * v, n + 4 * (v + 1)) for v in range(n)]
        return blocks + [(i // 4, n + j) for i, j in enumerate(self.case.mate)]

    def request(self, *, canonical=False):
        script = dreadnaut(self)
        options = " -m c x\n"
        if options not in script:
            raise ValueError("unexpected Traces options in frontier helper")
        command = " -m c x b\n" if canonical else " -m -c x\n"
        return script.replace(options, command, 1).encode("ascii")


def flag_image(graph, generator):
    case = graph.case
    n = case.vertices
    colours = graph.colours
    if sorted(generator) != list(range(len(colours))):
        raise ValueError("expected a permutation of the incidence graph")
    if any(colours[i] != colours[j] for i, j in enumerate(generator)):
        raise ValueError("generator moves a node to another colour")
    image = [j - n for j in generator[n:]]
    for i, j in enumerate(image):
        if j // 4 != generator[i // 4] or image[case.mate[i]] != case.mate[j]:
            raise ValueError("generator does not preserve flag incidence and mates")
    return image


def group_order(generators):
    from sympy.combinatorics import Permutation, PermutationGroup

    return int(PermutationGroup([Permutation(p) for p in generators]).order())


def evaluate(graph, boundary, data):
    generators, _ = traces_generators(graph, data.decode("ascii"))
    images = [flag_image(graph, p) for p in generators]
    order = group_order(images)
    expected = graph.case.expected
    if expected and order != expected[int(graph.marked)]:
        raise ValueError(f"{graph.name} order {order} differs from its fixture order")
    if not graph.marked:
        return len(images), order, "", ""
    index = {flag: i for i, flag in enumerate(boundary)}
    boundary_order = group_order([[index[p[i]] for i in boundary] for p in images])
    kernel, remainder = divmod(order, boundary_order)
    if remainder or (expected and boundary_order != expected[2]):
        raise ValueError(f"{graph.name} has unexpected boundary image order {boundary_order}")
    return len(images), order, boundary_order, kernel


def alarm(*_):
    raise TimeoutError("Traces child process exceeded its wall limit")


def log_command(log, command, *, source=None, output=None):
    if log is None:
        return
    line = shlex.join(map(str, command))
    for symbol, path in (("<", source), (">", output)):
        if path is not None:
            line += f" {symbol} {shlex.quote(str(path))}"
    with log.open("a", encoding="utf-8") as stream:
        print(f"command: {line}", file=stream)


def run(command, request, timeout, *, timed=True):
    """Measure launch through wait with regular files and Linux per-child CPU."""
    with tempfile.TemporaryFile() as source, tempfile.TemporaryFile() as out, \
            tempfile.TemporaryFile() as err:
        source.write(request)
        source.seek(0)
        if timed:
            start = time.perf_counter_ns()
        process = subprocess.Popen(command, stdin=source, stdout=out, stderr=err,
                                   start_new_session=True)
        try:
            signal.setitimer(signal.ITIMER_REAL, timeout)
            _, status, usage = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
        except BaseException:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            raise
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
        wall_ms = f"{(time.perf_counter_ns() - start) / 1e6:.3f}" if timed else ""
        cpu_ms = f"{(usage.ru_utime + usage.ru_stime) * 1e3:.3f}" if timed else ""
        err.seek(0)
        diagnostic = err.read(400).decode("ascii", errors="replace")
        if process.returncode or diagnostic:
            raise RuntimeError(f"{command[0]} exited {process.returncode} {diagnostic.strip()}")
        out.seek(0)
        return out.read(), wall_ms, cpu_ms


def measure_rss(command, request, timeout, *, report=None, log=None, source=None):
    # GNU time starts from a small process image. A direct wait4 sample
    # can pick up Python's pre-exec high-water mark on Linux.
    if report is None:
        with tempfile.TemporaryDirectory() as directory:
            return measure_rss(command, request, timeout, report=Path(directory) / "rss",
                               log=log, source=source)
    wrapped = ["/usr/bin/time", "-f", "%M", "-o", str(report), *command]
    log_command(log, wrapped, source=source)
    run(wrapped, request, timeout)
    return int(report.read_text(encoding="ascii"))


def mate_word(text):
    try:
        mate = json.loads(text)
    except ValueError as error:
        raise argparse.ArgumentTypeError("expected a JSON array of flag indices") from error
    if not isinstance(mate, list) or not mate or len(mate) % 4:
        raise argparse.ArgumentTypeError("mate length must be a positive multiple of four")
    if any(type(j) is not int or not 0 <= j < len(mate) for j in mate):
        raise argparse.ArgumentTypeError("mate values must be integer flag indices in range")
    if any(i == j or mate[j] != i for i, j in enumerate(mate)):
        raise argparse.ArgumentTypeError("mate must be a fixed-point-free involution")
    return tuple(mate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--case", action="append", choices=[c.name for c in FIXTURES],
                        help="select a fixture (repeatable, default is all)")
    inputs.add_argument("--mate", type=mate_word, help="custom mate word as a JSON array")
    parser.add_argument("--cut", type=int, help="for --mate, number of vertices on the left")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=30, help="seconds per child process")
    parser.add_argument("--dreadnaut", default="dreadnaut")
    parser.add_argument("--artifacts", type=Path, help="new directory for inputs and raw traces")
    parser.add_argument("--validate-only", action="store_true", help="validate without measuring")
    parser.add_argument("--command-log", type=Path, help="append subprocess commands to this file")
    args = parser.parse_args()
    if args.repeat < 1:
        parser.error("--repeat must be positive")
    if not isfinite(args.timeout) or args.timeout <= 0:
        parser.error("--timeout must be positive and finite")
    if args.mate is not None:
        if args.cut is None or not 0 <= args.cut <= len(args.mate) // 4:
            parser.error("--cut must be between zero and the number of vertices")
        cases = [Case("custom", args.mate, args.cut)]
    else:
        if args.cut is not None:
            parser.error("--cut requires --mate")
        cases = [c for c in FIXTURES if args.case is None or c.name in args.case]
    if args.artifacts:
        args.artifacts.mkdir(parents=True)

    command = [args.dreadnaut]
    signal.signal(signal.SIGALRM, alarm)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["case", "operation", "sample", "vertices", "flags", "cut_after",
                     "cut_edges", "mate", "generators", "order", "boundary_image_order",
                     "boundary_kernel_order", "wall_ms", "cpu_ms", "separate_maxrss_kib",
                     "input_bytes", "output_bytes"])
    for case in cases:
        split = 4 * case.cut
        boundary = [i for i in range(split) if case.mate[i] >= split]
        mate = json.dumps(case.mate, separators=(",", ":"))
        jobs = []
        for marked in (False, True):
            graph = FlagGraph(case, marked)
            request = graph.request()
            jobs.append((graph, request))
            if args.artifacts:
                (args.artifacts / f"{graph.name}.dre").write_bytes(request)
        for sample in range(1, args.repeat + 1):
            full_order = None
            for graph, request in jobs:
                stem = f"{graph.name}-{sample}"
                source = args.artifacts / f"{graph.name}.dre" if args.artifacts else None
                output = args.artifacts / f"{stem}.traces" if args.artifacts else None
                log_command(args.command_log, command, source=source, output=output)
                data, wall_ms, cpu_ms = run(command, request, args.timeout,
                                           timed=not args.validate_only)
                result = evaluate(graph, boundary, data)
                order = result[1]
                if graph.marked:
                    if full_order % order:
                        raise ValueError(f"{graph.name} order does not divide the full order")
                else:
                    full_order = order
                peak = ""
                if not args.validate_only:
                    report = args.artifacts / f"{stem}.rss" if args.artifacts and args.command_log else None
                    peak = measure_rss(command, request, args.timeout, report=report,
                                       log=args.command_log, source=source)
                if output:
                    output.write_bytes(data)
                operation = "CUT" if graph.marked else "FULL"
                writer.writerow([case.name, operation, sample, case.vertices, len(case.mate),
                                 case.cut, len(boundary), mate, *result, wall_ms, cpu_ms,
                                 peak, len(request), len(data)])
                sys.stdout.flush()


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, ValueError, ImportError) as error:
        sys.exit(f"glued_reference: {error}")
