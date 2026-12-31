#!/usr/bin/env python3
"""Measure quartic flag labelling, certificate production and replay on Linux."""

import argparse
from contextlib import nullcontext
import csv
from math import factorial, isfinite
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time

from frontier import Graph
from frontier_reference import traces_generators
from glued_reference import FIXTURES, FlagGraph, flag_image, group_order, log_command

ROOT = Path(__file__).resolve().parents[1]
OPERATIONS = ('graph', 'cover', 'cover-check', 'glued', 'glued-check')
FIELDS = (
    'case', 'colouring', 'sample', 'operation', 'vertices', 'flags', 'cut_after',
    'timeout_s', 'max_nodes', 'status', 'exit_code', 'wall_ms', 'cpu_ms', 'maxrss_kib',
    'input_bytes', 'instance_file_bytes', 'certificate_bytes', 'stdout_bytes',
    'stderr_bytes', 'output_bytes', 'order', 'full_order', 'marked_order', 'matchings',
    'generators', 'refinement_nodes', 'claimed_proof_nodes', 'emitted_proof_nodes',
    'copied_branches', 'detail',
)
WORK_FIELDS = ('traces_nodes', 'full_generators', 'marked_generators')


def require(condition, message):
    if not condition:
        raise ValueError(message)


class ValidationLimit(Exception):
    """The independent subgroup calculation exceeded its work limit."""


def deadline(*_):
    raise TimeoutError


def reap(process, seconds):
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        _, status, usage = os.wait4(process.pid, 0)
        process.returncode = os.waitstatus_to_exitcode(status)
        return usage
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def measure(command, output, timeout, source=None, *, timed=True, log=None):
    """Run one child, using GNU time for post-exec RSS when measuring."""
    error = output.with_suffix('.stderr')
    rss = output.with_suffix('.rss')
    wrapped = ['/usr/bin/time', '-q', '-f', '%M', '-o', rss, *command] if timed else command
    result = {}
    log_command(log, wrapped, source=source, output=output)
    input_file = source.open('rb') if source else nullcontext(subprocess.DEVNULL)
    with input_file as stdin, output.open('wb') as stdout, error.open('wb') as stderr:
        if timed:
            start = time.perf_counter_ns()
        process = subprocess.Popen(wrapped, stdin=stdin, stdout=stdout,
                                   stderr=stderr, start_new_session=True)
        try:
            try:
                usage = reap(process, timeout)
            except TimeoutError:
                result['status'] = 'timeout'
                # GNU time ignores SIGINT while waiting for the measured process.
                os.killpg(process.pid, signal.SIGINT)
                usage = reap(process, 0.1)
        except TimeoutError:
            os.killpg(process.pid, signal.SIGKILL)
            reap(process, 0)
            usage = None
        except BaseException:
            if process.returncode is None:
                os.killpg(process.pid, signal.SIGKILL)
                reap(process, 0)
            raise
        if timed:
            result['wall_ms'] = f'{(time.perf_counter_ns() - start) / 1e6:.3f}'
    result['exit_code'] = process.returncode
    if timed and usage is not None:
        result['cpu_ms'] = f'{(usage.ru_utime + usage.ru_stime) * 1e3:.3f}'
    if rss.exists():
        peak = rss.read_text(encoding='ascii').strip()
        if peak.isdecimal():
            result['maxrss_kib'] = int(peak)
    result['stdout_bytes'] = output.stat().st_size
    result['stderr_bytes'] = error.stat().st_size
    result['output_bytes'] = result['stdout_bytes']
    with error.open('rb') as stderr:
        diagnostic = stderr.read(512).decode('utf-8', errors='replace').strip()
    if 'status' not in result:
        if process.returncode:
            exhausted = re.fullmatch(r'canon-sparse-cover: inconclusive after (\d+) refinement nodes',
                                     diagnostic)
            result['status'] = 'exhausted' if exhausted else 'failed'
            if exhausted:
                result['refinement_nodes'] = int(exhausted[1])
        else:
            result['status'] = 'ok'
    if result['status'] != 'ok' and diagnostic:
        result['detail'] = ' '.join(diagnostic.split())
    return result


def numbers(row, tag):
    label, *values = row.split()
    require(label == tag, f'expected {tag}, got {label}')
    return tuple(map(int, values))


def check_group_order(generators, degree, expected):
    """Count via point orbits and Schreier generators, without enumerating the group."""
    identity = tuple(range(degree))
    generators = set(generators) - {identity}
    order = 1
    for base in range(degree):
        if not generators:
            break
        if len(generators) > 4096:
            raise ValidationLimit('more than 4096 generators at one stabiliser level')
        ordered = sorted(generators)
        points, moves = [base], {base: identity}
        for point in points:
            for g in ordered:
                target = g[point]
                if target not in moves:
                    moves[target] = tuple(g[i] for i in moves[point])
                    points.append(target)
        order *= len(points)
        require(expected % order == 0, 'point orbit factors disagree with fixture order')
        if len(points) == 1:
            continue
        inverse = {point: tuple(sorted(range(degree), key=move.__getitem__))
                   for point, move in moves.items()}
        stabiliser = set()
        for point, move in moves.items():
            for g in ordered:
                undo = inverse[g[point]]
                stabiliser.add(tuple(undo[g[i]] for i in move))
                if len(stabiliser) > 4096:
                    raise ValidationLimit('more than 4096 generators at one stabiliser level')
        generators = stabiliser - {identity}
    require(order == expected, f'generated group order {order} differs from fixture order')


def check_traces(flag, path, row):
    """Verify Traces' canonical-to-input permutation and all printed rows."""
    data = path.read_text(encoding='ascii')
    generators, _ = traces_generators(flag, data)
    n = len(flag.colours)
    order = flag.case.expected[int(flag.marked)]
    images = [flag_image(flag, g) for g in generators]
    require(group_order(images) == order, 'unexpected order of the Traces generators')
    lines = data.splitlines()
    labels = list(map(int, lines[-n - 1].split()))
    require(sorted(labels) == list(range(n)), 'invalid Traces labelling')
    colours = flag.colours
    canon_colours = tuple(colours[i] for i in labels)
    require(canon_colours == tuple(sorted(colours)), 'unexpected Traces colour order')
    adjacency = flag.adjacency()
    canon_adjacency = []
    for i, line in enumerate(lines[-n:]):
        v, _, neighbours = line.partition(':')
        require(int(v) == i and neighbours.endswith(';'), 'malformed Traces row')
        images = list(map(int, neighbours[:-1].split()))
        require(all(0 <= j < n for j in images)
                and sorted(labels[j] for j in images) == sorted(adjacency[labels[i]]),
                f'Traces transport does not give representative row {i}')
        canon_adjacency.append(tuple(sorted(images)))
    row.update(order=order, generators=len(generators))
    counts = re.search(r'grpsize=[^;]+; \d+ gens?; (\d+) nodes?\b', data)
    if counts:
        row['traces_nodes'] = int(counts[1])
    return inverse(labels), canon_colours, tuple(canon_adjacency)


def inverse(image):
    return tuple(sorted(range(len(image)), key=image.__getitem__))


def check_same_graph(first, second):
    """Compare representatives using the transport through the shared input."""
    push, colours, adjacency = first
    other_push, other_colours, other_adjacency = second
    between = tuple(other_push[i] for i in inverse(push))
    for v, w in enumerate(between):
        require(colours[v] == other_colours[w]
                and tuple(sorted(between[u] for u in adjacency[v])) == other_adjacency[w],
                f'relative transport does not preserve representative row {v}')


def check_graph(flag, path, covered, row):
    lines = path.read_text(encoding='ascii').splitlines()
    require(lines[0] == ('sparse-cover-v1' if covered else 'sparse-graph-v1'),
            'unexpected sparse result format')
    order, = numbers(lines[1], 'order')
    require(order == flag.case.expected[int(flag.marked)], f'unexpected graph order {order}')
    n = len(flag.colours)
    count, *image = numbers(lines[2], 'image')
    require(count == n and sorted(image) == list(range(n)), 'invalid graph transport')
    colours = [0] * n
    adj = flag.adjacency()
    pushed = [()] * n
    for v, w in enumerate(image):
        colours[w] = flag.colours[v]
        pushed[w] = tuple(sorted(image[u] for u in adj[v]))
    require(colours == sorted(colours), 'transport does not put colours in order')
    offset = 3
    if covered:
        require(numbers(lines[3], 'colours') == tuple(colours), 'wrong representative colours')
        for i, neighbours in enumerate(pushed):
            require(numbers(lines[4 + i], 'row') == (len(neighbours), *neighbours),
                    f'transport does not give representative row {i}')
        offset = n + 5  # Colours, adjacency rows, and trace.
    gen_count, = numbers(lines[offset], 'generators')
    end = offset + 1 + gen_count
    require(0 <= gen_count and end <= len(lines), 'invalid generator count')
    generators = [numbers(line, 'gen') for line in lines[offset + 1:end]]
    for g in generators:
        flag_image(flag, g)
    check_group_order(generators, n, order)
    row.update(order=order, generators=gen_count)
    if covered:
        claimed, = numbers(lines[end], 'nodes')
        nodes = lines[end + 1:]
        copies = sum(node.split().count('copy') for node in nodes)
        diagnostic = path.with_suffix('.stderr').read_text(encoding='ascii').strip()
        counts = re.fullmatch(r'(\d+) refinement nodes, (\d+) proof nodes, (\d+) copied branches',
                              diagnostic)
        require(counts is not None, 'missing cover diagnostic counts')
        refinement, emitted, reported_copies = map(int, counts.groups())
        require(claimed == emitted == len(nodes) > 0 and reported_copies == copies
                and emitted <= refinement <= row['max_nodes'], 'inconsistent cover counts')
        row.update(refinement_nodes=refinement, claimed_proof_nodes=claimed,
                   emitted_proof_nodes=emitted, copied_branches=copies)
    else:
        require(end == len(lines), 'extra records after generators')
    return tuple(image), tuple(colours), tuple(pushed)


def check_glued(case, source, claim, row):
    cut, degree = 4 * case.cut, len(case.mate)
    left_free = [i for i in range(cut) if case.mate[i] >= cut]
    right_free = [i for i in range(cut, degree) if case.mate[i] < cut]
    joining = [right_free.index(case.mate[i]) for i in left_free]
    header, left, right, join = source.read_text(encoding='ascii').splitlines()
    require(numbers(header, 'quartic-gluing-v1') == (case.cut, case.vertices - case.cut)
            and numbers(left, 'left') == tuple(cut if j >= cut else j for j in case.mate[:cut])
            and numbers(right, 'right') == tuple(degree - cut if j < cut else j - cut
                                                 for j in case.mate[cut:])
            and numbers(join, 'joining') == (len(joining), *joining), 'wrong exported cut or joining')
    lines = claim.read_text(encoding='ascii').splitlines()
    require(lines[0] == 'glued-v1' and numbers(lines[1], 'mates') == case.mate,
            'claim has the wrong closed matching')
    representative = numbers(lines[2], 'representative')
    transport = numbers(lines[3], 'transport')
    check_matching_map(transport, case.mate, representative)
    full, orbit, marked, placements, matchings = numbers(lines[4], 'orders')
    require((full, marked) == case.expected[:2], 'unexpected full or marked group order')
    left_order, _, _ = numbers(lines[5], 'left')
    right_order, _, _ = numbers(lines[6], 'right')
    require(full == marked * placements and full * orbit == factorial(case.vertices) * 24**case.vertices
            and marked * matchings == left_order * right_order and matchings > 0,
            'inconsistent orbit, placement or matching count')
    offset = 8  # The sign record follows the orders.
    for label, order in (('full-generators', full), ('marked-generators', marked)):
        count, = numbers(lines[offset], label)
        end = offset + 1 + count
        require(0 <= count and end <= len(lines), 'invalid glued generator count')
        generators = [tuple(map(int, line.split())) for line in lines[offset + 1:end]]
        for g in generators:
            check_matching_map(g, case.mate, case.mate)
            if label == 'marked-generators':
                require(all((i < cut) == (j < cut) for i, j in enumerate(g)),
                        'marked generator moves a flag across the cut')
        check_group_order(generators, degree, order)
        row[label.replace('-', '_')] = count
        offset = end
    row.update(full_order=full, marked_order=marked, matchings=matchings)


def check_replay(case, operation, output, proof, row):
    actual = output.read_text(encoding='ascii').splitlines()
    if operation == 'cover-check':
        expected = [f'verified canonical sparse graph, {5 * case.vertices} vertices, '
                    f'{row["generators"]} generators, order {row["order"]}, '
                    f'{row["emitted_proof_nodes"]} proof nodes']
    else:
        lines = proof.read_text(encoding='ascii').splitlines()
        basis = next(i for i, line in enumerate(lines) if line.startswith('basis '))
        expected = [f'verified {case.vertices} vertices', *lines[4:8], *lines[basis:]]
    require(actual == expected, f'{operation} summary disagrees with the claim')


def check_matching_map(image, mates, target):
    degree = len(mates)
    require(len(target) == degree and sorted(image) == list(range(degree))
            and all(image[i] // 4 == image[i - i % 4] // 4 and target[image[i]] == image[j]
                    for i, j in enumerate(mates)), 'invalid block-preserving matching map')


def size(path):
    return path.stat().st_size if path.is_file() else 0


def run_sample(args, case, sample, directory, writer):
    ok = True

    def record(operation, colouring, **fields):
        nonlocal ok
        if fields['status'] not in ('ok', 'unsupported'):
            ok = False
        writer.writerow(dict(case=case.name, colouring=colouring, sample=sample,
                             operation=operation, vertices=case.vertices, flags=len(case.mate),
                             cut_after=case.cut, timeout_s=args.timeout, **fields))
        sys.stdout.flush()

    def run(operation, colouring, command, instance, certificate=None, *,
            argv=(), export=False, validate=None, inherited=None):
        output = certificate if operation == 'cover' else instance.with_name(operation + '.stdout')
        row = dict(inherited or {})
        if operation.startswith('cover'):
            row['max_nodes'] = args.max_nodes
        if not export:
            row['input_bytes'] = size(instance)
            if operation.endswith('-check'):
                row['input_bytes'] += size(certificate)
        else:
            row['input_bytes'] = sum(len(token) + 1 for token in argv)
        if not os.access(command[0], os.X_OK) or not command[0].is_file():
            row.update(status='missing', detail=str(command[0]))
        else:
            row.update(measure(command, output, args.timeout,
                               instance if operation == 'traces' else None,
                               timed=not args.validate_only, log=args.command_log))
            if row['status'] == 'ok' and validate:
                try:
                    validate(output, row)
                except ValidationLimit as exc:
                    row.update(status='validation-limit', detail=str(exc))
                except (ValueError, IndexError, OSError, StopIteration) as exc:
                    row.update(status='invalid', detail=str(exc))
        row['instance_file_bytes'] = size(instance)
        if certificate is not None:
            row['certificate_bytes'] = size(certificate)
        if export and 'output_bytes' in row:
            row['output_bytes'] += row['instance_file_bytes'] + row['certificate_bytes']
        record(operation, colouring, **row)
        return row

    def replay(operation, colouring, checker, source, proof, produced, fields):
        if produced['status'] == 'ok':
            run(operation, colouring, [checker, source, proof], source, proof,
                inherited={key: produced[key] for key in fields},
                validate=lambda out, row: check_replay(case, operation, out, proof, row))
        else:
            record(operation, colouring, status='blocked', detail=produced['status'])

    for colouring in args.colouring:
        if not args.operation.intersection(('graph', 'cover', 'cover-check', 'traces')):
            break
        graph_dir = directory / colouring
        graph_dir.mkdir(parents=True)
        flag = FlagGraph(case, colouring == 'cut')
        representatives = []

        def compare(representative):
            for other in representatives:
                check_same_graph(other, representative)
            representatives.append(representative)

        edges = tuple((u, v) for u, adj in enumerate(flag.adjacency()) for v in adj if u < v)
        source = graph_dir / 'input.dimacs'
        source.write_text(Graph(flag.name, flag.colours, edges).dimacs(), encoding='ascii')
        if 'traces' in args.operation:
            request = graph_dir / 'input.dre'
            request.write_bytes(flag.request(canonical=True))
            run('traces', colouring, [args.dreadnaut], request,
                validate=lambda out, row: compare(check_traces(flag, out, row)))
        if 'graph' in args.operation:
            run('graph', colouring, [args.rust_bin_dir / 'canon-sparse', '--graph', source], source,
                validate=lambda out, row: compare(check_graph(flag, out, False, row)))
        if 'cover' in args.operation:
            proof = graph_dir / 'cover.proof'
            produced = run('cover', colouring,
                           [args.rust_bin_dir / 'canon-sparse-cover', source, str(args.max_nodes)],
                           source, proof,
                           validate=lambda out, row: compare(check_graph(flag, out, True, row)))
            if 'cover-check' in args.operation:
                replay('cover-check', colouring, args.cover_checker, source, proof, produced,
                       ('order', 'generators', 'refinement_nodes', 'claimed_proof_nodes',
                        'emitted_proof_nodes', 'copied_branches'))
    if 'glued' in args.operation:
        if case.vertices > 12:
            for operation in ('glued', 'glued-check'):
                if operation in args.operation:
                    record(operation, '', status='unsupported', detail='quartic degree exceeds 12')
        else:
            directory.mkdir(parents=True, exist_ok=True)
            source, claim = directory / 'glued.input', directory / 'glued.claim'
            argv = tuple(map(str, (case.cut, *case.mate)))
            command = [args.rust_bin_dir / 'examples/glued', 'export', source, claim, *argv]
            produced = run('glued', '', command, source, claim, argv=argv, export=True,
                           validate=lambda _, row: check_glued(case, source, claim, row))
            if 'glued-check' in args.operation:
                replay('glued-check', '', args.glued_checker, source, claim, produced,
                       ('full_order', 'marked_order', 'matchings'))
    return ok


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', action='append', choices=[case.name for case in FIXTURES])
    parser.add_argument('--operation', action='append', choices=OPERATIONS,
                        help='repeat to select operations (default: all); replay also runs its producer')
    parser.add_argument('--colouring', action='append', choices=('full', 'cut'),
                        help='select graph colours (default: both)')
    parser.add_argument('--repeat', type=int, default=1)
    parser.add_argument('--timeout', type=float, default=10, help='wall limit in seconds per command')
    parser.add_argument('--max-nodes', type=int, default=10_000, help='cover refinement-node budget')
    parser.add_argument('--producer-only', action='store_true', help='omit Lean replay for smoke tests')
    parser.add_argument('--rust-bin-dir', type=Path, default=ROOT / 'target/release')
    parser.add_argument('--dreadnaut', type=Path,
                        help='also run Traces with canonical labelling on the same graphs')
    lean_bin = ROOT / 'lean/.lake/build/bin'
    parser.add_argument('--cover-checker', type=Path, default=lean_bin / 'canon-sparse-cover-check')
    parser.add_argument('--glued-checker', type=Path, default=lean_bin / 'canon-glued-check')
    parser.add_argument('--artifacts', type=Path, help='new directory for inputs, outputs and diagnostics')
    parser.add_argument('--validate-only', action='store_true', help='validate without measuring')
    parser.add_argument('--command-log', type=Path, help='append subprocess commands to this file')
    parser.add_argument('--work-counts', action='store_true',
                        help='append Traces search nodes and glued generator counts to CSV')
    args = parser.parse_args()
    if args.repeat < 1 or args.max_nodes < 0 or not isfinite(args.timeout) or args.timeout <= 0:
        parser.error('expected a positive repeat and finite positive timeout, and nonnegative max-nodes')
    args.operation = set(args.operation or OPERATIONS)
    if args.dreadnaut:
        args.dreadnaut = args.dreadnaut.resolve()
        args.operation.add('traces')
    if args.producer_only:
        args.operation.difference_update(('cover-check', 'glued-check'))
        if not args.operation:
            parser.error('--producer-only requires a producer operation')
    if 'cover-check' in args.operation:
        args.operation.add('cover')
    if 'glued-check' in args.operation:
        args.operation.add('glued')
    args.colouring = tuple(c for c in ('full', 'cut') if not args.colouring or c in args.colouring)
    for field in ('rust_bin_dir', 'cover_checker', 'glued_checker'):
        setattr(args, field, getattr(args, field).resolve())
    if not os.access('/usr/bin/time', os.X_OK):
        parser.error('GNU time is required at /usr/bin/time')
    if args.artifacts:
        args.artifacts.mkdir(parents=True)
    signal.signal(signal.SIGALRM, deadline)
    writer = csv.DictWriter(sys.stdout, FIELDS + (WORK_FIELDS if args.work_counts else ()),
                            lineterminator='\n', extrasaction='ignore')
    writer.writeheader()
    ok = True
    with tempfile.TemporaryDirectory(prefix='stability-') as scratch:
        for case in FIXTURES:
            if args.case is None or case.name in args.case:
                for sample in range(1, args.repeat + 1):
                    directory = (args.artifacts or Path(scratch)) / case.name / str(sample)
                    ok &= run_sample(args, case, sample, directory, writer)
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
