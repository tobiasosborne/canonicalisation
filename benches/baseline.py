#!/usr/bin/env python3
"""Run the release measurement instruments or build the page from their raw output."""

import argparse
import csv
from datetime import datetime, timezone
from decimal import Decimal, InvalidOperation
from hashlib import sha256
import json
from math import ceil, factorial
import os
from pathlib import Path
import shlex
import shutil
from statistics import median
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
# The local nauty installation. Override with --reference.
REFERENCE = ROOT / 'target/frontier/reference/usr'
CHECKERS = ('canon-sparse-cover-check', 'canon-glued-check', 'canon-answer-check', 'canon-flag-check')
SMOKE_CASES = ('parallel-four', 'loops-and-parallels')
FULL_CASES = (*SMOKE_CASES, 'double-ring-3', 'double-ring-8', 'double-ring-16', 'double-loops-12')
COLOURINGS = ('full', 'cut')
GRAPH_OPS = ('graph', 'cover', 'cover-check', 'traces')
GLUED_OPS = ('glued', 'glued-check')
FILES = ('answer.csv', 'stability.csv', 'glued-traces.csv')
# Each allowed row is scoped to the particular fixture, colouring and operation.
EXCEPTIONS = {
    ('double-ring-16', '', 'glued', 'unsupported'): 'Quartic export supports up to 12 vertices.',
    ('double-ring-16', '', 'glued-check', 'unsupported'): 'The export needed by replay is out of scope.',
}
# Unsigned image counts and signed stabiliser orders asserted by benches/answer.rs.
WORD_FIXTURES = {
    'fixed_with_kernel': (1, 4),
    'signed_involution': (2, 1),
    'coupled_cycle': (2, 3),
    'antisymmetric_blocks_6x4': (12 ** 6, 2 ** 6),
    'fixed_wide_alphabet': (1, factorial(32)),
}
WORD_BATCHES = 21
VALIDATION_CAP = 4096
WORD_NODE_BUDGET = 1_000_000
CONTRACTS = (
    (('coset', 'word'), '`coset` and `word`',
     'Both request the least word, sign, signed transporter, full input stabiliser generators and exact '
     'order. The harness checks the expected word, sign and order and tests each displayed transporter '
     'against the other transport coset. Replay checks each generated subgroup against the input '
     'action and the fixture order identifies the full group.',
     'Both share Rust action and group code. The outputs are borrowed views of in-memory results.',
     'None for these signed-word readings.'),
    (('check_witnesses', 'check_complete'), 'Word witness and complete checks',
     'Both consume the common solver’s existing submission. The witness check validates reachability, '
     'the displayed sign and a subgroup lower bound. The complete check also traverses the unsigned '
     'orbit to establish minimality and the exact stabiliser order.',
     'The large antisymmetric block fixture runs witness replay only. Both measured checks are Rust calls.',
     'None.'),
    (('graph', 'cover', 'traces'), '`graph`, `cover` and `traces`',
     'All request a canonical labelling and generators on the same coloured incidence graph. Every '
     'emitted generator is checked against the input. The exact generated orders agree with independently '
     'known fixture orders. Inverting and composing the maps through the input carries colours and '
     'adjacency from each representative to the other.',
     '`graph` prints a map from which the harness reconstructs its representative. `cover` prints its '
     'representative and a coverage proof. Traces prints its representative and labelling. Certificate '
     'production is outside the Traces output contract. The labelling conventions may order the '
     'representatives differently.',
     'Traces with canonical labelling, for the graph results.'),
    (('cover-check',), '`cover-check`',
     'Lean replays the producer’s graph and certificate. The harness checks the summary against the graph '
     'size, generator count, order and proof size in nodes.',
     'Replay establishes global canonicality and exactness of the supplied group for the coverage format '
     'and convention. The fast `graph` result and Traces output have no comparable Lean replay here.',
     'None for coverage replay.'),
    (('glued', 'FULL', 'CUT'), '`glued`, `Traces group`',
     'The Rust export returns the closed matching, its representative and transport, FULL and CUT groups, '
     'side-group data, counts, signs and curvature coordinates. Traces returns generators for FULL and CUT. '
     'Every generator of these two groups is checked against its input. The generated orders agree with '
     'fixture orders and across instruments.',
     'Traces group runs have canonical labelling disabled. Their comparison covers automorphisms of the '
     'given closed graph. Signed readings, basis coordinates, boundary gluing counts and the proof are '
     'specific to the export.',
     'Traces for FULL and CUT group generation. None for gluing search, coefficient readings or the '
     'complete export.'),
    (('glued-check',), '`glued-check`',
     'Lean checks the supplied input and claim file. The harness compares its order and count records, '
     'side-group summaries, signs and basis coordinates with the claim.',
     'The ring above the glued vertex limit still runs all graph and Traces operations.',
     'None for glued replay.'),
)


class BaselineError(Exception):
    pass


def need(condition, message):
    if not condition:
        raise BaselineError(message)


def read_csv(path):
    with path.open(newline='', encoding='utf-8') as stream:
        rows = list(csv.DictReader(stream))
    need(rows and all(None not in row and None not in row.values() for row in rows),
         f'{path}: empty or malformed CSV')
    return rows


def indexed(rows, fields):
    result = {}
    for row in rows:
        key = tuple(row[field] for field in fields)
        need(key not in result, f'duplicate sample {key}')
        result[key] = row
    return result


def answer_samples(rows, fixtures, batches):
    samples = indexed(rows, ('case', 'method', 'sample'))
    expected = {(case, method, str(i)) for case in fixtures for i in range(1, batches + 1)
                for method in ('coset', 'word', 'check_witnesses', 'check_complete')
                if method != 'check_complete' or case != 'antisymmetric_blocks_6x4'}
    need(samples.keys() == expected, 'answer: unexpected fixtures, methods or batch counts')
    return samples


def stability_samples(stability, cases, repeats, returncode=None):
    rows = indexed(stability, ('case', 'colouring', 'operation', 'sample'))
    samples = [(case, str(i)) for case in cases for i in range(1, repeats + 1)]
    expected = {(case, colour, op, i) for case, i in samples
                for colour in COLOURINGS for op in GRAPH_OPS}
    expected.update((case, '', op, i) for case, i in samples for op in GLUED_OPS)
    need(rows.keys() == expected, 'stability: unexpected cases, operations or sample counts')
    limited = False
    for (case, colour, op, i), row in rows.items():
        state = row['status']
        if state != 'ok':
            need((case, colour, op, state) in EXCEPTIONS,
                 f'stability: {case}/{colour or "both"}/{op} sample {i}: {state}: {row["detail"]}')
            limited |= state == 'validation-limit'
    if returncode is not None:
        need(returncode == int(limited), f'stability: unexpected exit status {returncode}')
    return rows


def quartic_samples(stability, reference, cases, repeats, returncode=None, *, timed=True):
    rows = stability_samples(stability, cases, repeats, returncode)
    groups = indexed(reference, ('case', 'operation', 'sample'))
    samples = [(case, str(i)) for case in cases for i in range(1, repeats + 1)]
    need(groups.keys() == {(case, colour.upper(), i) for case, i in samples for colour in COLOURINGS},
         'glued-reference: unexpected cases, colourings or sample counts')

    def numeric_fields(row, fields):
        for field in fields:
            value = Decimal(row[field]) if row[field] else Decimal('NaN')
            need(value.is_finite() and value >= 0,
                 f'{row["case"]}/{row["operation"]}: missing or invalid {field}')

    for case, i in samples:
        for colour in COLOURINGS:
            group = groups[case, colour.upper(), i]
            if timed:
                numeric_fields(group, ('wall_ms', 'cpu_ms', 'separate_maxrss_kib'))
            for op in GRAPH_OPS:
                row = rows[case, colour, op, i]
                if row['status'] == 'ok':
                    if timed:
                        numeric_fields(row, ('wall_ms', 'cpu_ms', 'maxrss_kib'))
                    if op.startswith('cover'):
                        numeric_fields(row, ('certificate_bytes', 'refinement_nodes',
                                             'emitted_proof_nodes', 'copied_branches'))
                    if op == 'traces':
                        numeric_fields(row, ('traces_nodes',))
                    for field in ('order', 'vertices', 'flags', 'cut_after'):
                        need(row[field] == group[field],
                             f'{case}/{colour}/{op}: {field} disagrees with group-only Traces')
            for op in GLUED_OPS:
                row = rows[case, '', op, i]
                if row['status'] == 'ok':
                    if timed:
                        numeric_fields(row, ('wall_ms', 'cpu_ms', 'maxrss_kib'))
                    numeric_fields(row, ('certificate_bytes', 'matchings'))
                    field = 'full_order' if colour == 'full' else 'marked_order'
                    need(row[field] == group['order'], f'{case}/{op}: {field} disagrees with Traces')
    return rows, groups


class Run:
    def __init__(self, directory, cpu):
        self.out = directory
        self.meta = directory / 'meta.txt'
        self.env = os.environ | {
            'LC_ALL': 'C', 'PYTHONHASHSEED': '0', 'PYTHONDONTWRITEBYTECODE': '1',
            'CARGO_BUILD_JOBS': '2', 'LEAN_NUM_THREADS': '2', 'CARGO_NET_OFFLINE': 'true',
            'CARGO_TARGET_DIR': str(ROOT / 'target'),
            'LD_LIBRARY_PATH': f'{REFERENCE}/lib/x86_64-linux-gnu:{REFERENCE}/lib',
        }
        self.pin = ['taskset', '-c', str(cpu)] if cpu is not None else []

    def record(self, key, value):
        value = str(value)
        separator = ':' if value.startswith('\n') else ': '
        with self.meta.open('a', encoding='utf-8') as stream:
            print(f'{key}{separator}{value}', file=stream)

    def command(self, step, command, *, cwd=ROOT, pin=False, output=None, allowed=(0,)):
        command = [*self.pin, *command] if pin else command
        line = f'(cd {shlex.quote(str(cwd))} && {shlex.join(map(str, command))}'
        if output is not None:
            line += f' > {shlex.quote(str(output))}'
        self.record('command', line + ')')
        try:
            if output is None:
                proc = subprocess.run(command, cwd=cwd, env=self.env, stdout=subprocess.PIPE,
                                      text=True, encoding='utf-8')
            else:
                with output.open('wb') as stream:
                    proc = subprocess.run(command, cwd=cwd, env=self.env, stdout=stream)
        except OSError as exc:
            raise BaselineError(f'{step}: {exc}') from exc
        if proc.returncode not in allowed:
            raise BaselineError(f'{step}: exit status {proc.returncode}; see {self.meta}')
        return proc.stdout.rstrip() if output is None else proc.returncode

    def load(self, stage):
        self.record(f'load_{stage}', ' '.join(Path('/proc/loadavg').read_text().split()[:3]))

    def metadata(self, smoke, cases, repeats, timeout, nodes):
        self.record('root', ROOT)
        self.record('reference', REFERENCE)
        self.record('utc', datetime.now(timezone.utc).isoformat())
        self.record('smoke', json.dumps(smoke))
        self.record('cases', json.dumps(cases))
        self.record('process_repetitions', repeats)
        self.record('wall_timeout_s', timeout)
        self.record('cover_node_budget', nodes)
        self.record('validation_cap', VALIDATION_CAP)
        self.record('word_batches', WORD_BATCHES)
        self.record('word_node_budget', WORD_NODE_BUDGET)
        self.record('word_fixtures', json.dumps(WORD_FIXTURES))
        self.record('traces_rng', 'cached dreadnaut seeds from the clock')
        for name in ('LC_ALL', 'PYTHONHASHSEED', 'PYTHONDONTWRITEBYTECODE', 'CARGO_BUILD_JOBS',
                     'LEAN_NUM_THREADS', 'CARGO_NET_OFFLINE', 'CARGO_TARGET_DIR', 'LD_LIBRARY_PATH',
                     'RUSTFLAGS', 'CARGO_ENCODED_RUSTFLAGS', 'RUSTC', 'RUSTC_WRAPPER'):
            self.record('env ' + name, self.env.get(name, '(unset)'))
        self.record('revision', self.command('Git revision', ['git', 'rev-parse', 'HEAD']))
        status = ['git', 'status', '--porcelain', '--untracked-files=normal']
        if self.out.is_relative_to(ROOT):
            status.extend(('--', '.', f':(exclude,top,literal){self.out.relative_to(ROOT)}'))
        changes = self.command('Git status', status)
        self.record('dirty', json.dumps(bool(changes)))
        if changes:
            self.record('git status', '\n' + changes)
        for key, command, cwd in (
            ('rustc', ['rustc', '+1.85.0', '-Vv'], ROOT),
            ('cargo', ['cargo', '+1.85.0', '-V'], ROOT),
            ('lean', ['lean', '--version'], ROOT / 'lean'),
            ('lake', ['lake', '--version'], ROOT / 'lean'),
            ('python', ['python3', '-V'], ROOT),
            ('sympy', ['python3', '-c', 'import sympy; print(sympy.__version__)'], ROOT),
            ('kernel', ['uname', '-srm'], ROOT),
            ('lscpu', ['lscpu'], ROOT),
            ('gnu_time', ['/usr/bin/time', '--version'], ROOT),
        ):
            value = self.command(key, command, cwd=cwd)
            self.record(key, '\n' + value if '\n' in value else value)
        memory = Path('/proc/meminfo').read_text(encoding='ascii').splitlines()[0].split()
        need(memory[0] == 'MemTotal:', 'unexpected /proc/meminfo format')
        self.record('memory_kib', memory[1])
        affinity = self.command('CPU affinity', ['python3', '-c',
                                'import os; print(",".join(map(str, sorted(os.sched_getaffinity(0)))))'], pin=True)
        self.record('cpu_affinity', affinity)
        for name in ('bin/dreadnaut', 'lib/x86_64-linux-gnu/libnauty-2.8.8.so', 'lib/libcliquer.so.1'):
            path = REFERENCE / name
            digest = sha256()
            with path.open('rb') as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b''):
                    digest.update(block)
            self.record('sha256', f'{digest.hexdigest()}  {path}')

    def build(self):
        cargo = ['cargo', '+1.85.0']
        self.record('build_policy', 'Cargo and Lake build with native freshness checks on every run')
        self.command('Rust producers', [*cargo, 'build', '--locked', '--release', '--bin', 'canon-sparse',
                                       '--bin', 'canon-sparse-cover', '--example', 'glued'])
        self.command('Lean checkers', ['lake', 'build', *CHECKERS], cwd=ROOT / 'lean')
        artifacts = self.out / 'answer'
        artifacts.mkdir()
        build_log = artifacts / 'cargo.jsonl'
        self.command('word benchmark build', [*cargo, 'build', '--locked', '--release', '--bench',
                                             'answer', '--message-format=json'], output=build_log)
        executables = []
        for line in build_log.read_text(encoding='utf-8').splitlines():
            message = json.loads(line)
            if (message.get('reason') == 'compiler-artifact' and message['target']['name'] == 'answer'
                    and message['target']['kind'] == ['bench']):
                executables.append(message['executable'])
        need(len(executables) == 1 and executables[0], 'word benchmark build: no unique Cargo executable')
        return executables[0]

    def quartic(self, cases, repeats, timeout, nodes, *, preflight=False):
        directory = self.out / 'preflight' if preflight else self.out
        if preflight:
            directory.mkdir()
        flags = ['--repeat', str(repeats), '--timeout', str(timeout), '--dreadnaut',
                 REFERENCE / 'bin/dreadnaut', '--command-log', self.meta]
        if preflight:
            flags.append('--validate-only')
        for case in cases:
            flags.extend(('--case', case))
        code = self.command('stability preflight' if preflight else 'stability measurements',
                            ['python3', 'benches/stability.py', *flags, '--max-nodes', str(nodes),
                             '--work-counts', '--artifacts', directory / 'stability'],
                            output=directory / 'stability.csv', allowed=(0, 1), pin=True)
        stability = read_csv(directory / 'stability.csv')
        stability_samples(stability, cases, repeats, code)
        self.command('glued-reference preflight' if preflight else 'glued-reference measurements',
                     ['python3', 'benches/glued_reference.py', *flags,
                      '--artifacts', directory / 'glued-traces'],
                     output=directory / 'glued-traces.csv', pin=True)
        return quartic_samples(stability, read_csv(directory / 'glued-traces.csv'), cases, repeats,
                               timed=not preflight)

    def measure(self, smoke):
        cases = SMOKE_CASES if smoke else FULL_CASES
        repeats, timeout, nodes = (1, 10, 10_000) if smoke else (5, 30, 100_000)
        self.metadata(smoke, cases, repeats, timeout, nodes)
        answer = self.build()
        print('Cross-checking quartic outputs and Lean replay before sampling.', flush=True)
        prepared, _ = self.quartic(cases, 1, timeout, nodes, preflight=True)
        self.load('before')
        try:
            print('Recording signed-word and quartic samples.', flush=True)
            with (self.out / 'answer/stderr.txt').open('wb') as diagnostic:
                # Cargo's executable validates all fixtures before the first batch.
                self.measure_word(answer, diagnostic)
            rows, _ = self.quartic(cases, repeats, timeout, nodes)
            for (case, colour, op, sample), row in rows.items():
                previous = prepared[case, colour, op, '1']
                fields = ('status', 'order', 'full_order', 'marked_order', 'matchings')
                if op != 'traces':
                    fields += ('generators', 'refinement_nodes', 'emitted_proof_nodes',
                               'copied_branches', 'full_generators', 'marked_generators')
                for field in fields:
                    need(row[field] == previous[field],
                         f'{case}/{colour}/{op} sample {sample}: {field} differs from preflight')
        finally:
            self.load('after')
        self.record('utc_finished', datetime.now(timezone.utc).isoformat())
        self.record('complete', 'true')

    def measure_word(self, executable, diagnostic):
        output = self.out / 'answer.csv'
        command = [*self.pin, executable]
        self.record('command', f'{shlex.join(command)} > {shlex.quote(str(output))}'
                    f' 2> {shlex.quote(diagnostic.name)}')
        with output.open('wb') as stream:
            proc = subprocess.run(command, cwd=ROOT, env=self.env, stdout=stream, stderr=diagnostic)
        need(proc.returncode == 0, f'answer benchmark: exit status {proc.returncode}; see {diagnostic.name}')
        answer_samples(read_csv(output), WORD_FIXTURES, WORD_BATCHES)


def table(headers, rows):
    def line(cells):
        return '| ' + ' | '.join(map(str, cells)) + ' |'

    return '\n'.join([line(headers), line(['---'] * len(headers)), *(line(row) for row in rows)])


def measure_values(values, *, places=3, p95=False):
    values = sorted(Decimal(value) for value in values if value != '')
    if not values:
        return '—'
    spread = f'{median(values):,.{places}f} [{values[0]:,.{places}f}–{values[-1]:,.{places}f}]'
    if p95:
        spread += f'; {values[ceil(Decimal("0.95") * len(values)) - 1]:,.{places}f}'
    return spread


def metric(rows, field, **formatting):
    return measure_values((row[field] for row in rows), **formatting)


def count(rows, field):
    values = {row[field] for row in rows if row[field] != ''}
    need(len(values) <= 1, f'{field} varies across repeated samples')
    return f'{int(values.pop()):,}' if values else '—'


def observed_count(rows, field):
    values = [row[field] for row in rows if row[field]]
    if len(set(values)) <= 1:
        return count(rows, field)
    return measure_values(values, places=1)


def meta_value(meta, key):
    values = [line.removeprefix(key + ': ') for line in meta.splitlines()
              if line.startswith(key + ': ')]
    need(len(values) == 1, f'metadata has no unique {key} value')
    return values[0]


def word_tables(answers, fixtures, batches):
    samples = answer_samples(answers, fixtures, batches)
    methods = ('coset', 'word', 'check_witnesses', 'check_complete')
    rows = []
    for case, (orbit, order) in fixtures.items():
        fields = [case, samples[case, 'word', '1']['word_strategy'], f'{orbit:,}', f'{order:,}']
        for method in methods:
            times = (Decimal(r['batch_elapsed_ns']) / Decimal(r['batch_calls'])
                     for (name, m, _), r in samples.items() if name == case and m == method)
            fields.append(measure_values(times, places=1, p95=True))
        rows.append(fields)
    return table(('Fixture', 'Word strategy', 'Orbit images', 'Stabiliser order', 'Coset ns/call',
                  'Word ns/call', 'Witness check ns/call', 'Complete check ns/call'), rows)


def report_tables(stability, traces, cases, repeats):
    rows, groups = quartic_samples(stability, traces, cases, repeats)
    graph_work, glued_work, metrics = [], [], []
    faster_rows = {'wall_ms': [], 'cpu_ms': []}

    def series(case, colour, operation):
        return [rows[case, colour, operation, str(i)] for i in range(1, repeats + 1)]

    def timings(case, colour, operation, samples, memory, certificate=None):
        status = samples[0].get('status', 'ok')
        need(all(r.get('status', 'ok') == status for r in samples),
             f'{case}/{colour}/{operation} has inconsistent statuses')
        valid = samples if status == 'ok' else []
        external = {'graph': 'Traces canonical', 'cover': 'Traces canonical, graph outputs',
                    'traces': 'External reference'}.get(operation, '—')
        if operation.startswith('Traces group'):
            external = 'External reference, groups only'
        metrics.append((case, colour or 'both', operation, len(valid), status,
                        metric(valid, 'wall_ms', p95=True), metric(valid, 'cpu_ms', p95=True),
                        metric(valid, memory, places=0),
                        metric(valid, certificate, places=0) if certificate else '—', external))

    for case in cases:
        for colour in COLOURINGS:
            graph, cover, _, canonical = (series(case, colour, op) for op in GRAPH_OPS)
            group = [groups[case, colour.upper(), str(i)] for i in range(1, repeats + 1)]
            graph_work.append((case, colour, group[0]['vertices'], group[0]['flags'],
                               count(group, 'order'), count(graph, 'generators'),
                               count(cover, 'generators'), observed_count(canonical, 'generators'),
                               observed_count(canonical, 'traces_nodes'),
                               count(cover, 'refinement_nodes'), count(cover, 'emitted_proof_nodes'),
                               count(cover, 'copied_branches')))
            timings(case, colour, 'Traces group', group, 'separate_maxrss_kib')
            for op in GRAPH_OPS:
                timings(case, colour, op, series(case, colour, op), 'maxrss_kib',
                        'certificate_bytes' if op.startswith('cover') else None)
            for op, series_rows in (('graph', graph), ('cover', cover)):
                if any(r['status'] != 'ok' for r in series_rows + canonical):
                    continue
                for field, comparisons in faster_rows.items():
                    if median(Decimal(r[field]) for r in canonical) < median(
                            Decimal(r[field]) for r in series_rows):
                        comparisons.append(f'{case} {colour} `{op}`')
        glued = series(case, '', 'glued')
        full = [groups[case, 'FULL', str(i)] for i in range(1, repeats + 1)]
        cut = [groups[case, 'CUT', str(i)] for i in range(1, repeats + 1)]
        labelled, placements = '—', '—'
        if glued[0]['status'] == 'ok':
            degree = int(full[0]['vertices'])
            frame_order = factorial(degree) * factorial(4) ** degree
            labelled = f'{frame_order // int(full[0]["order"]):,}'
            placements = f'{int(full[0]["order"]) // int(cut[0]["order"]):,}'
        glued_work.append((case, full[0]['cut_after'], count(cut, 'cut_edges'), count(full, 'order'),
                           count(cut, 'order'), count(cut, 'boundary_image_order'),
                           count(cut, 'boundary_kernel_order'), observed_count(full, 'generators'),
                           observed_count(cut, 'generators'), count(glued, 'full_generators'),
                           count(glued, 'marked_generators'), labelled, placements,
                           count(glued, 'matchings')))
        for op in GLUED_OPS:
            timings(case, '', op, series(case, '', op), 'maxrss_kib', 'certificate_bytes')
    faster = []
    for field, label in (('wall_ms', 'wall'), ('cpu_ms', 'CPU')):
        comparisons = faster_rows[field]
        if comparisons:
            faster.append(f'Canonical Traces median {label} time is lower on ' + ', '.join(comparisons) + '.')
        else:
            faster.append(f'The `graph` and `cover` rows have median {label} times at or below Traces.')
    return {
        'graph-work': table(('Fixture', 'Colouring', 'Quartic vertices', 'Flags', 'Group order',
                             'Graph gens', 'Cover gens', 'Traces canonical gens', 'Traces nodes',
                             'Cover refinement nodes', 'Proof nodes', 'Copy tokens'), graph_work),
        'glued-work': table(('Fixture', 'Cut after', 'Cut edges', 'FULL order', 'CUT order',
                             'Boundary image', 'Boundary kernel', 'Traces FULL gens',
                             'Traces CUT gens', 'Glued FULL gens', 'Glued CUT gens',
                             'Labelled matchings', 'Cut placements', 'Boundary gluings'), glued_work),
        'process-times': table(('Fixture', 'Colouring', 'Operation', 'Samples', 'Status',
                                 'Wall ms', 'CPU ms', 'Peak RSS KiB', 'Certificate bytes',
                                 'Applicable external baseline'), metrics) + '\n\n' + '\n\n'.join(faster),
    }


def replace_block(page, name, content):
    start = f'<!-- BEGIN {name} -->'
    end = f'<!-- END {name} -->'
    need(page.count(start) == page.count(end) == 1 and page.index(start) < page.index(end),
         f'page must contain one pair of {name} markers')
    before, _, rest = page.partition(start)
    _, _, after = rest.partition(end)
    return before + start + '\n\n' + content + '\n\n' + end + after


def redact(meta):
    """Replace the directories of the measuring machine by symbolic names."""
    for key, name in (('reference', '$REFERENCE'), ('root', '$ROOT')):
        prefix = key + ': '
        for line in meta.splitlines():
            if line.startswith(prefix) and line[len(prefix):].startswith('/'):
                meta = meta.replace(line[len(prefix):], name)
                break
    return meta.replace(str(Path.home()), '$HOME')


def report(source, csv_out, page):
    meta = (source / 'meta.txt').read_text(encoding='utf-8')
    need(meta_value(meta, 'complete') == 'true', 'the run did not complete')
    smoke = json.loads(meta_value(meta, 'smoke'))
    cases = json.loads(meta_value(meta, 'cases'))
    repeats = int(meta_value(meta, 'process_repetitions'))
    batches = int(meta_value(meta, 'word_batches'))
    fixtures = json.loads(meta_value(meta, 'word_fixtures'))
    words, stability, traces = [read_csv(source / name) for name in FILES]
    blocks = report_tables(stability, traces, cases, repeats)
    blocks['word-times'] = word_tables(words, fixtures, batches)
    operations = {row['method'] for row in words} | {row['operation'] for row in stability + traces}
    blocks['contracts'] = table(('Operation', 'Requested outputs and comparison',
                                 'Additional outputs and coverage gaps', 'External baseline'),
                                (columns for keys, *columns in CONTRACTS if operations.intersection(keys)))
    blocks['banner'] = ('> **PROVISIONAL SMOKE DATA, not a baseline**\n>\n'
                        '> Collected during concurrent builds to validate the measurement driver.'
                        if smoke else '')
    blocks['run'] = (
        f'Revision `{meta_value(meta, "revision")}`, dirty tree `{meta_value(meta, "dirty")}`, '
        f'UTC `{meta_value(meta, "utc")}`. Benchmark CPU affinity '
        f'`{meta_value(meta, "cpu_affinity")}`, total memory '
        f'{int(meta_value(meta, "memory_kib")) / 1024 ** 2:.1f} GiB. System load averages '
        f'were `{meta_value(meta, "load_before")}` before sampling and '
        f'`{meta_value(meta, "load_after")}` afterwards.\n\n'
        f'The run selected {len(cases)} quartic fixtures with {repeats} process '
        f'sample{"s" if repeats != 1 else ""} per available operation and {batches} batches '
        f'per word method with a {int(meta_value(meta, "word_node_budget")):,}-node word budget. '
        f'The per-process wall limit was {meta_value(meta, "wall_timeout_s")} s, '
        f'the cover search budget was {int(meta_value(meta, "cover_node_budget")):,} '
        f'refinement nodes, and the independent subgroup validation cap was '
        f'{int(meta_value(meta, "validation_cap")):,} generators at any one stabiliser level. '
        'The metadata records the toolchains, hardware, command lines and reference binary digests. '
        '[Run metadata](stabilisation.meta)'
    )
    text = page.read_text(encoding='utf-8')
    for name, block in blocks.items():
        text = replace_block(text, name, block)
    csv_out.mkdir(parents=True, exist_ok=True)
    for name in FILES:
        shutil.copyfile(source / name, csv_out / f'stabilisation-{name}')
    (csv_out / 'stabilisation.meta').write_text(redact(meta), encoding='utf-8')
    page.write_text(text, encoding='utf-8')


def main():
    global REFERENCE
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--out', type=Path, help='new directory for the raw run')
    mode.add_argument('--report', type=Path, help='completed raw run to report')
    parser.add_argument('--smoke', action='store_true', help='one process sample on two small fixtures')
    parser.add_argument('--cpu', type=int, help='pin instrument executions to this CPU')
    parser.add_argument('--reference', type=Path, help='nauty installation prefix containing bin/dreadnaut')
    parser.add_argument('--csv-out', type=Path, help='directory for the report data files')
    parser.add_argument('--page', type=Path, help='measurement page with the generated block markers')
    args = parser.parse_args()
    if args.report is not None:
        if (args.smoke or args.cpu is not None or args.reference is not None
                or args.csv_out is None or args.page is None):
            parser.error('--report requires --csv-out and --page')
        report(args.report, args.csv_out, args.page)
    else:
        if args.csv_out is not None or args.page is not None:
            parser.error('--csv-out and --page require --report')
        if args.cpu is not None and args.cpu not in os.sched_getaffinity(0):
            parser.error('--cpu must select a CPU in the current affinity mask')
        if args.reference is not None:
            REFERENCE = Path(os.path.abspath(args.reference))
        if not (REFERENCE / 'bin/dreadnaut').is_file():
            parser.error(f'no dreadnaut under {REFERENCE}; pass --reference')
        directory = Path(os.path.abspath(args.out))
        try:
            directory.mkdir(parents=True)
        except FileExistsError as exc:
            raise BaselineError(f'output already exists: {directory}') from exc
        Run(directory, args.cpu).measure(args.smoke)
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (BaselineError, OSError, ValueError, KeyError, InvalidOperation) as error:
        sys.exit(f'baseline: {error}')
