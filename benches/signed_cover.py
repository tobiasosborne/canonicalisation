#!/usr/bin/env python3
"""Time signed tensor coverage and its Lean replay on circular ladders.

Each of the 2n factors is a totally antisymmetric rank-three tensor. The
contractions follow the prism graph: two n-cycles joined by n rungs.
This is an experimental sample of one family. It says nothing about
other products. With --report it prints a table from a recorded CSV.
"""

import argparse
import csv
from pathlib import Path
from statistics import median
import subprocess
import sys
import time


def ladder(n):
    """The written product for the prism on 2n factors with 3n dummy pairs."""
    edges = [((0, i), (0, (i + 1) % n)) for i in range(n)]
    edges += [((1, i), (1, (i + 1) % n)) for i in range(n)]
    edges += [((0, i), (1, i)) for i in range(n)]
    labels = {(side, i): [] for side in (0, 1) for i in range(n)}
    for pair, (a, b) in enumerate(edges):
        labels[a].append(2 * pair)
        labels[b].append(2 * pair + 1)
    lines = ['tensor-v1', 'types 1', f'+ {len(edges)}', 'kinds 1',
             'commuting + 3 0 0 0 2', '- 1 0 2', '- 0 2 1', 'names 0', f'factors {2 * n}']
    lines += ['0 ' + ' '.join(map(str, labels[side, i])) for side in (0, 1) for i in range(n)]
    return '\n'.join(lines) + '\n'


def timed(command, limit, **kwargs):
    start = time.perf_counter()
    try:
        proc = subprocess.run(command, timeout=limit, capture_output=True, **kwargs)
    except subprocess.TimeoutExpired:
        return None, time.perf_counter() - start
    return proc, time.perf_counter() - start


def report(path):
    """One row per size: medians over the samples, and the worst replay."""
    with path.open(newline='', encoding='ascii') as stream:
        rows = list(csv.DictReader(stream))
    print('| Factors | Slots | Sign | Order | Proof bytes | Cover, median s | Replay, median s | Replay, max s | Samples |')
    print('|---:|---:|:---:|---:|---:|---:|---:|---:|---:|')
    for rungs in sorted({int(row['rungs']) for row in rows}):
        mine = [row for row in rows if int(row['rungs']) == rungs]
        cover = [row for row in mine if row['operation'] == 'cover']
        check = [row for row in mine if row['operation'] == 'cover-check']
        if any(row['status'] != 'ok' for row in mine) or len(check) != len(cover):
            states = sorted({f"{row['operation']} {row['status']}" for row in mine if row['status'] != 'ok'})
            print(f"| {2 * rungs} | {6 * rungs} | | | | | | | {', '.join(states) or 'incomplete'} |")
            continue
        first = cover[0]
        if any((row['sign'], row['order'], row['proof_bytes']) != (first['sign'], first['order'], first['proof_bytes'])
               for row in mine):
            sys.exit(f'signed_cover: samples disagree at {rungs} rungs')
        made = [float(row['wall_s']) for row in cover]
        seen = [float(row['wall_s']) for row in check]
        print(f"| {2 * rungs} | {6 * rungs} | {first['sign']} | {int(first['order']):,} | {int(first['proof_bytes']):,} "
              f"| {median(made):.3f} | {median(seen):.3f} | {max(seen):.3f} | {len(seen)} |")


def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--report':
        return report(Path(sys.argv[2]))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('producer', type=Path, help='canon-sparse-cover')
    parser.add_argument('checker', type=Path, help='canon-sparse-cover-check')
    parser.add_argument('--rungs', type=int, nargs='+', default=[3, 5, 7, 9])
    parser.add_argument('--repeat', type=int, default=3)
    parser.add_argument('--timeout', type=float, default=120)
    parser.add_argument('--nodes', type=int, default=100000)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--cpu', type=int)
    args = parser.parse_args()
    pin = ['taskset', '-c', str(args.cpu)] if args.cpu is not None else []
    args.artifacts.mkdir(parents=True, exist_ok=True)
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['rungs', 'factors', 'slots', 'sample', 'operation', 'status', 'wall_s',
                  'proof_bytes', 'sign', 'order'])
    for n in sorted(args.rungs):
        source = args.artifacts / f'ladder-{n}.tensor'
        source.write_text(ladder(n), encoding='ascii')
        for sample in range(1, args.repeat + 1):
            proof = args.artifacts / f'ladder-{n}-{sample}.cover'
            made, seconds = timed([*pin, args.producer, '--tensor', source, str(args.nodes)], args.timeout)
            ok = made is not None and made.returncode == 0
            sign = order = ''
            if ok:
                proof.write_bytes(made.stdout)
                fields = dict(line.split(None, 1) for line in made.stdout.decode('ascii').splitlines()[1:3])
                sign, order = fields['sign'], fields['order']
            status = 'ok' if ok else 'timeout' if made is None else 'failed'
            out.writerow([n, 2 * n, 6 * n, sample, 'cover', status, f'{seconds:.6f}',
                          proof.stat().st_size if ok else '', sign, order])
            if not ok:
                return
            seen, seconds = timed([*pin, args.checker, '--tensor', source, proof, str(args.nodes)], args.timeout)
            status = 'timeout' if seen is None else 'ok' if seen.returncode == 0 else 'failed'
            out.writerow([n, 2 * n, 6 * n, sample, 'cover-check', status, f'{seconds:.6f}',
                          proof.stat().st_size, sign, order])
            sys.stdout.flush()
            if status != 'ok':
                return


if __name__ == '__main__':
    main()
