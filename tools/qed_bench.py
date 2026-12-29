"""Sample the in-process Rust QED examples. Redirect stdout to a CSV file."""

import csv
import subprocess
import sys
from pathlib import Path


def timings(executable, args, expected, repeats):
    cmd = [executable, *args, "--repeat", str(repeats)]
    lines = subprocess.check_output(cmd, text=True).splitlines()
    if len(lines) != repeats:
        raise ValueError(f"{cmd} returned {len(lines)} samples")
    for line in lines:
        fields = dict(item.split("=") for item in line.split())
        found = tuple(int(fields[k]) for k in ("classes", "positive", "negative") if k in fields)
        if found != expected:
            raise ValueError((cmd, expected, found))
        yield int(fields["ns"])


def measure(executable, args, expected):
    calls = 1
    while sum(timings(executable, args, expected, calls)) < 5_000_000 and calls < 65536:
        calls *= 2
    # One additional warm batch in the process used for the samples.
    samples = list(timings(executable, args, expected, 22 * calls))[calls:]
    sums = [sum(samples[i:i + calls]) for i in range(0, len(samples), calls)]
    median = sorted(sums)[10] / calls
    p95 = sorted(sums)[19] / calls
    print(" ".join(args), calls, median, p95, file=sys.stderr)
    return [[*args[:3], " ".join(args[3:]), expected[0], i, calls, t, median, p95]
            for i, t in enumerate(sums)]


def main():
    executable = Path(sys.argv[1])
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["pairs", "photons", "loops", "options", "classes", "sample", "calls",
                     "sum_ns", "median_ns", "p95_ns"])
    for args, results in [
        (["1", "2", "4", "--proper"], (10584, 5432, 5152)),
        (["1", "2", "4", "--proper", "--furry"], (7608, 4648, 2960)),
        (["2", "0", "5"], (1162266, 581133, 581133)),
        (["1", "2", "6", "--proper"], (4109160, 2057352, 2051808)),
    ]:
        writer.writerows(measure(executable, args, results[:1]))
        writer.writerows(measure(executable, [*args, "--stream"], results))
        if args[2] == "4" and "--furry" not in args:
            writer.writerows(measure(executable, [*args, "--verify"], results))


if __name__ == "__main__":
    main()
