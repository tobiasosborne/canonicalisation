"""Generate closed statements for the pinned Lean kernel over Std."""
from collections import Counter
from pathlib import Path
from certificate import TABLE, source, difference, prove


def replay():
    rows = source()
    _, start, den = prove(rows)
    groups = [Counter() for _ in TABLE]
    for v, j, m, factors in difference(rows, TABLE):
        if not 0 <= j < len(groups):
            raise ValueError("unexpected offset")
        shifts = Counter(den)
        shifts.update(factors)
        if any(e < 0 for e in shifts.values()):
            raise ValueError("uncleared denominator")
        groups[j][m, tuple(sorted(shifts.elements()))] += v*3

    print(Path(__file__).with_name('Crossed.lean').read_text())
    print('open Crossed\nset_option maxHeartbeats 3000000')
    for j, group in enumerate(groups):
        records = []
        for (m, ss), v in sorted(group.items()):
            if v:
                if int(v) != v:
                    raise ValueError("fractional row")
                records.append(f'⟨{m}, {v}, {list(ss)}⟩')
        print(f'def rows{j} : List Row := [\n  ' + ',\n  '.join(records) + ']')
        print(f'theorem angular{j} (k : Nat) : total k rows{j} = 0 := '
              f'sound _ {start} (by decide) k')


if __name__ == "__main__":
    replay()
