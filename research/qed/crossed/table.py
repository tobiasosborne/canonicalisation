"""Run without arguments for the complete crossed ζ(3) table in raw units."""
from pathlib import Path
import sys

from banana import evaluate
from mixed_cut import mixed


def table(values):
    rows = ["n,G_lead,B_lead,X_zeta3"]
    for n, b in values.items():
        g = mixed(n)/3
        rows.append(f"{n},{g},{b},{8*g+7*b}")
    return "\n".join(rows)+"\n"


if __name__ == "__main__":
    if sys.argv[1:] == ["--check"]:
        data = table(evaluate(50))
        if data != Path(__file__).with_name('coefficients.csv').read_text():
            raise ArithmeticError("changed crossed table")
        print("all 49 crossed rows reproduced")
    else:
        sys.stdout.write(table(evaluate(int(sys.argv[1]) if len(sys.argv)>1 else 50)))
