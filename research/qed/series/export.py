"""Export raw per-sector integrated b^(2n) in the three-master basis."""
import argparse
import json

from rational import ZERO
from reduce import integrate

CHANNELS = ("1", "G", "B")


def arrays(result):
    if any(v for k,v in result.items() if k not in CHANNELS):
        raise ArithmeticError("unexpected additional channel")
    return {k:result.get(k,ZERO).arrays() for k in CHANNELS}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sector",choices=("A","X","two"))
    parser.add_argument("n",type=int)
    args = parser.parse_args()
    if args.n < 2:
        parser.error("n must be at least two")
    channels = arrays(integrate(args.sector,args.n))
    print(json.dumps({"sector":args.sector, "n":args.n, "channels":channels},
                     separators=(",",":")))
