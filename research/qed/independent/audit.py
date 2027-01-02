"""Run the independent reconstructions against producers and stored tables.

Producer modules are imported here only, and only for their output. The
modules that reconstruct a quantity take it as an argument.
"""
from pathlib import Path
import sys

import cartesian
import projection
import tables
import uv

ROOT = tables.ROOT


def producers():
    """(physical modes, generic-dimension routes, signed minors) of ABAB."""
    sys.path[:0] = [str(ROOT/"crossed"), str(ROOT/"series")]
    import kernel
    import modes
    return modes.modes(), kernel.spin_routes("X"), kernel.minors


def compare_modes(found, wanted):
    if found != wanted:
        keys = [k for k in {**found, **wanted} if found.get(k) != wanted.get(k)]
        raise ArithmeticError(f"{len(keys)} physical modes differ, first {min(keys)}")
    return len(found)


def compare_parent():
    """Two calculations inside this package: matrices and Clifford algebra."""
    for d in range(4, 9):
        if uv.cartesian_trace(d) != {k: v for k, v in uv.expected(d).items() if v}:
            raise ArithmeticError(f"parent trace by matrices differs at d={d}")


def residues(limit=tables.LAST):
    return projection.extract(projection.polynomials(cartesian.modes(), limit), limit)


def main():
    modes, routes, minors = producers()
    print(f"{compare_modes(cartesian.modes(), modes)} physical modes of ABAB agree with crossed/modes.py")

    compare_parent()
    uv.compare_routes(routes)
    data = uv.all_masks()
    uv.compare_minors(data, minors)
    uv.faces(data)
    print("parent traces agree with series/kernel.py at d=4..8, as do all 7 rooted minors")
    print("63 sets of short times and 10 contractions: no negative margin, 8 marginal sets")

    raw, adjacent, exchange, sequence, stream = tables.load()
    tables.verify(residues(), raw, adjacent, exchange, sequence, stream)
    print(f"n=2..{tables.LAST}: B_lead recomputed, pole and period columns recomputed from the lower loops")
    print(f"n=2..{tables.LAST}: stored Xr equal in all files, and R=R0+Xr/(128*4^n). Xr and R0 are not recomputed")


if __name__ == "__main__":
    if sys.argv[1:]:
        sys.exit("usage: audit.py")
    main()
