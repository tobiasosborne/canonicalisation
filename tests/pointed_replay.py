"""Check Rust-to-Lean witnesses and mutations from the repository root."""

from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def verify(data: str, valid: bool) -> None:
    result = subprocess.run(
        ["lake", "env", "lean", "--run", "PointedReplay.lean"],
        cwd=ROOT / "lean",
        input=data,
        capture_output=True,
        text=True,
        check=False,
    )
    if valid:
        if result.returncode or result.stdout.strip() != "verified two gauges and two obstructions":
            raise RuntimeError(f"false rejection or checker error: {result}")
    elif result.returncode != 1 or "invalid pointed examples" not in result.stderr:
        raise RuntimeError(f"accepted a mutation or checker error: {result}")


def main() -> None:
    subprocess.run(["lake", "build", "Canon.PhaseCheck"], cwd=ROOT / "lean", check=True)
    data = subprocess.check_output(
        ["cargo", "run", "--quiet", "--locked", "--example", "pointed", "--", "--replay"],
        cwd=ROOT,
        text=True,
    )
    verify(data, True)
    rows = data.splitlines(keepends=True)
    # Mutations do not depend on which pivot basis the producer chose.
    for i, row in enumerate(rows):
        tag, *entries = row.split()
        zero = "0/1" if "/" in entries[0] else "0"
        changed = rows.copy()
        changed[i] = " ".join([tag] + [zero] * len(entries)) + "\n"
        verify("".join(changed), False)
    verify("".join(rows[:-1]), False)
    verify(data + "trailing\n", False)
    # Keep the gauge length and its nonzero value. This must be rejected
    # even if a field implementation happens to define 0 / 0 as zero.
    verify(data.replace("sign 0/1 ", "sign 0/0 ", 1), False)
    print("Pointed replay accepted the Rust witnesses and rejected seven mutations.")


if __name__ == "__main__":
    main()
