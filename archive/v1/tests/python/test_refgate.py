"""Always check an independent reading of P1, even without Julia (H-tests-01)."""
import os
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import refgate


class IndependentReference(unittest.TestCase):
    def test_trace_and_sign_mutations(self):
        rows = refgate.SAMPLE.read_bytes()
        self.assertEqual(len(rows.splitlines()), 125)
        changed = rows.replace(b"\t1000", b"\t1100", 1)
        with self.assertRaisesRegex(ValueError, "trace"):
            refgate.compare_records(rows, changed)
        with self.assertRaisesRegex(ValueError, "witness/sign"):
            refgate.compare_records(rows, rows.replace(b";sign=", b";sign=9", 1))
        with self.assertRaisesRegex(ValueError, "count"):
            refgate.compare_records(rows, rows.split(b"\n", 1)[0] + b"\n")

    def test_sealed_sample(self):
        cli = Path(os.environ.get("CANON_CLI", ROOT / "build/make/canon-cli"))
        if not cli.is_file() and os.environ.get("CANON_REQUIRE_CLI") != "1":
            self.skipTest("build canon-cli or set CANON_CLI")
        proc = subprocess.run([sys.executable, ROOT / "tools/refgate.py", "--cli", cli],
                              capture_output=True, text=True, timeout=120)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("125 records match", proc.stdout)


if __name__ == "__main__":
    unittest.main()
