"""Tests for EXP-004 (theta on K_0(F x M_2(F)))."""
import pathlib
import subprocess
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "computations" / "exp004_FxM2"))
import exp004 as X  # noqa: E402


class TestTheta(unittest.TestCase):
    def test_three_values_match_lean_order(self):
        for p in (2, 3, 5):
            self.assertEqual(X.theta(X.IDEALS["F x 0"], p), (1, 0))
            self.assertEqual(X.theta(X.IDEALS["0 x col_1"], p), (0, 1))
            self.assertEqual(X.theta(X.IDEALS["A"], p), (1, 2))

    def test_run_no_failures(self):
        records, failures = X.run([2, 3, 5, 7])
        self.assertEqual(len(records), 16)
        self.assertEqual(failures, [])

    def test_non_ideal_detected(self):
        # the span of E12 alone is not a left ideal of M_2(F)
        self.assertFalse(X.is_left_ideal([(0, 0, 1, 0, 0)], 3))

    def test_validation(self):
        for bad in ([], [4], [2, 2], [1]):
            with self.assertRaises(ValueError):
                X.run(bad)

    def test_cli_bad_prime_exit_2(self):
        r = subprocess.run([sys.executable, "-I", str(HERE / "computations/exp004_FxM2/exp004.py"),
                            "--primes", "4"], capture_output=True, text=True)
        self.assertEqual(r.returncode, 2)
        self.assertIn("not prime", r.stderr)


if __name__ == "__main__":
    unittest.main()
