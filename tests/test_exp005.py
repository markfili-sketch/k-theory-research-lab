"""Tests for EXP-005 (comparison with PARI/GP and GAP). Tool tests are skipped if not installed."""
import contextlib
import io
import pathlib
import shutil
import sys
import unittest
from collections import Counter
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "computations" / "exp005_external"))
import exp005 as X  # noqa: E402

TOOLS = all(shutil.which(t) for t in ("gp", "gap"))


def options(*args):
    return X.parser().parse_args(["--max-n", "12", "--max-n-meataxe", "8", "--max-disc", "200",
                                  "--max-cyclotomic", "7", "--max-certify", "7", "--max-sl2", "5",
                                  "--trials", "10", "--max-rim", "7", "--rim-samples", "2", *args])


class TestOwnSide(unittest.TestCase):
    def test_expected_factors(self):
        # x^6 - 1 = (x + 1)^2 (x^2 + x + 1)^2 over F_2
        self.assertEqual(X.expected_factors(6, 2), Counter({(1, 2): 1, (2, 2): 1}))

    def test_reduced_forms(self):
        self.assertEqual([X.reduced_forms(D) for D in (-3, -4, -20, -23, -47, -163)], [1, 1, 2, 3, 5, 1])

    def test_fundamental(self):
        self.assertEqual([D for D in range(-24, 0) if X.is_fundamental(D)],
                         [-24, -23, -20, -19, -15, -11, -8, -7, -4, -3])

    def test_missing_and_extra_cases_are_failures(self):
        self.assertEqual(len(X.compare({1: 1, 2: 2}, {2: 2, 3: 3})), 2)


@unittest.skipUnless(TOOLS, "gp and gap not installed")
class TestExternal(unittest.TestCase):
    def test_all_checks_agree(self):
        for name, check in X.CHECKS.items():
            if name != "gap-wedderga":
                with self.subTest(name):
                    cases, failures, _ = check(options())
                    self.assertGreater(cases, 0)
                    self.assertEqual(failures, [])

    def test_wrong_own_values_are_detected(self):
        wrong = lambda n, p: [1] * n  # noqa: E731
        with mock.patch.object(X.exp002, "method_C_cosets", wrong):
            self.assertTrue(X.pari_factor(options())[1])
            self.assertTrue(X.gap_meataxe(options())[1])
        with mock.patch.object(X, "OEIS_A000927", [2] + X.OEIS_A000927[1:]):
            self.assertTrue(X.oeis_h_minus(options())[1])

    def test_tool_errors_are_not_silent(self):
        for run, script in ((X.gp, 'print("a|1"); error("x");'), (X.gap, 'Print("a|1\\n"); Error("x");')):
            with self.assertRaises(RuntimeError):
                run(script)

    def test_exit_code_on_disagreement(self):
        with mock.patch.object(X, "reduced_forms", lambda D: 0), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(X.main(["--only", "pari-quadratic", "--max-disc", "50"]), 1)


if __name__ == "__main__":
    unittest.main()
