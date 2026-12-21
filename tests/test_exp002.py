"""Tests for EXP-002."""
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "computations" / "exp002_group_algebras"))
import exp002 as X  # noqa: E402


class TestKnownFactorizations(unittest.TestCase):
    def test_hand_checked(self):
        # x^7-1 = (x+1)(x^3+x+1)(x^3+x^2+1) over F_2
        self.assertEqual(X.method_B_ddf(7, 2), [1, 3, 3])
        # x^4-1 = (x-1)(x+1)(x^2+1) over F_3, x^2+1 irreducible mod 3
        self.assertEqual(X.method_B_ddf(4, 3), [1, 1, 2])
        # x^4-1 splits over F_5 (4 | 5-1)
        self.assertEqual(X.method_B_ddf(4, 5), [1, 1, 1, 1])
        self.assertEqual(X.method_A_berlekamp(4, 5), 4)

    def test_separability_detects_p_divides_n(self):
        self.assertFalse(X.separable(4, 2))   # x^4-1 = (x+1)^4 over F_2
        self.assertTrue(X.separable(5, 2))

    def test_three_methods_agree(self):
        rows, failures = X.run(25, [2, 3, 5, 7])
        self.assertTrue(rows)
        self.assertEqual(failures, [])


if __name__ == "__main__":
    unittest.main()
