"""Tests for EXP-007 (university exam questions, THM-027, THM-028)."""
import pathlib
import sys
import unittest
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "computations" / "exp007_university"))
import exp007 as X  # noqa: E402


class TestUniversityQuestions(unittest.TestCase):
    def test_projective_ideals(self):
        self.assertEqual(X.projective_ideals(180), [1, 4, 5, 9, 20, 36, 45, 180])
        self.assertEqual(X.projective_ideals(4), [1, 4])  # 2Z/4 is not projective
        self.assertEqual(X.projective_ideals(6), [1, 2, 3, 6])  # 2Z/6 = Z/3 is

    def test_semisimple_rings(self):
        self.assertEqual(len(X.semisimple_rings(81)), 6)
        self.assertIn(((2, 3),), X.semisimple_rings(81))
        self.assertEqual(X.semisimple_rings(1), [()])
        for n in (12, 16, 64, 1008):
            for ring in X.semisimple_rings(n):
                size = 1
                for k, q in ring:
                    size *= q ** (k * k)
                self.assertEqual(size, n)

    def test_k2(self):
        for p in (2, 3, 5, 7, 13, 17):
            self.assertEqual(X.k2_order(p), 1)

    def test_tangent_idempotents(self):
        x = X.sphere_point(Fraction(1, 2), Fraction(-3))
        self.assertEqual(X.tangent_failures(x), 0)
        # negative control: off the sphere the identities fail
        self.assertGreater(X.tangent_failures((Fraction(1), Fraction(1), Fraction(0))), 0)


if __name__ == "__main__":
    unittest.main()
