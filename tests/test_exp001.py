"""Tests for EXP-001 (run: python3 -m unittest discover -s tests -v)."""
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "computations" / "exp001_idempotents"))
import exp001 as X  # noqa: E402


class TestExactLinearAlgebra(unittest.TestCase):
    def test_rank_basic(self):
        Q = X.Rationals()
        self.assertEqual(X.rank(Q, [[1, 2], [2, 4]]), 1)
        self.assertEqual(X.rank(Q, [[1, 0], [0, 1]]), 2)
        F2 = X.PrimeField(2)
        self.assertEqual(X.rank(F2, [[1, 1], [1, 1]]), 1)
        # rank depends on the field: det = 2
        self.assertEqual(X.rank(Q, [[1, 1], [1, -1]]), 2)
        self.assertEqual(X.rank(F2, [[1, 1], [1, -1]]), 1)


class TestTHM004Classes(unittest.TestCase):
    """Deterministic checks of the table in THM-004."""

    def check(self, K, n):
        N = n
        I = X.identity(K, N)                                         # e = 1: regular module R
        E11 = [[K.one() if i == j == 0 else K.zero() for j in range(N)] for i in range(N)]  # simple V
        dimR, clsR = X.module_dimensions(K, n, 1, I)
        dimV, clsV = X.module_dimensions(K, n, 1, E11)
        self.assertEqual((dimR, clsR), (n * n, n))   # [R] = n [V]
        self.assertEqual((dimV, clsV), (n, 1))       # [V] = generator

    def test_regular_vs_simple(self):
        for K in (X.Rationals(), X.PrimeField(2), X.PrimeField(5)):
            for n in (1, 2, 3, 4):
                with self.subTest(field=K.name, n=n):
                    self.check(K, n)


class TestRandomIdempotents(unittest.TestCase):
    def test_no_failures(self):
        fields = [X.Rationals(), X.PrimeField(2), X.PrimeField(3), X.PrimeField(7)]
        records, failures = X.run(seed=2026, trials=60, fields=fields)
        self.assertEqual(len(records), 60)
        self.assertEqual(failures, [])


if __name__ == "__main__":
    unittest.main()
