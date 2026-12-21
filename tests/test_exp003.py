"""Tests for EXP-003."""
import pathlib
import random
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "computations" / "exp003_sl_elementary"))
import exp003 as X  # noqa: E402


class TestElementary(unittest.TestCase):
    def test_reduction_rebuilds(self):
        rng = random.Random(1)
        for K in (X.Q(), X.Fp(2), X.Fp(5)):
            for n in (2, 3, 4):
                A = X.random_sl(K, n, rng)
                self.assertEqual(X.rebuild(K, n, X.reduce_to_identity(K, A)), A)

    def test_diag_needs_elementary_only(self):
        K = X.Fp(7)
        A = [[K.n(3), 0], [0, K.inv(3)]]   # diag(a, a^{-1})
        self.assertEqual(X.rebuild(K, 2, X.reduce_to_identity(K, A)), A)

    def test_sl2_orders(self):
        for p in (2, 3, 5):
            self.assertEqual(X.bfs_order_sl2(p), p * (p * p - 1))

    def test_full_run(self):
        fails, _ = X.run(2026, 80)
        self.assertEqual(fails, [])


if __name__ == "__main__":
    unittest.main()
