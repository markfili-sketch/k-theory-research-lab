"""Tests for EXP-006 (forwarding and K_0, THM-024)."""
import pathlib
import sys
import unittest

HERE = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "computations" / "exp006_forwarding"))
import exp006 as X  # noqa: E402


class TestForwarding(unittest.TestCase):
    def test_same_spectrum_different_group(self):
        self.assertEqual(X.closed_walks(X.A, 12), X.closed_walks(X.B, 12))
        self.assertEqual(X.det(X.i_minus(X.A)), X.det(X.i_minus(X.B)))
        self.assertEqual(X.invariant_factors(X.i_minus(X.A)), [2, 2])
        self.assertEqual(X.invariant_factors(X.i_minus(X.B)), [1, 4])

    def test_entry_gcd_is_not_an_invariant(self):
        # delaying one edge keeps the group and destroys the gcd of the entries
        self.assertEqual(X.invariant_factors(X.i_minus(X.A_DELAYED)), [1, 2, 2])
        self.assertEqual(X.entry_gcd(X.i_minus(X.A)), 2)
        self.assertEqual(X.entry_gcd(X.i_minus(X.A_DELAYED)), 1)

    def test_one_and_three_copies(self):
        # written witness of THM-024 for A
        x = X.fire(X.A, X.fire(X.A, (1, 0), 0), 1)
        self.assertEqual(x, (5, 2))
        self.assertEqual(X.fire(X.A, (3, 0), 0), (5, 2))
        self.assertIsNone(X.meeting(X.B, (1, 0), (3, 0), 60))

    def test_conserved_weights(self):
        self.assertEqual(len(X.conserved_weights(X.A, 2)), 4)
        self.assertEqual(len(X.conserved_weights(X.B, 2)), 2)
        self.assertIn((1, 1), X.conserved_weights(X.B, 4))
        self.assertNotIn((1, 1), X.conserved_weights(X.A, 4))

    def test_search_agrees_with_k0(self):
        counts, failures = X.run()
        self.assertEqual(failures, [])
        self.assertEqual(counts, {"A": (19, 72), "B": (20, 71)})

    def test_validation(self):
        with self.assertRaises(ValueError):
            X.fire(X.A, (0, 1), 0)
        with self.assertRaises(ValueError):
            X.same_class(((1, 1), (0, 1)), (1, 0), (0, 1))


if __name__ == "__main__":
    unittest.main()
