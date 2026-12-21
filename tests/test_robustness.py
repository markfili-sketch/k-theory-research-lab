"""Exhaustive checks and command-line behaviour of the experiments."""
import itertools
import json
import pathlib
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
for sub in ("exp001_idempotents", "exp002_group_algebras", "exp003_sl_elementary"):
    sys.path.insert(0, str(ROOT / "computations" / sub))
import exp001 as X1  # noqa: E402
import exp002 as X2  # noqa: E402
import exp003 as X3  # noqa: E402


def run_cli(script, *args):
    return subprocess.run([sys.executable, "-I", str(ROOT / "computations" / script), *map(str, args)],
                          capture_output=True, text=True, timeout=300)


class TestExhaustiveIdempotents(unittest.TestCase):
    """All 2x2 idempotents over F_2 and F_3: counts by rank and module dimensions (2r, r)."""

    def test_all_2x2(self):
        for p, expected in ((2, (1, 6, 1)), (3, (1, 12, 1))):
            K = X1.PrimeField(p)
            counts = [0, 0, 0]
            for a, b, c, d in itertools.product(range(p), repeat=4):
                e = [[a, b], [c, d]]
                if X1.mat_mul(K, e, e) != e:
                    continue
                det = (a * d - b * c) % p
                r = 2 if det else (0 if e == [[0, 0], [0, 0]] else 1)
                self.assertEqual(X1.rank(K, e), r)
                counts[r] += 1
                # R = M_2(F), k = 1: P = R e has dim 2r and E_11 P has dim r
                self.assertEqual(X1.module_dimensions(K, 2, 1, e), (2 * r, r))
            self.assertEqual(tuple(counts), expected, p)


class TestExhaustiveSL2(unittest.TestCase):
    def test_every_matrix_rebuilt(self):
        total = 0
        for p in (2, 3, 5, 7):
            K = X3.Fp(p)
            for a, b, c, d in itertools.product(range(p), repeat=4):
                if (a * d - b * c) % p != 1:
                    continue
                A = [[a, b], [c, d]]
                self.assertEqual(X3.rebuild(K, 2, X3.reduce_to_identity(K, A)), A, (p, A))
                total += 1
        self.assertEqual(total, 6 + 24 + 120 + 336)


class TestFieldInverse(unittest.TestCase):
    def test_zero_has_no_inverse(self):
        for p in (2, 5):
            for z in (0, p, -p):
                with self.assertRaises(ZeroDivisionError):
                    X3.Fp(p).inv(z)
                with self.assertRaises(ZeroDivisionError):
                    X1.PrimeField(p).inv(z)


class TestValidation(unittest.TestCase):
    def test_exp002_rejects_bad_input(self):
        for max_n, primes in ((4, [1]), (3, [4]), (0, [2]), (5, []), (5, [3, 3])):
            with self.assertRaises(ValueError):
                X2.run(max_n, primes)

    def test_exp003_rejects_bad_trials(self):
        for t in (0, -1):
            with self.assertRaises(ValueError):
                X3.run(2026, t)


class TestCommandLine(unittest.TestCase):
    def test_exp001_json_is_one_document(self):
        r = run_cli("exp001_idempotents/exp001.py", "--trials", 3, "--json")
        self.assertEqual(r.returncode, 0, r.stderr)
        data = json.loads(r.stdout)
        self.assertEqual(len(data["records"]), 3)
        self.assertEqual(data["failures"], 0)

    def test_bad_parameters_fail(self):
        for script, args in (("exp001_idempotents/exp001.py", ("--trials", 0)),
                             ("exp002_group_algebras/exp002.py", ("--max-n", 4, "--primes", 1)),
                             ("exp002_group_algebras/exp002.py", ("--max-n", 3, "--primes", 4)),
                             ("exp003_sl_elementary/exp003.py", ("--trials", -1))):
            r = run_cli(script, *args)
            self.assertNotEqual(r.returncode, 0, (script, args, r.stdout))
            self.assertTrue(r.stderr.strip(), (script, args))

    def test_default_runs_succeed(self):
        for script, marker in (("exp001_idempotents/exp001.py", "failures: 0"),
                               ("exp002_group_algebras/exp002.py", "cases=151"),
                               ("exp003_sl_elementary/exp003.py", "failures: 0")):
            r = run_cli(script)
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn(marker, r.stdout)


if __name__ == "__main__":
    unittest.main()
