"""EXP-001: classes of f.g. projective modules R^k e over R = M_n(F).

Question
    For an idempotent e in M_k(M_n(F)) = M_{kn}(F), the left R-module P = R^k e
    (row vectors over R times e) should satisfy
        dim_F P        = n * rank_F(e)
        dim_F E_11 P   = rank_F(e)
    so that [P] = rank_F(e) [V] in K_0(M_n(F)) = Z [V]  (THM-004).
    For n = 1 this is THM-001: [F^k e] = rank(e) [F].

Reduction implemented
    R^k is the space of n x kn matrices over F. P is the F-span of {A e}, A
    running over the matrix units of M_{n x kn}(F). E_11 P is the span of
    {E_11 A e}. Dimensions are computed by exact Gaussian elimination on the
    flattened matrices, *independently* of rank(e) (which is computed
    separately), so the two sides of each identity are compared, not assumed.

Arithmetic
    Exact: fractions.Fraction for F = Q, integers mod p for F = F_p.
    No floating point anywhere.

Reproduce
    python3 computations/exp001_idempotents/exp001.py --seed 2026 --trials 200
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from fractions import Fraction


# ---------------------------------------------------------------- fields ---

class Rationals:
    name = "Q"
    char = 0

    def zero(self):
        return Fraction(0)

    def one(self):
        return Fraction(1)

    def from_int(self, a):
        return Fraction(a)

    def inv(self, a):
        if a == 0:
            raise ZeroDivisionError
        return 1 / Fraction(a)

    def normalize(self, a):
        return Fraction(a)


class PrimeField:
    def __init__(self, p: int):
        self.p = p
        self.char = p
        self.name = f"F_{p}"

    def zero(self):
        return 0

    def one(self):
        return 1

    def from_int(self, a):
        return a % self.p

    def inv(self, a):
        a %= self.p
        if a == 0:
            raise ZeroDivisionError
        return pow(a, self.p - 2, self.p)

    def normalize(self, a):
        return a % self.p


# ---------------------------------------------------------- linear algebra ---

def mat_mul(K, A, B):
    n, m, l = len(A), len(B), len(B[0])
    assert len(A[0]) == m
    return [[K.normalize(sum(A[i][t] * B[t][j] for t in range(m))) for j in range(l)]
            for i in range(n)]


def identity(K, n):
    return [[K.one() if i == j else K.zero() for j in range(n)] for i in range(n)]


def rank(K, rows):
    """Rank of a list of row vectors, by exact Gaussian elimination."""
    M = [list(map(K.normalize, r)) for r in rows]
    if not M:
        return 0
    ncols = len(M[0])
    r = 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = K.inv(M[r][c])
        M[r] = [K.normalize(x * inv) for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [K.normalize(a - f * b) for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M):
            break
    return r


def inverse(K, A):
    n = len(A)
    M = [list(map(K.normalize, A[i])) + identity(K, n)[i] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        inv = K.inv(M[c][c])
        M[c] = [K.normalize(x * inv) for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [K.normalize(a - f * b) for a, b in zip(M[i], M[c])]
    return [row[n:] for row in M]


def random_invertible(K, N, rng):
    while True:
        S = [[K.from_int(rng.randint(-3, 3)) for _ in range(N)] for _ in range(N)]
        Sinv = inverse(K, S)
        if Sinv is not None:
            return S, Sinv


def random_idempotent(K, N, r, rng):
    """e = S D S^{-1} with D = diag(1^r, 0^{N-r}); e^2 = e by construction."""
    D = [[K.one() if (i == j and i < r) else K.zero() for j in range(N)] for i in range(N)]
    S, Sinv = random_invertible(K, N, rng)
    return mat_mul(K, mat_mul(K, S, D), Sinv)


# ------------------------------------------------------------- experiment ---

def module_dimensions(K, n, k, e):
    """Return (dim_F R^k e, dim_F E_11 R^k e) for R = M_n(F), e in M_{kn}(F)."""
    N = k * n
    spans, spans11 = [], []
    for a in range(n):
        for b in range(N):
            A = [[K.one() if (i == a and j == b) else K.zero() for j in range(N)]
                 for i in range(n)]
            Ae = mat_mul(K, A, e)
            spans.append([x for row in Ae for x in row])
            # E_11 (A e): keep only the first row
            first = list(Ae[0])
            spans11.append(first + [K.zero()] * (N * (n - 1)))
    return rank(K, spans), rank(K, spans11)


def trace(K, e):
    return K.normalize(sum(e[i][i] for i in range(len(e))))


def run(seed: int, trials: int, fields, max_n: int = 3, max_k: int = 3):
    rng = random.Random(seed)
    records, failures = [], []
    for t in range(trials):
        K = rng.choice(fields)
        n = rng.randint(1, max_n)
        k = rng.randint(1, max_k)
        N = n * k
        r_target = rng.randint(0, N)
        e = random_idempotent(K, N, r_target, rng)
        assert mat_mul(K, e, e) == [list(map(K.normalize, row)) for row in e], "not idempotent"
        rk = rank(K, e)
        dimP, dim11 = module_dimensions(K, n, k, e)
        tr = trace(K, e)
        ok = {
            "rank(e) == r_target": rk == r_target,
            "dimP == n*rank(e)": dimP == n * rk,
            "dim E11 P == rank(e)": dim11 == rk,
            "trace(e) == rank(e) in F": tr == K.from_int(rk),
        }
        rec = {"trial": t, "seed": seed, "field": K.name, "n": n, "k": k, "r_target": r_target,
               "e": [[str(x) for x in row] for row in e], "rank_e": rk,
               "dim_P": dimP, "dim_E11P": dim11, "class_in_Z[V]": dim11, **ok}
        records.append(rec)
        if not all(ok.values()):
            failures.append(rec)
    return records, failures


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--seed", type=int, default=2026)
    ap.add_argument("--trials", type=int, default=200)
    ap.add_argument("--json", action="store_true", help="print every record as JSON")
    args = ap.parse_args(argv)
    if args.trials < 1:
        ap.error("--trials must be a positive integer")
    fields = [Rationals(), PrimeField(2), PrimeField(3), PrimeField(7)]
    records, failures = run(args.seed, args.trials, fields)
    regular = [r for r in records if r["k"] == 1 and r["rank_e"] == r["n"]]
    summary = [
        f"python {sys.version.split()[0]}  seed={args.seed}  trials={args.trials}",
        f"fields: {[K.name for K in fields]}",
        f"failures: {len(failures)}",
        f"cases e = 1 in M_n(F) (regular module): {len(regular)}, "
        f"classes = {sorted({(r['n'], r['class_in_Z[V]']) for r in regular})}",
    ]
    if args.json:
        # stdout carries exactly one JSON document; the human summary goes to stderr
        print(json.dumps({"seed": args.seed, "trials": args.trials,
                          "failures": len(failures), "records": records}, indent=1))
        print("\n".join(summary), file=sys.stderr)
    else:
        print("\n".join(summary))
        for f in failures:
            print("FAILURE", json.dumps(f), file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
