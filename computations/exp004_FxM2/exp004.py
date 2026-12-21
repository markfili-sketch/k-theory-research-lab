"""EXP-004: the invariant theta on K_0(F x M_2(F)) for F = F_p, computed exactly.

Question
  For A = F x M_2(F), the Lean file `KTheoryLab/Examples.lean` defines
      theta[M] = (dim_F e1 M, dim_F E11 e2 M),   e1 = (1, 0), e2 = (0, I),
  and proves theta[F x 0] = (1, 0), theta[0 x F^2_col] = (0, 1), theta[A] = (1, 2).
  Here we recompute the same three values by linear algebra over F_p, in the same
  order, for left ideals of A given by spanning sets, and check:
    (a) each spanning set spans a left ideal (closed under left multiplication);
    (b) the three theta values above;
    (c) dim_F M = theta_1 + 2 theta_2 for every ideal tested (an M_2(F)-module N
        has dim_F N = 2 dim_F E11 N);
    (d) additivity on A = (F x 0) + (0 x col_1) + (0 x col_2) (direct sum);
    (e) regression: the component-swapping map (a, b) -> (b, a) agrees with theta on
        the regular class only up to the swap, and differs on [F x 0].

Algorithm
  Elements of A are 5-tuples (a, m11, m12, m21, m22) over Z/p. Products are computed
  componentwise. Dimensions are ranks mod p by Gaussian elimination (exact).

Reduction: theta is the map of Lean's `thetaFM2`: the product decomposition by the
central idempotents (L3) followed by the Morita corner M -> E11 M (L4) and dim_F.
Evidence, not proof: the proof is the Lean file and THM-006/THM-007.

Reproduce
    python3 computations/exp004_FxM2/exp004.py --primes 2 3 5 7
"""
from __future__ import annotations

import argparse
import json
import sys


def is_prime(p: int) -> bool:
    return p >= 2 and all(p % d for d in range(2, int(p ** 0.5) + 1))


def mul(x, y, p):
    a, m11, m12, m21, m22 = x
    b, n11, n12, n21, n22 = y
    return ((a * b) % p,
            (m11 * n11 + m12 * n21) % p, (m11 * n12 + m12 * n22) % p,
            (m21 * n11 + m22 * n21) % p, (m21 * n12 + m22 * n22) % p)


def rank(vectors, p):
    rows = [list(v) for v in vectors]
    r = 0
    ncols = len(rows[0]) if rows else 0
    for c in range(ncols):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][c], p - 2, p)
        rows[r] = [(v * inv) % p for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % p:
                f = rows[i][c]
                rows[i] = [(vi - f * vr) % p for vi, vr in zip(rows[i], rows[r])]
        r += 1
    return r


BASIS = [tuple(1 if i == j else 0 for i in range(5)) for j in range(5)]
E1 = (1, 0, 0, 0, 0)          # (1, 0)
E2_E11 = (0, 1, 0, 0, 0)      # (0, E11) = E11 e2

IDEALS = {
    "F x 0": [(1, 0, 0, 0, 0)],
    "0 x col_1": [(0, 1, 0, 0, 0), (0, 0, 0, 1, 0)],
    "0 x col_2": [(0, 0, 1, 0, 0), (0, 0, 0, 0, 1)],
    "A": BASIS,
}
EXPECTED = {"F x 0": (1, 0), "0 x col_1": (0, 1), "0 x col_2": (0, 1), "A": (1, 2)}


def is_left_ideal(span, p):
    d = rank(span, p)
    return all(rank(span + [mul(b, x, p)], p) == d for b in BASIS for x in span)


def theta(span, p):
    return (rank([mul(E1, x, p) for x in span], p),
            rank([mul(E2_E11, x, p) for x in span], p))


def run(primes):
    if not primes:
        raise ValueError("at least one prime is required")
    if len(set(primes)) != len(primes):
        raise ValueError("primes must be distinct")
    for p in primes:
        if not is_prime(p):
            raise ValueError(f"{p} is not prime")
    records, failures = [], []
    for p in primes:
        for name, span in IDEALS.items():
            t = theta(span, p)
            dim = rank(span, p)
            rec = {"p": p, "ideal": name, "theta": list(t), "dim": dim,
                   "left_ideal": is_left_ideal(span, p)}
            records.append(rec)
            if not rec["left_ideal"]:
                failures.append((p, name, "not a left ideal"))
            if t != EXPECTED[name]:
                failures.append((p, name, f"theta {t} != {EXPECTED[name]}"))
            if dim != t[0] + 2 * t[1]:
                failures.append((p, name, f"dim {dim} != theta_1 + 2 theta_2"))
        parts = IDEALS["F x 0"] + IDEALS["0 x col_1"] + IDEALS["0 x col_2"]
        if rank(parts, p) != 5:
            failures.append((p, "A", "summands do not form a direct sum"))
        total = tuple(sum(theta(IDEALS[k], p)[i] for k in ("F x 0", "0 x col_1", "0 x col_2"))
                      for i in range(2))
        if total != theta(IDEALS["A"], p):
            failures.append((p, "A", f"not additive: {total}"))
        swap = lambda t: (t[1], t[0])  # noqa: E731
        if swap(theta(IDEALS["F x 0"], p)) == theta(IDEALS["F x 0"], p):
            failures.append((p, "F x 0", "swap regression not detected"))
    return records, failures


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--primes", type=int, nargs="+", default=[2, 3, 5, 7])
    ap.add_argument("--json", action="store_true", help="print one JSON document to stdout")
    args = ap.parse_args(argv)
    try:
        records, failures = run(args.primes)
    except ValueError as e:
        ap.error(str(e))
    if args.json:
        print(json.dumps({"primes": args.primes, "records": records,
                          "failures": [list(f) for f in failures]}))
    else:
        for r in records:
            print(f"p={r['p']}  {r['ideal']:<10} theta={tuple(r['theta'])}  dim={r['dim']}")
    for f in failures:
        print("FAIL", f, file=sys.stderr)
    print(f"{len(records)} cases, {len(failures)} failures", file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
