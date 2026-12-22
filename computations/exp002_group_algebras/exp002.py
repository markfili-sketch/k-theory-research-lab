"""EXP-002: K_0 of the group algebras F_p[C_n], p prime (semisimple and modular cases).

Question
    THM-011 predicts K_0(F_p[C_n]) = Z^r with [R] = (1, ..., 1), where r is
    the number of irreducible factors of x^n - 1 over F_p, and the factors
    F_p[x]/(f_i) = F_{p^{d_i}} have degrees d_i equal to the sizes of the
    p-cyclotomic cosets {a, ap, ap^2, ...} in Z/n.
    We compute r and the multiset {d_i} by THREE independent methods:
      A. Berlekamp: r = n - rank(Q - I), Q the Frobenius matrix on F_p[x]/(f)
      B. distinct-degree factorization via gcd(f, x^(p^d) - x)
      C. p-cyclotomic cosets modulo n (pure combinatorics, no polynomials)
    A and B use polynomial arithmetic over F_p; C uses none.

Reduction
    F_p[C_n] = F_p[x]/(x^n - 1). For p not dividing n, x^n - 1 is separable
    (gcd with its derivative n x^(n-1) is 1), so CRT gives a product of
    fields and THM-003 applies. The experiment checks the separability too.

Modular part (--modular, added 2026-12-22; THM-022)
    For n = p^a m with a >= 1, p not dividing m, THM-022 predicts
    K_0(F_p[C_n]) = Z^r with r = r(m), the number of irreducible factors of x^m - 1.
    The script does not compute K_0: it checks the ring-theoretic facts the proof uses
    (r local factors, counted without multiplicity) and prints the predicted rank.
    Checks, for every n <= max-n divisible by p:
      F. (x^m - 1)^(p^a) = x^n - 1 in F_p[x]   (the Frobenius identity used in the proof)
      A'. Berlekamp count n - rank(Q - I) on the NON-squarefree x^n - 1; its kernel
          {g : g^p = g} has one F_p-line per local factor, so it must equal r(m)
      C'. p-cyclotomic cosets modulo m (no polynomials), cross-checked against the
          number of factors found by distinct-degree factorization of x^m - 1 (B')
      D. brute force, when p^n <= 16384: the number of idempotents of F_p[x]/(x^n - 1)
         must be 2^A' (THM-022, step 7); this comparison uses neither C' nor B'
    and that x^n - 1 is NOT separable.

Arithmetic: exact (integers mod p). Evidence, not proof.

Reproduce
    python3 computations/exp002_group_algebras/exp002.py --max-n 40 --primes 2 3 5 7 11
    python3 computations/exp002_group_algebras/exp002.py --modular --max-n 40 --primes 2 3 5 7
"""
from __future__ import annotations

import argparse
import sys
from math import gcd


# polynomials over F_p: lists of coefficients, lowest degree first, no trailing zeros
def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, b, p):
    a = trim([x % p for x in a])
    b = trim([x % p for x in b])
    inv = pow(b[-1], p - 2, p)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        s = len(a) - len(b)
        for i, bi in enumerate(b):
            a[s + i] = (a[s + i] - c * bi) % p
        trim(a)
    return a


def pdiv(a, b, p):
    a = trim([x % p for x in a])
    b = trim([x % p for x in b])
    inv = pow(b[-1], p - 2, p)
    q = [0] * max(len(a) - len(b) + 1, 0)
    while len(a) >= len(b):
        c = a[-1] * inv % p
        s = len(a) - len(b)
        q[s] = c
        for i, bi in enumerate(b):
            a[s + i] = (a[s + i] - c * bi) % p
        trim(a)
    return trim(q)


def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return trim(r)


def pgcd(a, b, p):
    a, b = trim([x % p for x in a]), trim([x % p for x in b])
    while b:
        a, b = b, pmod(a, b, p)
    inv = pow(a[-1], p - 2, p)
    return [x * inv % p for x in a]


def ppowmod(base, e, f, p):
    result, base = [1], pmod(base, f, p)
    while e:
        if e & 1:
            result = pmod(pmul(result, base, p), f, p)
        base = pmod(pmul(base, base, p), f, p)
        e >>= 1
    return result


def rank_mod_p(M, p):
    M = [row[:] for row in M]
    r = 0
    cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r


def x_n_minus_1(n, p):
    return [p - 1] + [0] * (n - 1) + [1]


def method_A_berlekamp(n, p):
    f = x_n_minus_1(n, p)
    rows = []
    for i in range(n):
        xi_p = ppowmod([0, 1], p * i, f, p)          # x^(p i) mod f
        row = (xi_p + [0] * n)[:n]
        row[i] = (row[i] - 1) % p                    # Q - I
        rows.append(row)
    return n - rank_mod_p(rows, p)


def method_B_ddf(n, p):
    f = x_n_minus_1(n, p)
    degrees, d = [], 0
    h = [0, 1]
    while len(f) > 1:
        d += 1
        h = ppowmod(h, p, f, p)                      # x^(p^d) mod f
        g = pgcd(f, trim([(a - b) % p for a, b in zip(h + [0] * 2, [0, 1] + [0] * len(h))]), p)
        if len(g) > 1:
            k = (len(g) - 1) // d
            degrees += [d] * k
            f = pdiv(f, g, p)
            h = pmod(h, f, p)
        if d > n:
            raise RuntimeError("DDF did not terminate")
    return sorted(degrees)


def method_C_cosets(n, p):
    seen, sizes = set(), []
    for a in range(n):
        if a in seen:
            continue
        orbit, b = set(), a
        while b not in orbit:
            orbit.add(b)
            b = b * p % n
        seen |= orbit
        sizes.append(len(orbit))
    return sorted(sizes)


def separable(n, p):
    f = x_n_minus_1(n, p)
    df = trim([(i * c) % p for i, c in enumerate(f)][1:])
    return len(pgcd(f, df, p)) == 1


def is_prime(p):
    if not isinstance(p, int) or p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def validate(max_n, primes):
    if not isinstance(max_n, int) or max_n < 1:
        raise ValueError(f"max_n must be a positive integer, got {max_n!r}")
    if not primes:
        raise ValueError("at least one prime is required")
    bad = [p for p in primes if not is_prime(p)]
    if bad:
        raise ValueError(f"not prime: {bad}")
    if len(set(primes)) != len(primes):
        raise ValueError(f"repeated primes: {primes}")


def run(max_n, primes):
    validate(max_n, primes)
    rows, failures = [], []
    for p in primes:
        for n in range(1, max_n + 1):
            if n % p == 0:
                continue
            A = method_A_berlekamp(n, p)
            B = method_B_ddf(n, p)
            C = method_C_cosets(n, p)
            ok = separable(n, p) and A == len(B) == len(C) and B == C and sum(C) == n
            rows.append((p, n, A, B))
            if not ok:
                failures.append((p, n, A, B, C))
    return rows, failures


def p_part(n, p):
    a, m = 0, n
    while m % p == 0:
        a, m = a + 1, m // p
    return a, m


def frobenius_identity(n, p):
    a, m = p_part(n, p)
    g = [1]
    base = x_n_minus_1(m, p)
    for _ in range(p ** a):
        g = pmul(g, base, p)
    return g == trim(x_n_minus_1(n, p))


def method_D_idempotents(n, p, limit=16384):
    """Number of idempotents of F_p[x]/(x^n - 1) by brute force, or None if p^n > limit."""
    if p ** n > limit:
        return None
    from itertools import product
    count = 0
    for e in product(range(p), repeat=n):
        sq = [0] * n
        for i, x in enumerate(e):
            if x:
                for j, y in enumerate(e):
                    if y:
                        sq[(i + j) % n] = (sq[(i + j) % n] + x * y) % p
        if tuple(sq) == e:
            count += 1
    return count


def run_modular(max_n, primes):
    validate(max_n, primes)
    rows, failures = [], []
    for p in primes:
        for n in range(p, max_n + 1, p):
            a, m = p_part(n, p)
            A = method_A_berlekamp(n, p)
            C = method_C_cosets(m, p)
            B = method_B_ddf(m, p)
            F = frobenius_identity(n, p)
            D = method_D_idempotents(n, p)
            ok = (F and not separable(n, p) and A == len(C) and B == C
                  and (D is None or D == 2 ** A))
            rows.append((p, n, a, m, A, C, D))
            if not ok:
                failures.append((p, n, a, m, A, C, D, F))
    return rows, failures


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=40)
    ap.add_argument("--primes", type=int, nargs="+", default=[2, 3, 5, 7, 11])
    ap.add_argument("--show", action="store_true")
    ap.add_argument("--modular", action="store_true", help="check THM-022 (p divides n)")
    a = ap.parse_args(argv)
    try:
        validate(a.max_n, a.primes)
    except ValueError as err:
        ap.error(str(err))
    if a.modular:
        rows, failures = run_modular(a.max_n, a.primes)
        brute = sum(1 for r in rows if r[6] is not None)
        print(f"python {sys.version.split()[0]}  modular  primes={a.primes}  n<= {a.max_n}  "
              f"cases={len(rows)}  brute-force idempotent checks={brute}")
        print(f"failures: {len(failures)}")
        for f in failures:
            print("FAILURE (p, n, a, m, A, C, D, F):", f, file=sys.stderr)
        for p, n in [(2, 2), (2, 12), (3, 6), (2, 30)]:
            if n <= a.max_n and p in a.primes:
                _, m = p_part(n, p)
                print(f"predicted by THM-022: K_0(F_{p}[C_{n}]) = Z^{len(method_C_cosets(m, p))} (as for C_{m})")
        if a.show:
            for r in rows:
                print(r)
        return 1 if failures else 0
    rows, failures = run(a.max_n, a.primes)
    if not rows:
        ap.error("no admissible (p, n) pairs")  # defensive: n = 1 is always admissible
    print(f"python {sys.version.split()[0]}  primes={a.primes}  n<= {a.max_n}  cases={len(rows)}")
    print(f"failures: {len(failures)}")
    for f in failures:
        print("FAILURE (p, n, A, B, C):", f, file=sys.stderr)
    for p, n in [(2, 7), (2, 15), (3, 8), (5, 12)]:
        if n <= a.max_n and p in a.primes:
            print(f"K_0(F_{p}[C_{n}]) = Z^{len(method_C_cosets(n, p))}, residue degrees {method_C_cosets(n, p)}")
    if a.show:
        for r in rows:
            print(r)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
