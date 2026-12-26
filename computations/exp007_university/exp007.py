"""EXP-007: answers to university exam questions, recomputed by exhaustion.

    python3 computations/exp007_university/exp007.py

Q1 projective ideals of Z/n        by definition (the map R -> I splits) vs 2^omega(n)
Q2 semisimple rings with N elements direct enumeration vs the counts stated in two exams and OEIS
Q3 K_2(F_p) from Matsumoto's presentation, p <= 200 (THM-028)
Q4 the idempotents of the tangent bundle of S^2 at rational points (THM-027)

Exact arithmetic, standard library only. Sources: reports/university-questions-2026-12-26.md
"""
from __future__ import annotations

import sys
from fractions import Fraction
from math import gcd

# A038538(1..99), read on oeis.org on 2026-12-26 through an extraction tool.
OEIS_A038538 = [
    1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 1, 2, 1, 1, 1, 6, 1, 2, 1, 2, 1, 1, 1, 3, 2, 1, 3, 2, 1, 1, 1, 8,
    1, 1, 1, 4, 1, 1, 1, 3, 1, 1, 1, 2, 2, 1, 1, 6, 2, 2, 1, 2, 1, 3, 1, 3, 1, 1, 1, 2, 1, 1, 2, 13,
    1, 1, 1, 2, 1, 1, 1, 6, 1, 1, 2, 2, 1, 1, 1, 6, 6, 1, 1, 2, 1, 1, 1, 3, 1, 2, 1, 2, 1, 1, 1, 8,
    1, 2, 2]


def factor(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def projective_ideals(n):
    """Divisors d of n such that dZ/n is projective.

    The surjection R -> dR, 1 -> d, splits iff some t in R has (n/d) t = 0 (so that
    d -> t is well defined on dR = R/(n/d)) and t d = d.
    """
    return [d for d in range(1, n + 1) if n % d == 0
            and any((n // d) * t % n == 0 and t * d % n == d % n for t in range(n))]


def semisimple_rings(order):
    """Semisimple rings with `order` elements, as sorted tuples of (n, q) for M_n(F_q)."""
    blocks = []
    for q in range(2, order + 1):
        if len(factor(q)) == 1:
            n = 1
            while q ** (n * n) <= order:
                if order % q ** (n * n) == 0:
                    blocks.append((n, q))
                n += 1

    def extend(rest, start):
        if rest == 1:
            yield ()
            return
        for i in range(start, len(blocks)):
            n, q = blocks[i]
            size = q ** (n * n)
            if rest % size == 0:
                for tail in extend(rest // size, i):
                    yield (blocks[i],) + tail

    return list(extend(order, 0))


def k2_order(p):
    """Order of Z/(p-1) (x) Z/(p-1) modulo log(u) log(1-u), u != 0, 1."""
    for g in range(1, p):
        log, x = {}, 1
        for k in range(p - 1):
            log.setdefault(x, k)
            x = x * g % p
        if len(log) == p - 1:
            break
    order = p - 1
    for u in range(2, p):
        order = gcd(order, log[u] * log[(1 - u) % p])
    return order


# Complex numbers are pairs of Fractions; matrices act on row vectors from the right.
def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def matmul(a, b):
    n = len(a)
    return [[tuple(sum(cmul(a[i][k], b[k][j])[c] for k in range(n)) for c in (0, 1))
             for j in range(n)] for i in range(n)]


def matadd(a, b):
    return [[(x[0] + y[0], x[1] + y[1]) for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(c, a):
    return [[cmul(c, x) for x in r] for r in a]


def sphere_point(s, t):
    """Inverse stereographic projection: a rational point of S^2."""
    d = 1 + s * s + t * t
    return (2 * s / d, 2 * t / d, (s * s + t * t - 1) / d)


def tangent_idempotents(x):
    """p (projection on T_x), X (v -> x cross v) and q+, q-."""
    zero = Fraction(0)
    p = [[(Fraction(i == j) - x[i] * x[j], zero) for j in range(3)] for i in range(3)]
    e = [[int(i == j) for j in range(3)] for i in range(3)]
    cross = [[(x[1] * v[2] - x[2] * v[1], zero), (x[2] * v[0] - x[0] * v[2], zero),
              (x[0] * v[1] - x[1] * v[0], zero)] for v in e]
    half = (Fraction(1, 2), zero)
    q_plus = scale(half, matadd(p, scale((zero, Fraction(-1)), cross)))
    q_minus = scale(half, matadd(p, scale((zero, Fraction(1)), cross)))
    return p, cross, q_plus, q_minus


def tangent_failures(x):
    p, cross, qp, qm = tangent_idempotents(x)
    zero = [[(Fraction(0), Fraction(0))] * 3 for _ in range(3)]
    trace = [tuple(sum(m[i][i][c] for i in range(3)) for c in (0, 1)) for m in (p, qp, qm)]
    checks = [
        sum(c * c for c in x) == 1,
        matmul(p, p) == p,
        matmul(cross, cross) == scale((Fraction(-1), Fraction(0)), p),
        matmul(qp, qp) == qp, matmul(qm, qm) == qm,
        matmul(qp, qm) == zero, matadd(qp, qm) == p,
        # +i eigenspace of J: q+ X = i q+
        matmul(qp, cross) == scale((Fraction(0), Fraction(1)), qp),
        trace == [(2, 0), (1, 0), (1, 0)],
    ]
    return checks.count(False)


def main():
    bad = 0

    limit = 400
    wrong = [n for n in range(2, limit + 1) if len(projective_ideals(n)) != 2 ** len(factor(n))]
    print(f"Q1 projective ideals of Z/n, 2 <= n <= {limit}: {len(wrong)} disagreements with 2^omega(n)")
    print(f"   n = 180: dZ/180 for d in {projective_ideals(180)}")
    bad += len(wrong)

    counts = [len(semisimple_rings(n)) for n in range(1, len(OEIS_A038538) + 1)]
    diff = sum(a != b for a, b in zip(counts, OEIS_A038538))
    print(f"Q2 semisimple rings with N elements, N <= {len(counts)}: {diff} disagreements with OEIS A038538")
    r81, r1008 = semisimple_rings(81), semisimple_rings(1008)
    noncomm = sum(any(n > 1 for n, _ in r) for r in r1008)
    print(f"   N = 81: {len(r81)} rings; K_0 = Z^r with order unit = the matrix sizes:")
    for r in r81:
        name = " x ".join(f"F_{q}" if n == 1 else f"M_{n}(F_{q})" for n, q in r)
        print(f"     {name}: Z^{len(r)}, unit {tuple(n for n, _ in r)}")
    print(f"   N = 1008: {len(r1008)} rings, {noncomm} not commutative (the exam states 12 and 2)")
    bad += diff + (len(r1008) != 12) + (noncomm != 2)

    primes = [p for p in range(2, 201) if factor(p) == {p: 1}]
    nontrivial = [p for p in primes if k2_order(p) != 1]
    print(f"Q3 K_2(F_p) from Matsumoto's presentation: {len(primes)} primes, {len(nontrivial)} non-trivial groups")
    bad += len(nontrivial)

    grid = [Fraction(a, b) for b in (1, 2, 3) for a in range(-4, 5)]
    points = {sphere_point(s, t) for s in grid for t in grid}
    failures = sum(tangent_failures(x) for x in points)
    print(f"Q4 tangent bundle idempotents: {len(points)} rational points, {failures} failures")
    bad += failures

    print(f"total failures: {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
