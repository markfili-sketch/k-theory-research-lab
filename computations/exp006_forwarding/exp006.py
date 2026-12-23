"""EXP-006: what K_0 decides about forwarding, for two networks with the same spectrum.

    python3 computations/exp006_forwarding/exp006.py

A configuration counts the copies held at each node. One step ("firing" node i)
removes one copy at i and adds M[i][j] copies at every j. THM-024 says that two
nonzero configurations can reach a common one iff they have the same class in
K_0 = Z^n / rows of (I - M). Exact integer arithmetic, standard library only.
"""
from __future__ import annotations

import sys
from collections import deque
from itertools import combinations, product
from math import gcd

A = ((3, 2), (2, 1))
B = ((4, 1), (1, 0))
# A with one of its edges 1 -> 1 delayed by a new node 3: same K_0, larger matrix.
A_DELAYED = ((2, 2, 1), (2, 1, 0), (1, 0, 0))


def i_minus(m):
    return [[(i == j) - m[i][j] for j in range(len(m))] for i in range(len(m))]


def det(m):
    if not m:
        return 1
    return sum((-1) ** j * m[0][j] * det([r[:j] + r[j + 1:] for r in m[1:]]) for j in range(len(m)))


def invariant_factors(m):
    """Smith invariant factors of a square integer matrix, from gcds of minors."""
    n, previous, out = len(m), 1, []
    for k in range(1, n + 1):
        d = 0
        for rows in combinations(range(n), k):
            for cols in combinations(range(n), k):
                d = gcd(d, det([[m[i][j] for j in cols] for i in rows]))
        out.append(d // previous if previous else 0)
        previous = d
    return out


def entry_gcd(m):
    return gcd(*(x for row in m for x in row))


def closed_walks(m, length):
    n, p = len(m), [[int(i == j) for j in range(len(m))] for i in range(len(m))]
    out = []
    for _ in range(length):
        p = [[sum(p[i][k] * m[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        out.append(sum(p[i][i] for i in range(n)))
    return out


def conserved_weights(m, k):
    """All w in (Z/k)^n with w = M w: the weighted number of copies mod k never changes."""
    n = len(m)
    return [w for w in product(range(k), repeat=n)
            if all((sum(m[i][j] * w[j] for j in range(n)) - w[i]) % k == 0 for i in range(n))]


def same_class(m, x, y):
    """x = y in K_0, decided with weights mod |det(I - M)| (needs det != 0)."""
    k = abs(det(i_minus(m)))
    if k == 0:
        raise ValueError("det(I - M) = 0")
    return all((sum(a * b for a, b in zip(w, x)) - sum(a * b for a, b in zip(w, y))) % k == 0
               for w in conserved_weights(m, k))


def fire(m, x, i):
    if x[i] < 1:
        raise ValueError("no copy to forward at this node")
    return tuple(x[j] - (i == j) + m[i][j] for j in range(len(x)))


def reachable(m, start, cap):
    """Configurations with at most cap copies reachable from start, with a firing list."""
    seen, queue = {start: ()}, deque([start])
    while queue:
        x = queue.popleft()
        for i in range(len(x)):
            if x[i]:
                y = fire(m, x, i)
                if sum(y) <= cap and y not in seen:
                    seen[y] = seen[x] + (i + 1,)
                    queue.append(y)
    return seen


def meeting(m, x, y, cap):
    """A smallest common reachable configuration and the two firing lists, or None."""
    rx, ry = reachable(m, x, cap), reachable(m, y, cap)
    common = sorted(set(rx) & set(ry), key=lambda c: (sum(c), c))
    return (common[0], rx[common[0]], ry[common[0]]) if common else None


def run(cap=60, size=4):
    """Compare search with K_0 for all pairs of nonzero starts with at most `size` copies."""
    failures, counts = [], {}
    starts = [x for x in product(range(size + 1), repeat=2) if 0 < sum(x) <= size]
    for name, m in (("A", A), ("B", B)):
        reach = {x: set(reachable(m, x, cap)) for x in starts}
        yes = no = 0
        for x, y in combinations(starts, 2):
            met, same = bool(reach[x] & reach[y]), same_class(m, x, y)
            yes, no = yes + met, no + (not met)
            if met != same:
                failures.append((name, x, y, met, same))
        counts[name] = (yes, no)
    return counts, failures


def main():
    for name, m in (("A", A), ("B", B), ("A delayed", A_DELAYED)):
        q = i_minus(m)
        print(f"{name}: det(I-M)={det(q)}, invariant factors={invariant_factors(q)}, "
              f"gcd of entries={entry_gcd(q)}, closed walks={closed_walks(m, 6)}")
    for name, m in (("A", A), ("B", B)):
        print(f"{name}: conserved weights mod 2 {conserved_weights(m, 2)}; mod 4 {conserved_weights(m, 4)}")
        for x, y in (((1, 0), (3, 0)), ((0, 1), (0, 3)), ((1, 0), (5, 0)), ((1, 0), (0, 1))):
            print(f"  {x} and {y}: same class {same_class(m, x, y)}, meeting {meeting(m, x, y, 60)}")
    counts, failures = run()
    print(f"pairs that meet / do not meet: {counts}; disagreements with K_0: {len(failures)}")
    for f in failures:
        print("  ", f)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
