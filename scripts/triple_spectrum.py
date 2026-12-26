"""All-base count of congruence-compatible interior triples, not of exterior paths.

Enumerate only 4**6 time patterns. Each pattern gives an affine family
in n=b-1. Exact linear inequalities and congruences describe its domain.
"""
from __future__ import annotations

from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check  # noqa: E402

PERIOD = 63**2


def count(n):
    """Number of (sum, axis digit, axis position) states, n = base - 1."""
    if n % 9:
        return 18 if n % 49 == 0 and n//49 % 9 in (1, 2, 4, 5, 6) else 0
    return {9: (18, 36), 27: (42, 114), 81: (78, 510)}[gcd(n, 81)][n % 49 == 0]


def branch(bits):
    """Return the domain before divisibility tests, or None if empty.

    Work in units of 1/189. At time zero the sum is C*n/63 and
    the axis digit is (a*n+c)/189. Carries are e on the axis,
    f on both other columns. Each digit is an affine form s*n+t.
    """
    C = sum((e+2*f) << (5-i) for i, (e, f) in enumerate(bits))
    diff = [e-f for e, f in bits]
    A = 4*diff[0]-2*diff[2]+diff[4]
    B = 4*diff[1]-2*diff[3]+diff[5]
    start = 3*C, C + 14*A + 7*B, 21*A
    D, a, c = start
    lo, hi = 1, None
    exceptions = set()
    for i, (e, f) in enumerate(bits):
        # A constant pair sum gives a constant next triple.
        if D == 3*a:
            if c == 0:
                return None
        elif 3*c % (D-3*a) == 0:
            exceptions.add(3*c//(D-3*a))
        # Input axis, off-axis sum, then the three output digits in carry order.
        rows = [(a, c, 189), (D-a, -c, 378), (2*a-189*e, 2*c+189*(f-e), 189),
                (D-a-189*f, -c+189*(e-f), 189), (D-a-189*f, -c, 189)]
        for slope, bias, ceiling in rows:
            for u, v in ((slope, bias), (ceiling-slope, -bias)):
                # u*n+v >= 0, with ordinary integer floor division.
                if u > 0:
                    lo = max(lo, -(v//u))
                elif u < 0:
                    bound = v//(-u)
                    hi = bound if hi is None else min(hi, bound)
                elif v < 0:
                    return None
        a, c = rows[2 if i%2 == 0 else 4][:2]
        D = 2*D - 189*(e+2*f)
    check((D, a, c) == start, "affine circuit")
    if hi is not None and lo > hi:
        return None
    return C, a, c, lo, hi, exceptions


def verify():
    total = valid = 0
    counts = Counter()
    for bits in product(((0, 0), (0, 1), (1, 0), (1, 1)), repeat=6):
        domain = branch(bits)
        if domain is None:
            continue
        total += 1
        C, a, c, lo, hi, exceptions = domain
        # Above the first period the only possible domain is an entire
        # congruence class of an unbounded branch. Test the first copy too.
        check(lo <= PERIOD and (hi is None or hi <= PERIOD)
              and all(t <= PERIOD for t in exceptions), "larger transient")
        active = False
        for n in range(1, PERIOD+1):
            if (C*n) % (63*gcd(63, n)) or (a*n+c) % 189:
                continue
            first = lo <= n and (hi is None or n <= hi) and n not in exceptions
            check(first == (hi is None), "exceptional initial value")
            if first:
                counts[n] += 3  # three positions of the axis
                active = True
        valid += active
    check(all(counts[n] == count(n) for n in range(1, PERIOD+1)), "closed formula")
    positive = sum(v > 0 for v in counts.values())
    check(positive*49 == 6*PERIOD, "density")
    check([n for n, v in counts.items() if v == 510] == [PERIOD], "least period")
    return total, valid, positive


if __name__ == "__main__":
    print("Feasible domains, active patterns, positive residues", *verify())
