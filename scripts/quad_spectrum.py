"""Verify the eight-step interior spectrum over every base.

The optional independent audit works backwards through the reflection
maps, solves a two-by-two system, and intersects inequalities in b-1.
Neither direction tests the finite ends of a numeral.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import gcd, lcm
from pathlib import Path
from subprocess import check_output
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/quad_spectrum.json"
DEN = 160**2 - 95**2
NEXT = (3, 0, 0, 1, 1, 2, 2, 3)
BITS = [tuple(k >> j & 1 for j in range(4)) for k in range(16)]


def pair(v, axis):
    return tuple(v[i] + v[(axis-i) % 4] for i in range(4))


def compatible(axis):
    # Compare input intervals for the mirrored columns at n=2.
    # The carry maps on a bit are 00, 01, 11 for all n>=2.
    for k, bits in enumerate(BITS):
        u = [3*bits[i]-bits[i-1] for i in range(4)]
        if all(abs(u[i]-u[(axis-i) % 4]) <= 2 for i in range(4)):
            yield k


def transpose():
    """Rows pulling either q'[0] or q'[1] back to any individual carry."""
    weights = []
    rows = ((1, 0, 0, 0), (0, 1, 0, 0))
    for t in reversed(range(8)):
        rows = tuple(pair(w, NEXT[t]) for w in rows)
        table = {}
        for k in compatible(NEXT[t-1]):
            bits = BITS[k]
            table[k] = tuple(x for w in rows for x in (
                -sum(w[i]*bits[i] for i in range(4)),
                sum(w[i]*(bits[i-1]-bits[i]) for i in range(4))))
        weights.append(table)
    check([(w[0]+w[3], w[1]+w[2]) for w in rows] == [(96,160),(160,96)],
          "wrong homogeneous map")
    return list(reversed(weights))


def halves(tables):
    for masks in product(*tables):
        rows = [t[k] for t, k in zip(tables, masks)]
        yield masks, *map(sum, zip(*rows))


def bounds(masks, a, h, e):
    """Solve the full digit constraints before taking congruences."""
    slope = (a, e, e, a)
    bias = (h, -h, -h, h)
    low, high = 1, None
    for k, axis in zip(masks, NEXT):
        bits = BITS[k]
        m, r = [], []
        for i, out in enumerate(bits):
            u = slope[i] - DEN*out
            v = bias[i] + DEN*(bits[i-1]-out)
            m.append(u)
            r.append(v)
            # 0 <= u*n+v <= DEN*n. Integer floor division is signed.
            if u < 0 or u > DEN:
                cap = v//(-u) if u < 0 else (-v)//(u-DEN)
                if cap < low:
                    return None
                high = min(high, cap) if high is not None else cap
            elif v < 0:
                if not u:
                    return None
                low = max(low, -(v//u))
            elif v > 0:
                if u == DEN:
                    return None
                low = max(low, -((-v)//(DEN-u)))
        slope, bias = pair(m, axis), pair(r, axis)
    check(slope == (a,e,e,a) and bias == (h,-h,-h,h), "unclosed profile")
    return low, high


def audit():
    tables = transpose()
    end = list(halves(tables[4:]))
    count = 0
    for left, u, v, w, z in halves(tables[:4]):
        for right, i, j, k, r in end:
            count += 1
            # (I-M)^{-1} applied to both offsets, M has rows
            # (96,160) and (160,96). DEN is the positive denominator.
            a = 95*(u+i)-160*(w+k)
            e = 95*(w+k)-160*(u+i)
            h = 95*(v+j)-160*(z+r)
            if not 0 < a+e < 4*DEN or (a == e and h == 0):
                continue
            d = DEN//gcd(DEN, a+e)
            factor = gcd(a*d*d, DEN)
            if h % factor:
                continue
            masks = left+right
            iv = bounds(masks, a, h, e)
            if not iv:
                continue
            low, high = iv
            unit = DEN//factor
            residue = (-h//factor)*pow(a*d*d//factor, -1, unit) % unit
            step = d*d*unit
            first = low+(residue*d*d-low) % step
            if (a-e)*first == -2*h:
                first += step
            if high is not None and first > high:
                continue
            check(high is None, "unexpected bounded domain")
            if a != e and (-2*h) % (a-e) == 0:
                bad = (-2*h)//(a-e)
                check(bad < first or (bad-first) % step, "flat interior point")
            c, extra = divmod(a+e, 65)
            s, drop = divmod(160*c-a, 255)
            h, warn = divmod(h, 255)
            check(not (extra or drop or warn), "carry coefficients")
            word = "".join(format(k, "x") for k in masks)
            yield word, c, s, h, first, step
    check(count == 2560000, "incomplete audit")


def parse(lines):
    for line in lines:
        word, *row = line.split()
        check(len(word) == 8 and len(row) == 5, "malformed pattern")
        yield word, *map(int, row)


def trace(row, n):
    """Recover the four input digits by cyclic closure. Use plain divmod."""
    word, c, s, h, _, _ = row
    d, r = divmod(c*n, 255)
    a, rem = divmod(160*d-s*n+h, 65)
    check(r == rem == 0 and d % gcd(255, n) == 0 and 2*a != d, "digit sum")
    q = origin = a, d-a, d-a, a
    for mask, axis in zip(word, NEXT):
        carry = start = int(mask, 16) >> 3
        y = []
        for i, value in enumerate(q):
            carry, digit = divmod(value+carry, n+1)
            check(carry == BITS[int(mask,16)][i], "carry disagrees")
            y.append(digit)
        check(carry == start, "cyclic carry")
        q = pair(y, axis)
    check(q == origin and sum(y) == d, "digit return")
    return tuple(y)


# Write n = u^2 * r, taking all possible square factors from 255.
ALLOW = {
    1: {1, 5, 9, 11, 17, 24, 27, 36, 37, 45, 50, 55, 59, 63},
    3: {0, 1, 3, 4, 5, 7, 11, 13, 15, 20, 21, 26, 29, 33, 35, 36,
        38, 39, 44, 46, 48, 52, 53, 59},
    5: {0, 1, 2, 7, 8, 10},
}
DENY = {
    17: {1, 14, 19, 27, 28, 31, 36, 37, 42, 46, 51, 57, 58},
    51: {31, 32, 33},
}


def possible(base):
    """Closed-form support for a nonconstant four-digit interior."""
    if base < 2:
        raise ValueError("base")
    if base in (2, 6, 46):
        return False
    n = base-1
    u = (3 if n % 9 == 0 else 1)*(5 if n % 25 == 0 else 1)*(17 if n % 289 == 0 else 1)
    r = n//(u*u)
    if u in ALLOW:
        return r % (13 if u == 5 else 65) in ALLOW[u]
    if u in DENY:
        return r % 65 not in DENY[u]
    return True


def powers(root, k):
    """Simpler membership tests when b is 2^k, 3^k or 10^k."""
    if k < 1:
        raise ValueError("exponent")
    if root == 2:
        return k > 1 and (k % 6 == 0 or k % 12 == 1 or k % 136 == 0)
    if root == 3:
        return k % 60 == 0 or k % 272 == 0
    if root == 10:
        return k % 6 <= 3 or k % 816 == 544
    raise ValueError("root")


def verify_support(counts, holes):
    period = len(counts)
    for n, c in enumerate(counts, 1):
        check(possible(n+1) == (c > holes[n]), "support in the first period")
        check(possible(n+period+1) == (c > 0), "eventual support")
    for root, step in ((2, 2040), (3, 4080), (10, 816)):
        # The exceptional bases are all smaller than root^6.
        check(pow(root, 6, period) == pow(root, 6+step, period), "power orbit")
        for k in range(1, 6+step):
            check(possible(root**k) == powers(root,k), "power test")


def spectrum(rows):
    check(len(rows) == len({r[0] for r in rows}) == 5148, "missing or repeated pattern")
    for row in rows:
        f, m = row[-2:]
        check(f > 0 and m > 0, "bad progression")
        for n in (f, f+m, f+10**50*m):
            trace(row, n)
    aps = Counter(r[-2:] for r in rows)
    period = lcm(*(m for _, m in aps))
    check(period == 845325, "period")
    counts = [0]*period
    holes = Counter()
    for (f,m), k in aps.items():
        start = (f-1) % m + 1
        for n in range(start, period+1, m):
            counts[n-1] += k
        for n in range(start, f, m):
            holes[n] += k
    exists = bytes(int(t > 0) for t in counts)
    for p in (3, 5, 13, 17):
        q = period//p
        check(exists[q:]+exists[:q] != exists, "smaller positivity period")
    check(period == 3**2 * 5**2 * 13 * 17**2, "prime factors")
    verify_support(counts, holes)
    check(all(c % 4 == 0 for c in counts), "multiplicity")
    check([k+1 for k,v in enumerate(counts) if v == 1856] == [period], "peak")
    return dict(scope="b-1, fixed low residue, eight alternating steps, interiors only",
                patterns=len(rows), classes=len(aps), least_eventual_period=period,
                exceptions=[[n, counts[(n-1) % period]-k] for n,k in sorted(holes.items())],
                positive_residues=sum(exists), density=str(Fraction(sum(exists),period)),
                mean=str(Fraction(sum(counts),period)), maximum=max(counts),
                digest_sha256=sha256("".join(" ".join(map(str,r))+"\n"
                                             for r in rows).encode()).hexdigest(),
                first_step_multiplicity=[[*k,m] for k,m in sorted(aps.items())])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dir", type=Path, default=ROOT/"build/native")
    p.add_argument("--audit", action="store_true", help="rederive all 2,560,000 branches")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    rows = list(parse(check_output([args.dir/"quad_spectrum"], text=True).splitlines()))
    if args.audit:
        check(rows == list(audit()), "independent derivation differs")
    result = spectrum(rows)
    store(REPORT, result, args.write)
    print(result["patterns"], result["classes"], result["density"])


if __name__ == "__main__":
    main()
