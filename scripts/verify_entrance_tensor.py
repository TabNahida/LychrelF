#!/usr/bin/env python3
"""Audit the flattenings of five-digit A_1 ancestors and their half-error ranks."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts import verify_power_ancestors as arithmetic  # noqa: E402

REPORT = ROOT/"results/entrance_tensor.json"
LIMIT = 20
BASES = (*range(2, 66, 2), 80, 96, 100, 126, 128, 192, 256, 512, 1024, 65536, 2**LIMIT)
UNIT, NATIVE = 2**112, 2**96


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def dimension(b):
    return b*(b-1)


def mass(b):
    q = b//(b & -b)
    return (4*b*b-q*q)//3-2*b+q


def second_moment(b):
    """Sum of the fourth powers of the singular values, by block multiplication."""
    total = mass(b)
    while b % 2 == 0:
        b //= 2
        total += 4*mass(b)
    return total


def components(b):
    copies, j = {}, 0
    while b % 2 == 0:
        copies[j] = b*b//2
        j, b = j+1, b//2
    if b > 1:
        copies[j] = dimension(b)
    return copies


def binary_rank(rows):
    """Ordinary elimination over the two-element field, using packed columns."""
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()-1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def literal(b):
    """Build both matrices directly from the full integer inverse set."""
    natural = [0]*(b*b)
    paired = [0]*(b*b)
    for n in arithmetic.direct(b):
        ds = arithmetic.digits(b, n)
        if len(ds) == 5:
            u, v, c, w, z = ds
            check(c == b-1, "unexpected center")
            natural[u*b+v] |= 1 << (w*b+z)
            paired[u*b+z] |= 1 << (v*b+w)
    check(sum(x.bit_count() for x in natural) == mass(b), "literal mass")
    check(sum((x & y).bit_count()**2 for x in natural for y in natural) == second_moment(b),
          "literal Gram matrix")
    return binary_rank(natural), binary_rank(paired)


def children(x):
    """Bound both quadratic roots directly, without reciprocating either one."""
    a, b = x
    u, v = isqrt(a*(a+4*UNIT)), isqrt(b*(b+4*UNIT))
    # x + 2 - sqrt(x^2+4x) decreases with x.
    small = ((b+2*UNIT-v-1)//2, (a+2*UNIT-u+1)//2)
    large = ((a+2*UNIT+u)//2, (b+2*UNIT+v+2)//2)
    check(0 < small[0] <= small[1] < UNIT < large[0] <= large[1], "root interval")
    return small, large


def negative_levels(depth):
    """Each generation of the binomial tree contributes its sub-unit eigenvalues."""
    level = [(UNIT, UNIT)]
    sums = [(0, 0)]
    for j in range(1, depth+1):
        lo = hi = 0
        new = []
        for x in level:
            small, large = children(x)
            lo += small[0]
            hi += small[1]
            if j < depth:
                new.extend((small, large))
        sums.append((lo, hi))
        level = new
    return sums


def ceiling(n, d):
    return -(-n//d)


def check_rank(b, row, levels):
    w, r, c_lo, c_hi = row
    count = components(b)
    n = dimension(b)
    check(sum(k*2**j for j, k in count.items()) == n, "tree dimension")
    check(w == sum(k*(2**(j+1)-1) for j, k in count.items()) == mass(b), "tree mass")
    lo, hi = (sum(k*levels[j][i] for j, k in count.items()) for i in range(2))
    check(0 <= c_lo <= c_hi and max(lo*NATIVE, c_lo*UNIT) <= min(hi*NATIVE, c_hi*UNIT),
          "disjoint enclosures")
    check(c_hi-c_lo <= 4*b*b, "native enclosure width")
    above = dimension(b//2)
    check(4*hi <= w*UNIT and w <= 4*count[0], "unit plateau")
    common = (4*(n-above)-w)*UNIT
    check(ceiling(common+4*lo, 4*UNIT) == r == ceiling(common+4*hi, 4*UNIT),
          "wrong half-error rank")
    check(b*b//2 <= r <= n and 4*n >= 3*w, "approximation bounds")
    return dict(base=b, natural_rank=n, paired_rank=len(count), half_error_natural=r,
                half_error_paired=1, entries=w, second_moment=second_moment(b),
                subunit_numerator_interval=[c_lo, c_hi])


def verify(text, bases=BASES):
    lines = iter(text.splitlines())
    levels = negative_levels(max((b & -b).bit_length()-1 for b in bases))
    result = []
    for b in bases:
        if b <= 512:
            data = next(lines, "").split()
            check(len(data) >= 6 and len(data) % 2 == 0 and data[0] == "G", "graph header")
            values = list(map(int, data[1:]))
            expected = [v for pair in components(b).items() for v in pair]
            check(values == [b, mass(b), second_moment(b), *expected], "component census")
        data = next(lines, "").split()
        check(len(data) == 6 and data[:2] == ["S", str(b)], "spectrum header")
        row = check_rank(b, list(map(int, data[2:])), levels)
        if b <= 10:
            check(literal(b) == (row["natural_rank"], row["paired_rank"]), "literal cut ranks")
        result.append(row)
    check(next(lines, None) is None, "trailing data")
    return result


def limit_interval(row):
    b = 2**LIMIT
    check(row["base"] == b, "truncation base")
    a, c = row["subunit_numerator_interval"]
    lo = Fraction(5, 12)+Fraction(a, NATIVE*b*b)
    hi = Fraction(5, 12)+Fraction(c, NATIVE*b*b)+Fraction(1, 2*b)
    check(Fraction(512792, 10**6) < lo <= hi < Fraction(512794, 10**6), "asymptotic rank")
    return [str(lo), str(hi)]


def run(bin_dir=None):
    with executable("entrance_tensor", bin_dir=bin_dir, gmp=True) as exe:
        text = subprocess.check_output([exe], input="\n".join(map(str, BASES))+"\n", text=True)
    rows = verify(text)
    files = [Path(__file__).resolve(), ROOT/"scripts/native.py", ROOT/"scripts/entrance_tensor.cpp",
             ROOT/"scripts/verify_power_ancestors.py"]
    return dict(rows=rows, subunit_denominator=NATIVE, limit_interval=limit_interval(rows[-1]),
                sources={p.name: sha256(p.read_bytes()).hexdigest() for p in files},
                native_sha256=sha256(text.encode()).hexdigest(),
                scope="Five-digit ancestors. Ranks at relative Frobenius error at most 1/2.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = run(args.bin_dir)
    raw = json.dumps(data, sort_keys=True, indent=2)+"\n"
    if args.write:
        REPORT.write_text(raw)
    check(raw == REPORT.read_text(), "entrance tensor report differs")
    print("Verified", len(data["rows"]), "rank calculations and limiting interval", data["limit_interval"])


if __name__ == "__main__":
    main()
