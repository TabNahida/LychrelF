#!/usr/bin/env python3
"""Schedule exact inverse searches and independently verify the short and six-digit rows."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from math import prod
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts import verify_power_ancestors as arithmetic  # noqa: E402

REPORT = ROOT/"results/short_ancestors.json"
LIMIT = 2**20
BASES = tuple(sorted(set(range(2, 130)) |
                     {2**k+i for k in (8, 12, 20, 32, 48, 59) for i in range(-4, 5)} |
                     {2**60-1, 2**60}))


def check(ok, why):
    if not ok:
        raise ValueError(why)


def short_rows(b):
    """Keys use the width and three reflected sums. A middle digit is counted twice."""
    if b < 3 or (b+1) & b:
        return {}
    k, d = b.bit_length(), b//2
    return {(3, 2*d, 2*d, 0): k+4, (3, 4*d, 4*d, 0): k+3,
            (4, d, 2*d, 0): k+3, (4, 2*d, 4*d, 0): k+2, (4, 3*d, 4*d, 0): k+3}


def valuation(n):
    check(n > 0, "valuation of nonpositive input")
    return (n & -n).bit_length()-1


def six_rows(b):
    result = {(6, b, b-1, b-2): 1}
    if b % 2 == 0:
        return result
    d = b//2
    for i in range(valuation(d+1)+1):
        x = (d+1)//2**i-1
        if x > 0:
            result[6, x, 2*d, 4*d-x] = i+2
            result[6, x, 3*d+1, 2*d-1-x] = i+2
    if d % 2 == 1:
        k = valuation(b+1)
        y = (b+1)//2**k//2
        if y:
            result[6, y, d, 2*d-y] = k+2
    else:
        k = valuation(b-1)
        for i in range(1, k):
            x = d//2**i
            result[6, x, 2*x, 3*x] = i+2
            result[6, x, 3*x, 5*x] = i+2
        y = (b-1)//2**k//2
        if y:
            result[6, y, b+2*y+1, 3*y+1] = k+2
    return result


def density(b):
    if b % 2 == 0:
        return Fraction(1)
    if b % 4 == 3:
        u = Fraction(1, 2**valuation(b+1))
        return Fraction(5, 3)-u/4-7*u**2/24
    u = Fraction(1, 2**valuation(b-1))
    return Fraction(53, 32)+3*u**2/4-15*u**3/4


def parse(text, first, last, full):
    lines = iter(text.splitlines())
    check(next(lines, "") == f"B {first} {last} {int(full)}", "wrong interval")
    found = {}
    for line in lines:
        fields = line.split()
        if fields[0] == "E":
            counts = tuple(map(int, fields[1:]))
            check(len(counts) == 6 and all(x >= 0 for x in counts), "invalid totals")
            check(next(lines, None) is None, "extra output")
            break
        check(fields[0] == "H" and len(fields) == 7, "invalid row")
        b, w, t, x, y, z = map(int, fields[1:])
        check(first <= b <= last and 1 <= w <= (6 if full else 4) and t >= 1, "outside query")
        row = w, x, y, z
        rows = found.setdefault(b, {})
        check(row not in rows, "duplicate row")
        rows[row] = t
    else:
        raise ValueError("missing interval totals")
    by_width = Counter(k[0] for rows in found.values() for k in rows)
    for w in range(1, 7 if full else 5):
        check(counts[w-1] == by_width[w], "inconsistent row count")
    check(counts[-1] >= last-first+1, "missing six-digit roots")
    return found, counts


def split_bounds(b, key):
    w, *sums = key
    check(1 <= w <= 6 and not any(sums[(w+1)//2:]), "invalid vector")
    result = []
    for i in range((w+1)//2):
        s = sums[i]
        if i == w-i-1:
            check(s % 2 == 0, "unpaired center")
            low = high = s//2
        else:
            low, high = max(int(i == 0), s-b+1), min(s, b-1)
        check(int(i == 0) <= low <= high < b and 0 <= s-high <= s-low < b, "invalid digit split")
        result.append((low, high))
    return result


def materialize(b, key, left):
    w, *sums = key
    ds = list(left)+[sums[i]-left[i] for i in reversed(range(w//2))]
    return arithmetic.number(b, ds)


def mass(b, key):
    return prod(high-low+1 for low, high in split_bounds(b, key))


def check_short(b, rows):
    check(rows == short_rows(b), "short ancestor mismatch")
    if not rows:
        return
    sizes = Counter()
    least = None
    for key, depth in rows.items():
        sizes[key[0]] += mass(b, key)
        n = materialize(b, key, [low for low, _ in split_bounds(b, key)])
        least = n if least is None else min(least, n)
        if key[0] == 3:
            x = n+arithmetic.number(b, arithmetic.digits(b, n)[::-1])
            check(any(ds == ds[::-1] for ds in [arithmetic.digits(b, i) for i in (n, x)]),
                  "three-digit first hit")
        for _ in range(depth):
            n += arithmetic.number(b, arithmetic.digits(b, n)[::-1])
        check(n == arithmetic.goal(b), "arrival step")
    check(least == b**2+(b//2)*b+b-2, "short minimum")
    check(sizes[3] == b and 2*sum(sizes.values())+1 == b*b+4*b, "short count")


def census(text, limit=LIMIT):
    found, counts = parse(text, 2, limit, False)
    expected = [2**k-1 for k in range(2, (limit+1).bit_length())]
    check(sorted(found) == expected, "missing or spurious Mersenne base")
    for b, rows in found.items():
        check_short(b, rows)
    return dict(through=limit, bases=expected, class_totals_by_width=counts,
                native_sha256=sha256(text.encode()).hexdigest())


def audit(b, rows):
    check_short(b, {k: t for k, t in rows.items() if k[0] < 5})
    check({k: t for k, t in rows.items() if k[0] == 6} == six_rows(b), "six-digit mismatch")
    if b % 2 == 0:
        check(rows == arithmetic.classes(b), "even classification")
    target = arithmetic.goal(b)
    inputs = {target: 0}
    by_width = Counter({7: 1})
    profile = Counter()
    for key, depth in rows.items():
        w = key[0]
        bounds = split_bounds(b, key)
        by_width[w] += mass(b, key)
        profile[w] += 1
        digits = [lo for lo, _ in bounds]
        n = materialize(b, key, digits)
        # Ordinary reversal of one representative must lead to a row
        # one step closer. All splittings give exactly the same image.
        nxt = n+arithmetic.number(b, arithmetic.digits(b, n)[::-1])
        if depth == 1:
            check(nxt == target, "wrong terminal")
        else:
            ds = arithmetic.digits(b, nxt)
            q = [ds[i]+ds[-1-i] for i in range((len(ds)+1)//2)]
            check(rows.get((len(ds), *q, *([0]*(3-len(q))))) == depth-1, "broken parent chain")
        if b <= 9:
            for left in product(*(range(lo, hi+1) for lo, hi in bounds)):
                value = materialize(b, key, left)
                check(value not in inputs, "duplicate integer")
                inputs[value] = depth
    if b <= 9:
        check(inputs == arithmetic.direct(b), "literal inverse set")
    c = density(b)
    width = b.bit_length()
    check(abs(by_width[6]-c*b**3) <= 60*b*b*width, "six-digit asymptotic control")
    check(by_width[5] <= 60*b*b*width, "five-digit bound")
    return dict(base=b, rows=[profile[i] for i in range(1, 7)],
                counts=[by_width[i] for i in range(1, 8)], total=sum(by_width.values()),
                depth=max(rows.values()), leading_coefficient=str(c), literal=(b <= 9))


def run(bin_dir=None):
    with executable("short_ancestors", bin_dir=bin_dir) as exe:
        def query(lo, hi, full):
            return subprocess.check_output([exe], input=f"{lo} {hi} {int(full)}\n", text=True)
        scan = census(query(2, LIMIT, False))
        controls = []
        for b in BASES:
            raw = query(b, b, True)
            found, _ = parse(raw, b, b, True)
            controls.append(dict(audit(b, found[b]), native_sha256=sha256(raw.encode()).hexdigest()))
    sources = [Path(__file__).resolve(), ROOT/"scripts/short_ancestors.cpp",
               ROOT/"scripts/verify_power_ancestors.py", ROOT/"scripts/native.py"]
    return dict(census=scan, controls=controls, sources={f.name: sha256(f.read_bytes()).hexdigest()
                                                        for f in sources},
                scope="Positive ancestors of the seven-digit A, continuing through palindromes.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    data = run(args.bin_dir)
    raw = json.dumps(data, sort_keys=True, indent=2)+"\n"
    if args.write:
        REPORT.write_text(raw)
    check(REPORT.read_text() == raw, "different inverse report")
    print("Verified short ancestors through", LIMIT, "and", len(data["controls"]), "full controls")


if __name__ == "__main__":
    main()
