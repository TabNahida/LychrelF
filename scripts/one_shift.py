"""Check one-step shifts, sharp first palindromes and all Mersenne delays."""
from __future__ import annotations

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, radix_certificate, tenfold  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/one_shift.json"
LEAN = ROOT / "results/one_shift_lean.json"
MODULES = (*radix_certificate.MODULES[:-2], "ColumnTape", "CarryMirror", "OneMask",
           "OneProduct", "OneRecover", "OneWindow", "OneClock", "OneSharp",
           "CarryDifference", "OneExtension", "OneLimit", "OneDuration",
           "MersenneCuts", "MersenneFlow", "MersenneClock", "MersenneAll", "PalShift")
KEYS = ["OneShift.extremizers", "OneShift.sharp", "OneShift.all", "OneShift.Mask.unique",
        "OneShift.Mask.boundary", "OneShift.formula", "OneShift.lowerBound",
        "ColumnTape.palindrome", "ColumnTape.force", "OneShift.Mask.offset",
        "OneShift.Mask.duration", "OneShift.stops", "OneShift.mersenne",
        "MersenneClock.recover", "MersenneClock.classification", "MersenneClock.largeResidue",
        "MersenneClock.all", "PalShift.criterion", "PalShift.classification", "PalShift.doubles"]
BASES = (*range(3, 33), 63, 127)
LIMIT = 1 << 28


def reverse(b, x):
    z = 0
    while x:
        x, d = divmod(x, b)
        z = b*z+d
    return z


def mask_value(b, mask):
    n = 0
    for bit in mask:
        n = b*n+int(bit)
    return (b*b-1)*n


def binary_palindromes(b, d):
    for m in range(1 << ((d-1)//2), 1 << ((d+1)//2)):
        digits = bin(m)[2:]
        x = 0
        for bit in digits+digits[:d//2][::-1]:
            x = x*b+int(bit)
        yield x


def masks(d):
    """Brute force binary palindromes without singleton runs."""
    k = d-2
    if k < 2:
        return
    m = (k+1)//2
    for i in range(1 << (m-1), 1 << m):
        u = bin(i)[2:]
        a = u+u[:k//2][::-1]
        sizes = tuple(len(list(g)) for _, g in groupby(a))
        if min(sizes) >= 2:
            yield a, sizes


def kind(b):
    if b < 3:
        raise ValueError("expected a base at least three")
    if b & (b-1) == 0:
        return "power"
    if b & (b+1) == 0:
        return "mersenne"
    return "other"


def quick(family, sizes):
    return (max(sizes[::2]) <= 2+(family == "power")
            and (family == "mersenne" or 2 not in sizes[1::2]))


def extremal_counts(family, top):
    """Generating series for packets with symmetric runs, by total width."""
    if family not in ("power", "mersenne", "other"):
        raise ValueError("unknown family")
    packet = (4, 5) if family == "power" else (4,)
    gap = int(family != "mersenne")
    out = [0]*(top+1)
    for d in range(top+1):
        out[d] = int(d in packet)
        for a in packet:
            if d >= 2*a+gap:
                out[d] += 1  # two packets around a central gap
            out[d] += sum(out[d-2*(a+g)] for g in range(gap, d//2-a+1))
    return out


def wide_count(d):
    """Masks of a d-digit one-step shift that have no length-two run."""
    return tenfold.count(3, (d+1)//2-3)


def verify_word(b, mask, sizes):
    x = mask_value(b, mask)
    family = kind(b)
    j = b.bit_length()-1
    quick_hit = quick(family, sizes)
    bonus = family != "power" and min(sizes) >= 3
    n = x
    for i in range(j+3):
        r = reverse(b, n)
        if i < j+1:
            check(r != n, "premature palindrome")
        if i == j+1:
            check((n == r) == quick_hit, "equality case")
        if i:
            expected = (1+(b-1)*(1 << (i-1)))*x
            check((n == expected) == (i <= j+1 or bonus), "dyadic lifetime")
        n += r
    if bonus:
        check(n != (1+(b-1)*(1 << (j+2)))*x, "two extra steps")
    return x


def width_limit(b):
    d, q = 0, 1
    while q*b <= LIMIT:
        d, q = d+1, q*b
    return d


def scan(executable, b):
    return subprocess.check_output([executable, str(b), str(LIMIT)], text=True)


def parse(b, text):
    groups = defaultdict(list)
    sums = []
    width = 1
    current = []
    for line in text.splitlines():
        tag, *fields = line.split()
        base, d, *row = map(int, fields)
        check((base, d) == (b, width), "radix or width")
        if tag == "X":
            x, t = row
            check(b**(d-1) <= x < b**d and t > 0, "hit range")
            check(not current or current[-1] < x, "non-increasing hits")
            current.append(x)
            groups[t].append(x)
        elif tag == "D":
            size, n, operations = row
            check(size == b**d-b**(d-1) and n == len(current) and operations >= size, "totals")
            sums.append(operations)
            width += 1
            current = []
        else:
            raise ValueError("unrecognized scanner record")
    check(not current and width == width_limit(b)+1, "incomplete scan")
    return dict(base=b, widths=width-1, inputs=b**(width-1)-1, additions=sum(sums),
                hits=[[t, xs] for t, xs in sorted(groups.items())])


def verify_scan(row):
    b, d = row["base"], row["widths"]
    check(d == width_limit(b) and row["inputs"] == b**d-1, "width limits")
    groups = dict(row["hits"])
    check(row["hits"] == [[k, v] for k, v in sorted(groups.items())], "duplicate delays")
    first = []
    later = []
    for k in range(4, d+1):
        for m, sizes in masks(k):
            x = verify_word(b, m, sizes)
            first.append(x)
            if min(sizes) >= 3 and k < d:
                later.append(b*x)
    check(sorted(first) == groups.get(1, []), "one-step census")
    if kind(b) == "mersenne":
        q = b.bit_length()
        check(set(groups) <= {1, q} and sorted(later) == groups.get(q, []), "Mersenne census")
    if kind(b) == "power":
        numbers = [v for w in range(1, d+1) for v in binary_palindromes(b, w)]
        check(groups[b.bit_length()-1] == numbers, "binary palindrome census")
    intermediate = []
    seen = set()
    for k, xs in groups.items():
        check(1 <= k <= b.bit_length(), "delay")
        if k > 1 and (b+1) % (1 << (k-1)) == 0:
            check(b+1 == 1 << k, "carry residue")
        for x in xs:
            check(0 < x < b**d and x not in seen, "duplicate input")
            seen.add(x)
            n = x
            pal = []
            for t in range(k):
                r = reverse(b, n)
                if r == n:
                    pal.append(t)
                n += r
            check(n == b*x, "integer replay")
            check((0 in pal) == (b == 1 << k), "palindromic shift criterion")
            if b == (1 << k):
                check(pal == list(range(k)), "power of two plateau")
            elif pal:
                intermediate.append([b, x, k, pal])
    return intermediate


def verify(rows):
    check([row["base"] for row in rows] == list(BASES), "base list")
    inside = []
    for row in rows:
        inside.extend(verify_scan(row))
    counts = {key: extremal_counts(key, 400) for key in ("power", "mersenne", "other")}
    for d in range(1, 27):
        runs = [r for _, r in masks(d)]
        check(len(runs) == tenfold.amount(d, 1), "all masks")
        check(sum(min(r) >= 3 for r in runs) == wide_count(d), "wide masks")
        for f, numbers in counts.items():
            check(sum(quick(f, r) for r in runs) == numbers[d], "sharp counts")
    for j in (5, 13, 31, 61, 100):
        for b in ((1 << j)-1, 1 << j, (1 << j)+1):
            for m, sizes in masks(16):
                verify_word(b, m, sizes)
    return dict(scans=rows, intermediate=inside, selected=[
        dict(width=d, all=tenfold.amount(d, 1), wide=wide_count(d),
             earliest={f: a[d] for f, a in counts.items()})
        for d in (4, 5, 8, 9, 10, 16, 50, 100, 200, 400)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--native", type=Path, help="path to the built one_shift scanner")
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write and not args.native:
        parser.error("--write requires --native")
    if not 1 <= args.workers <= 32:
        parser.error("expected 1 to 32 workers")
    if args.native:
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            rows = list(pool.map(lambda b: parse(b, scan(args.native, b)), BASES))
    else:
        rows = json.loads(REPORT.read_text())["scans"]
    store(REPORT, verify(rows), args.write)
    print(sum(row["inputs"] for row in rows), "inputs in", len(rows), "bases")
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
        print("Checked sharp first hits, multiplier duration and Mersenne classification")


if __name__ == "__main__":
    main()
