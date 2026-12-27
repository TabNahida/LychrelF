"""Exact counts and maximum lengths of consecutive and alternate palindromes."""
from __future__ import annotations

import argparse
from functools import lru_cache
from hashlib import sha256
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import power_cuts, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/pal_chains.json"
TABLE = ROOT/"results/pal_chains.txt"
MODULES=("CodedLychrel","EndpointGrowth","DyadicGrowth","Ordinary","MiddleDigits","PowerRoots","ColumnTape",
         "PalColumns","PalChain","PalSplit","PalLengths","PalMersenne")
KEYS=["PalSteps."+s for s in ("landing","quietOK","maskOK","jump","still","subdivision","makeJump",
      "evenBound","evenMax","attainedEven","oddBound","oddMax","attainedOdd","mersenneBound",
      "mersenneMax","attainedMersenne")]
LEAN=ROOT/"results/pal_chains_lean.json"

BINARY_MODULES=(*power_cuts.MODULES[:power_cuts.MODULES.index("CutDecode")+1],
                "MiddleDigits","PowerRoots","ColumnTape","ShiftEdge","ShiftGraph","ShiftClock",
                "PalColumns","PalChain","PalSpacing","PalFour","PalLocal","PalApart","PalLanding")
BINARY_KEYS=["Spaced."+s for s in ("shortIff","Short.inside","Inside.sum","four","sharp","classification","nine","extension","twoSteps",
              "branches","localTest","three","thinOK","thickOK")]
BINARY_LEAN=ROOT/"results/pal_spacing_lean.json"


def longest(b):
    """Return the number of palindromes and the least maximizing input."""
    check(b >= 2, "radix")
    r = (b-1).bit_length()-1
    if b % 2 == 0:
        return r+1, 1
    u = (b+1)//2
    v = (u & -u).bit_length()-1
    u >>= v
    return (3*v+2 if u == 1 else r+v+2), u


def count_seq(n, weight):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, b+weight*a
    return a


def landing(b, d):
    """Hit counts, then distinct results. Each pair is (no growth, growth)."""
    check(b >= 2 and d > 0, "width or radix")
    if d == 1:
        return ((b-1)//2, b % 2)*2
    k = d//2-1
    center = (b+1)//2 if d % 2 else 1
    stay = b*(b-1)//2*(b*(b+1)//2)**k*center
    images = (b-1)*b**k*center
    if b == 2:
        j = (d-1)//2
        return stay, count_seq(j, 2), images, count_seq(j, 1)
    factor = 1+(d % 2)*(b % 2)
    return stay, (b-2)*(b-1)**k*factor, images, 2**k*factor


def both(b, d):
    """Palindromic d-digit targets with parents at both widths."""
    check(b >= 2 and d > 0, "radix or width")
    if d == 1:
        return 0
    if b >= 3 or d % 2 == 0:
        return landing(b, d-1)[3]
    k = (d-3)//2
    return sum(comb(k-1-j, j) for j in range(1, (k-1)//2+1, 2))


def first_hit(b, d):
    """One addition to the first palindrome when the input itself must fail."""
    a, k, _, _ = landing(b, d)
    m = (b-1)//2
    return a-m*(m+1)**((d-1)//2), k-(b % 2)*2**((d-1)//2)


# For each threshold the first grammar is sparse and the second has no
# singleton runs. A word starts and ends with a packet of ones.
RULES = (
    (lambda p: p == 1, lambda g: g >= 1),
    (lambda p: p >= 2, lambda g: g >= 2),
    (lambda p: p == 1, lambda g: g == 1 or g >= 3),
    (lambda p: 2 <= p <= 3, lambda g: g >= 3),
    (lambda p: p == 1, lambda g: g >= 4),
    (lambda p: p == 3, lambda g: g == 3 or g >= 5),
)


@lru_cache(None)
def packet_counts(rule, limit):
    """Remove a symmetric packet pair and possibly a pair of gaps."""
    packet, gap = RULES[rule]
    packets = [i for i in range(1, limit+1) if packet(i)]
    gaps = [i for i in range(1, limit+1) if gap(i)]
    outer = [0]*(limit+1)
    ways = [0]*(limit+1)
    for p in packets:
        ways[p] += 1
        for g in gaps:
            if 2*p+g > limit:
                break
            ways[2*p+g] += 1
            if 2*(p+g) <= limit:
                outer[2*(p+g)] += 1
    choices = [(i, n) for i, n in enumerate(outer) if n]
    for n in range(1, limit+1):
        for extra, weight in choices:
            if extra >= n:
                break
            ways[n] += weight*ways[n-extra]
    return tuple(ways)


def alternate(d, limit=1000):
    check(1 <= d <= limit, "packet width")
    return [packet_counts(i, limit)[d] for i in range(6)]


def maximizing(b, d):
    check(b >= 2 and d > 0, "radix and width")
    if b % 2 == 0:
        return 1 << ((d-1)//2)
    return packet_counts(0, max(d, 1000))[d]


def direct(b, x):
    steps = 0
    while True:
        y, a = 0, x
        while a:
            a, z = divmod(a, b)
            y = b*y+z
        if y != x:
            return steps
        steps += 1
        x *= 2


def check_rows(text):
    rows = iter(text.splitlines())
    starts = total = 0
    for b in range(2, 129):
        bound, least = longest(b)
        check(direct(b, least) == bound, "one-digit example")
        d, hi = 1, b
        while hi <= (1 << (28 if b == 2 else 22)):
            tag, *values = next(rows).split()
            v = list(map(int, values))
            check(tag == "W" and v[:2] == [b, d] and len(v) >= 8, "input coverage")
            check(tuple(v[2:6]) == landing(b, d), "one-step counts")
            hist = dict(zip(v[6::2], v[7::2], strict=True))
            amount = (b-1)*b**((d-1)//2)
            check(min(hist) >= 1 and max(hist) <= bound and sum(hist.values()) == amount,
                  "palindromic input count")
            check(hist.get(bound, 0) == maximizing(b, d), "maximizers")
            starts += hi-hi//b
            hi *= b
            d += 1
    for d in range(1, 58):
        tag, *values = next(rows).split()
        w, a, b, *numbers = map(int, values)
        check(tag == "S" and w == d and a+b == 1 << ((d-1)//2), "binary coverage")
        check(alternate(d) == numbers, "binary run counts")
        total += a+b
    check(next(rows, None) is None, "extra data")
    return starts, total


def summary(text):
    starts, total = check_rows(text)
    data = dict(table_sha256=sha256(text.encode()).hexdigest(), starts=starts,
                binary_palindromes=total, maxima=[], spacing=[], landings=[])
    for b in (2, 3, 4, 5, 7, 8, 10, 11, 15, 31, 63, 127, 255, 1023, 65535):
        n, a = longest(b)
        check(direct(b, a) == n, "maximal chain")
        data["maxima"].append(dict(base=b, length=n, first=a, at_200=maximizing(b, 200)))
    for d in (1, 7, 10, 16, 32, 57, 100, 200, 1000):
        v = alternate(d)
        data["spacing"].append(dict(width=d, two=v[:2], three=v[2:4], four=v[4:]))
    for b, d in ((2, 28), (2, 100), (2, 200), (3, 12), (10, 10), (10, 11), (10, 200)):
        a, k, t, g = landing(b, d)
        data["landings"].append(dict(base=b, width=d, inputs=[a, k], outputs=[t, g],
                                     first=list(first_hit(b, d)), both_next_width=both(b, d+1)))
    return data


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    src = (subprocess.check_output([args.native/"pal_chains"], text=True)
           if args.search else TABLE.read_text())
    report = summary(src)
    if args.search and args.write:
        TABLE.write_text(src)
    check(src == TABLE.read_text(), "table changed")
    store(REPORT, report, args.search and args.write)
    print(report["starts"], "inputs and", report["binary_palindromes"], "binary palindromes")
    if args.lean:
        for modules, keys, f in ((MODULES, KEYS, LEAN), (BINARY_MODULES, BINARY_KEYS, BINARY_LEAN)):
            with TemporaryDirectory() as tmp:
                store(f, proof_replay.verify(Path(tmp), modules, keys), args.write)


if __name__ == "__main__":
    main()
