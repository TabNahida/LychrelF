#!/usr/bin/env python3
"""Verify the ten balanced cuts against direct integer ancestors and native unit elimination."""
import argparse
from collections import defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts import verify_short_ancestors as inverse  # noqa: E402
from scripts import verify_power_ancestors as arithmetic  # noqa: E402

REPORT = ROOT/"results/six_cuts.json"
BASES = (*range(2, 49), 51, 53, 57, 63, 64, 65, 79, 80)
EXTRA = (127, 129, 255, 257, 1023, 1025, 2**20-1, 2**20, 2**20+1, 2**60-1, 2**60)
CUTS = tuple((0, i, j) for i, j in combinations(range(1, 6), 2))
TYPES = ("N", "N", "P", "M", "Q", "N", "I", "N", "I", "M")


def check(ok, why):
    if not ok:
        raise ValueError(why)


def ranks(b):
    """N splits all pairs. P and Q split the outer, M the second and I the inner pair."""
    pivot = b*(b-1)**2
    if b % 2 == 0:
        return dict(N=pivot, P=b-1, Q=b-1, M=b, I=b-1)
    d = b//2
    if d % 2 == 1:
        k = inverse.valuation(b+1)
        y = (b+1)//2**k//2
        a = k-int(y == 0)
        p = 3*d+y
        n = pivot+a*b
        q = p+1-int(y == 1)
        middle = (1+a)*b+(d+1)*int(y > 1)
        inner = b+2*d-max(1, 2*y)+(b-y)*int(y > 0)
    else:
        k = inverse.valuation(b-1)
        t = (b-1)//2**k
        y = t//2
        p = 3*d+2*(d-t)+y-int(b == 9)
        n = pivot+b+3*d//2+1
        q = p+1-int(b == 5)
        middle = 2*b+3*(d-t)+(k-1)+(2*d-2*y-1)*int(y > 0)
        inner = 2*b+d+5*(d//2-t)+(k-2)+(3*y+2)*int(y > 0)
    return dict(N=n, P=p, Q=q, M=middle, I=inner)


def evaluate(b):
    values = ranks(b)
    r = b*(b-1)**2
    check(b-1 <= values["P"] == min(values.values()) and 2*values["P"] <= 5*(b-1), "best cut")
    check(r <= values["N"] <= b*b*(b-1), "natural dimension")
    check(all(0 < n <= values["N"] for n in values.values()), "largest cut")
    rows = inverse.six_rows(b)
    ones = sum(inverse.mass(b, key) for key in rows)
    retained = sum(inverse.mass(b, key) for key, depth in rows.items() if depth <= 2)
    check(ones <= 2*r and 3*ones <= 4*retained, "half-error certificate")
    return dict(base=b, ones=ones, first_two_layers=retained, ranks=values,
                relative_half_error_natural_lower=(4*r-ones+7)//8,
                relative_half_error_paired_lower=(b-1)*(4*r-ones)//(4*r)
                + int((b-1)*(4*r-ones) % (4*r) != 0))


def binary_rank(words, axes, b):
    def index(word, side):
        return arithmetic.number(b, [word[i] for i in side])
    right = sorted(set(range(6))-set(axes))
    rows = defaultdict(int)
    for word in words:
        rows[index(word, axes)] |= 1 << index(word, right)
    pivots = {}
    for mask in rows.values():
        while mask:
            key = mask.bit_length()-1
            if key not in pivots:
                pivots[key] = mask
                break
            mask ^= pivots[key]
    return len(pivots)


def verify(text, bases):
    lines = text.splitlines()
    check(len(lines) == len(bases), "missing rank table")
    result = []
    for b, line in zip(bases, lines, strict=True):
        base, count, *raw = map(int, line.split())
        expected = evaluate(b)
        check(base == b and count == expected["ones"], "wrong base or mass")
        check(raw == [expected["ranks"][key] for key in TYPES], f"rank mismatch in base {b}")
        if b <= 9:
            words = [ds for n in arithmetic.direct(b) if len(ds := arithmetic.digits(b, n)) == 6]
            check(len(words) == count, "integer membership")
            check(raw == [binary_rank(words, axes, b) for axes in CUTS], "independent binary ranks")
        result.append(expected)
    return result


def run(bin_dir=None):
    with executable("six_cuts", bin_dir=bin_dir) as exe:
        raw = subprocess.check_output([exe], input="".join(f"{b}\n" for b in BASES), text=True)
    rows = verify(raw, BASES)
    sources = [Path(__file__).resolve(), ROOT/"scripts/six_cuts.cpp",
               ROOT/"scripts/verify_power_ancestors.py", ROOT/"scripts/verify_short_ancestors.py",
               ROOT/"scripts/native.py"]
    return dict(cuts=[dict(axes=list(axes), kind=kind) for axes, kind in zip(CUTS, TYPES, strict=True)],
                rows=rows, formula_examples=[evaluate(b) for b in EXTRA],
                native_sha256=sha256(raw.encode()).hexdigest(),
                sources={f.name: sha256(f.read_bytes()).hexdigest() for f in sources},
                scope="All balanced cuts of the six-digit ancestry tensor. Axes are zero-based.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    data = run(args.bin_dir)
    raw = json.dumps(data, sort_keys=True, indent=2)+"\n"
    if args.write:
        REPORT.write_text(raw)
    check(REPORT.read_text() == raw, "different rank report")
    print("Verified", len(CUTS)*len(data["rows"]), "balanced cuts over every field")


if __name__ == "__main__":
    main()
