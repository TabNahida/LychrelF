"""All two-step sources at a growing decimal step. See docs/decimal-lineage.md.

Verify the native calculation using high digits and both carries, without
recovering the sequence of labels used in the C++ implementation.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from math import gcd
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_grid as grid  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

old = grid.old
REPORT = ROOT/"results/decimal_lineage.json"
COLUMNS = (*grid.COLUMNS, "images")


@cache
def arcs(p, first, kind, state):
    """Assign a high digit of the first image and its reflected digit.

    A is the exposed high digit less the carry leaving the high side.
    For the outermost digit both the digit and carry are one.
    """
    a, c, prev = state
    out = []
    for h in ((1,) if first else (a, a+1)):
        low = p-h
        if not (0 <= h <= 9 and 0 <= low <= 9):
            continue
        for carry in (0, 1):
            q = low+10*carry-c
            b = q-10*(h-a)
            if not int(first) <= q <= 18 or not -1 <= b <= 9:
                continue
            if kind == 2:
                for start, end, cost, _ in old.edges(q, first):
                    if start == prev:
                        out.append(((b, carry, end), cost))
            else:
                mask = grid.possibilities(q, first, prev) if kind else 1
                if mask:
                    cost = sum(0 <= q-j <= 9 for j in range(int(first), 10))
                    out.append(((b, carry, mask), cost))
    return out


def reduce_rows(states, factors):
    for i in (0, 1):
        k = gcd(*(v[i] for v in states.values()))
        if k > 1:
            factors[i][k] += 1
            for v in states.values():
                v[i] //= k


def finish(p, kind, states):
    """Check the one remaining middle digit, with both possible parities."""
    n = len(p)-1
    sums = [0, 0]
    for (a, c, s), counts in states.items():
        if n%2 == 0:
            if 2*(a+c) != p[n//2]:
                continue
            good = (0, 3)
        else:
            choices = []
            for digit in range(10):
                carry, low = divmod(2*digit+c, 10)
                if 0 <= a+carry <= 9 and low+a+carry == p[n//2]:
                    choices.append(digit)
            check(len(choices) <= 1, "ambiguous central digit")
            if not choices:
                continue
            good = tuple(k for k in range(4) if
                         any(2*d+k%2 == choices[0]+10*(k//2) for d in range(10)))
        accepted = not kind or (s in good if kind == 2 else any(s >> k & 1 for k in good))
        if accepted:
            for i in (0, 1):
                sums[i] += counts[i]
    return sums


def products(p, kind):
    """Count profiles and starts, supported profiles and starts, or parent paths."""
    states = {(0, 0, int(kind != 2)): [1, 1]}
    factors = Counter(), Counter()
    interval = (67, 263, 2017)[kind]
    for j in range((len(p)-1)//2):
        following = {}
        for key, (u, v) in states.items():
            for target, cost in arcs(p[j], not j, kind, key):
                pair = following.get(target)
                if pair is None:
                    following[target] = [u, v*cost]
                else:
                    pair[0] += u
                    pair[1] += v*cost
        states = following
        if j%interval == interval-1:
            reduce_rows(states, factors)
    for bins, term in zip(factors, finish(p, kind, states), strict=True):
        bins[term] += 1
    return factors


def totals(raw):
    (i, m), (s, u), (a, b) = raw
    check(0 <= s <= a <= u <= m and a <= b and s <= i <= m, "invalid totals")
    return m, s, u, a, b, m-a, m-u, i-s, i


def image_sums(word):
    profile = grid.sums(word)
    check(len(word) >= 2 and profile[0] >= 12, "growth not forced with the required outside sum")
    digits = grid.digits(profile)
    return bytes(x+y for x, y in zip(digits, reversed(digits)))


def literal(word):
    p = image_sums(word)
    return totals([list(map(old.combine, products(p, kind))) for kind in range(3)])


ENGINE = ROOT/"build/native/decimal_lineage"
DEPTH = 768


def certificate(q):
    """Exclude an equal-width first addition and palindromes on both rows."""
    high, low = old.orbit.prefix_step(q)
    check(12 <= q[0] <= 18 and high[0] == 1 and low[0] >= 2, "outside digits")
    p = [a+b for a, b in zip(high, low, strict=True)]
    odd = next((j for j, v in enumerate(p) if v%2), None)
    check(odd is not None, "no forced asymmetric image")
    # Intermediates with the same second image necessarily have the same
    # width and p. Try a parent of that width using all four carry states.
    mask = 1
    t = 0
    blocked = forced = None
    for j, v in enumerate(p):
        if mask:
            mask = grid.possibilities(v, j == 0, mask)
            if not mask:
                blocked = j
        diff = v-t
        check(-1 <= diff <= 10, "bad growth label")
        if diff in (-1, 10):
            check(q[j] == 9, "exceptional label without a nine")
            if forced is None:
                forced = j
            t = 9-diff
        else:
            t = diff
            check(q[j] in (t, t+9), "label inconsistent with source")
    check(blocked is not None and forced is not None, "inconclusive prefix")
    return dict(first_impossible_flat_column=blocked, first_forced_nine=forced,
                first_odd_image_sum=odd, exposed=len(p))


def record(source, q, counts):
    saved = [int(c, 19) for line in source["sums"] for c in line]
    check(len(q) == DEPTH and q[:len(saved)] == saved, "different 196 prefix")
    digits = "0123456789ABCDEFGHI"
    suffix = "".join(digits[v] for v in q[len(saved):])
    return dict(time=source["steps"], width=source["digits"],
                integer_sha256=source["integer_sha256"], additional_sums=suffix,
                certificate=certificate(q), counts=counts)


def verify_table(records):
    for source, row in zip(grid.sources(), records, strict=True):
        q = [int(c, 19) for s in source["sums"]+[row["additional_sums"]] for c in s]
        check(row == record(source, q, row["counts"]), "width or parity certificate")
        grid.verify_counts(row, COLUMNS)


def audit(source, word):
    q = old.orbit.prefix(word, DEPTH)
    counts = grid.compare_counts(word, literal(word), ENGINE, COLUMNS)
    return record(source, q, counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", type=Path, nargs="+", default=[], help="endpoint words or transcripts")
    parser.add_argument("--native", action="store_true", help="also compare native counts on short words")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.native:
        words = ["39", "99", "549", "399", "69966", "9213456789", "97321223459"]
        rows = grid.batch(words, ENGINE, len(COLUMNS))
        check(rows == list(map(literal, words)), "native count mismatch")
    grid.endpoints(args, REPORT, audit, verify_table)
    print("Checked the 196 width and nonpalindrome certificates for both endpoints.")


if __name__ == "__main__":
    main()
