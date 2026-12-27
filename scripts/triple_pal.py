"""Binary palindromes reaching eight times their value in three additions.

Lean proves the language, the positive-step result, disjointness and exact
counts at all widths. The independent C++ scan enumerates every palindrome
up to the chosen width and recovers both parent counts by arithmetic.
"""
from __future__ import annotations

import argparse
from collections import Counter
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import power_cuts, proof_replay  # noqa: E402
from scripts.binary_overlap import rev  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/triple_pal.json"
LEAN = ROOT / "results/triple_pal_lean.json"
MODULES = (*power_cuts.MODULES, "PowerAncestors", "PowerCount", "EvenEntrance",
           "PositiveSteps", "PalWeave", "PalRoute", "PalMachine", "PalSyntax",
           "PalCharacter", "PalNumbers", "MiddleDigits", "ImagePairs", "TwoWidths",
           "PalEntrance", "BinaryOverlap", "PalParents", "PalWidths")
KEYS = ["TriplePal."+k for k in ("characterization", "original", "sameLabel", "disjoint",
                                "recursion", "census", "atTwoHundred", "atOneThousand",
                                "short", "widths")]

LIMIT = 56


def number(d):
    """Count the palindromes with T^3 y = 8 y of exactly d bits."""
    if d < 6:
        return 0
    n = (d-6)//2
    return sum(comb(n-3*i, i) for i in range(n//4+1))


def distribute(m, n):
    return comb(n+m-1, m-1) if m else int(not n)


def parents(d):
    """Distribution by the two exponents. -1 means no parent at that width."""
    result = Counter()
    for s in range(1, (d+2)//8+1):
        budget = (d+2)//2-4*s
        if d%2 and s%2:
            result[-1, s-1] += distribute(s, budget)
            continue
        for x in range(budget+1):
            n = distribute((s+1)//2, x)*distribute(s//2, budget-x)
            if n:
                result[2*s-1+x, s-1] += n
    return result


def palindrome(bits):
    return "".join(("10"+"1"*(h+2)+"01") if i%2 == 0 else "0"*(h+2)
                   for i, h in enumerate(bits))


def halves(budget):
    yield (budget*2,)
    for a in range(budget-3):
        for t in halves(budget-4-a):
            yield (a, *t, a)


def words(d):
    if d < 6:
        return
    for row in halves((d-6)//2):
        a = list(row)
        a[len(a)//2] += d%2
        yield palindrome(a)


def step3(y):
    for _ in range(3):
        y += rev(y)
    return y


def direct(top):
    """Independent integer and width checks, including disjoint labels."""
    for d in range(1, top+1):
        found = set()
        for h in range(1 << ((d-1)//2), 1 << ((d+1)//2)):
            y = (h << (d//2)) + (rev(h) & ((1 << (d//2))-1))
            if step3(y) == 8*y:
                found.add(format(y, "b"))
        accepted = set(words(d))
        check(found == accepted and len(found) == number(d), "grammar")
        labels = set()
        for w in found:
            y = int(w, 2)
            z, rem = divmod(y, 3)
            check(rem == 0 and rev(z) == z and (2*z).bit_length() == d-1 and
                  2*z + rev(2*z) == y, "short parent")
            u = w+"000"
            # Parse through the moving cuts without reading the packet heights.
            shape = []
            while u:
                high = len(shape)%2 == 0
                check(u.startswith("10" if high else "01"), "chunk")
                rest = u[2:].lstrip("1" if high else "0")
                shape.append(len(u)-len(rest))
                u = rest
            check(power_cuts.encode(2, shape) == tuple(map(int, w+"000")), "entrance")
            a = power_cuts.heights(shape)
            check(all(k+4 == m for k, m in zip(a, shape)), "unit gaps")
            labels.add(power_cuts.orbit_label(tuple(shape)))
        check(len(labels) == number(d), "disjoint classes")


def small():
    """Complete exceptions to the positive-step width classification."""
    prev = set()
    rows = []
    for d in range(1, 14):
        now = {x+rev(x) for x in range(1 << (d-1), 1 << d)}
        if d < 6 or d%2:
            for y in sorted(now & prev):
                if rev(y) == y:
                    x = y
                    for i in range(1, 13):
                        x += rev(x)
                        if x == rev(x):
                            rows.append([d, y, i])
                            break
                    else:
                        raise ValueError("missing positive return")
        prev = now
    return rows


def native(path, rows, counts):
    actual, pairs = [], {}
    seen = set()
    raw = subprocess.check_output([path, str(LIMIT)], text=True)
    for line in raw.splitlines():
        op, *fields = line.split()
        d, *args = map(int, fields)
        if op == "P":
            actual.append([d, *args])
        elif op == "D":
            check(d not in seen and args == [1 << ((d-1)//2)], "native domain")
            seen.add(d)
        elif op == "C":
            a, b, n = args
            check((d, a, b) not in pairs, "duplicate bucket")
            pairs[d, a, b] = n
        else:
            raise ValueError("unexpected row")
    check(actual == rows and seen == set(range(1, LIMIT+1)), "palindrome exclusions")
    check(pairs == {(d, a, b): n for d, a, b, n in counts}, "multiplicities")


def verify(path=None):
    rows = small()
    data = []
    count = [1]*4
    for _ in range(4, 498):
        count.append(count[-1]+count[-4])
    for i, n in enumerate(count):
        check(number(6+2*i) == number(7+2*i) == n, "recurrence")
    direct(26)
    for d in range(1, LIMIT+1):
        c = parents(d)
        check(sum(c.values()) == number(d), "distribution")
        check(any(a >= 0 for a, _ in c) == (d >= 6 and (d%2 == 0 or d >= 15)),
              "two widths")
        data.extend([d, a, b, n] for (a, b), n in sorted(c.items()))
    if path:
        native(path, rows, data)
    return dict(through=LIMIT, palindromes=2**(LIMIT//2+1)-2,
                matches=sum(n for d, a, b, n in data),
                by_parent_exponents=data, small_positive_returns=rows,
                counts={str(d): number(d) for d in (6,14,15,32,64,100,200,1000)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--native", type=Path, help="built triple_pal executable")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write and not args.native:
        parser.error("--write requires direct palindrome enumeration via --native")
    report = verify(args.native)
    store(REPORT, report, args.write)
    print(report["matches"], "matches through", LIMIT, "bits")
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
        print("Checked the exact language, class counts and two-width criterion")


if __name__ == "__main__":
    main()
