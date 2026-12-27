"""Which binary widths admit Lychrel targets with parents of both widths?

Set intersection is independent of the paired carry graph. Lean proves the
complete statement on natural numbers, including arbitrary output widths.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, two_widths  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/binary_overlap.json"
LEAN = ROOT / "results/binary_overlap_lean.json"
MODULES = (*two_widths.MODULES, "PowerAncestors", "PowerCount", "EvenEntrance",
           "PositiveSteps", "PalEntrance", "BinaryOverlap", "BinaryFamilies")
KEYS = ["BinaryOverlap.small", "BinaryOverlap.travel", "BinaryOverlap.many",
        "BinaryOverlap.strictRange", "BinaryOverlap.uniqueStrict", "BinaryOverlap.positiveRange"]

# One short representative per width, steps to the family and index of
# A(index) in radix-shift.md. The 13-bit example has its own four-phase word.
CASES = (
    ("1010010001", 3, 3),
    ("101001110001", 11, 6),
    ("1010011011001", 3, None),
    ("10100011010001", 3, 5),
    ("101110001101101", 5, 6),
    ("1010010110110001", 7, 7),
    ("10100101100101001", 9, 8),
    ("101001111101001001", 7, 8),
    ("1010011111101001001", 5, 8),
)


def rev(x: int) -> int:
    return int(format(x, "b")[::-1], 2)


def images(width: int) -> dict[int, list[int]]:
    result = {}
    for x in range(1 << (width-1), 1 << width):
        result.setdefault(x + rev(x), []).append(x)
    return result


def route(word, steps, include_input=True):
    x = int(word, 2)
    for j in range(steps):
        r = rev(x)
        check((j == 0 and not include_input) or x != r, "palindrome before entrance")
        x += r
    return format(x, "b")


def audit_small():
    rows = []
    prior = images(1)
    accepted = {"101101": 1, "10111101": 1, "1010010001": 0, "1011111101": 1, "1010110101": 1}
    good = set()
    for d in range(2, 12):
        now = images(d)
        common = sorted(set(now).intersection(prior))
        check(common == sorted(int("".join(map(str, w)), 2)
                               for w in two_widths.words(2, d)), "binary overlap")
        for y in common:
            s = format(y, "b")
            row = dict(y=s, long=len(now[y]), short=len(prior[y]), palindrome=y == rev(y))
            if s in accepted:
                check(row["palindrome"] == bool(accepted[s]), "convention")
                # The first two palindrome examples enter the radix-shift
                # family, as do the two ten-bit palindromes.
                target = route(s, 3, not accepted[s])
                if accepted[s]:
                    zeros = len(target)-len(target.rstrip("0"))
                    ones = len(target)-zeros-4
                    check(target == "10"+"1"*ones+"01"+"0"*zeros and
                          ones >= zeros-1 and zeros >= 2, "failed to reach A or V")
                row.update(after_three=target, positive_step_avoidance=True)
                good.add(s)
            else:
                x = y
                for j in range(1, 11):
                    x += rev(x)
                    if x == rev(x):
                        row.update(first_positive_palindrome=j)
                        break
                check(x == rev(x), "missing palindrome")
            rows.append(row)
        prior = now
    check(good == set(accepted), "missing short witness")
    return rows


def entrance(s, t, index):
    finish = route(s, t)
    if index is None:
        check(finish == "1010100010110100", "13-bit gate")
        # The four legal rows are certified as polynomial identities in Lean.
        for k in range(6):
            check(route("10"+"1"*k+finish[2:-2]+"0"*k+"00", 4)
                  == "10"+"1"*(k+1)+finish[2:-2]+"0"*(k+1)+"00", "gate return")
    else:
        check(finish == "10"+"1"*(index+1)+"01"+"0"*(index+2), "A entrance")
    return finish


def sample(s):
    """Two actual parents for the length-20-and-up family."""
    k = len(s)-20
    check(k >= 0 and s == "10100"+"1"*(k+7)+"01001001", "large target")
    for r, (a, c, count) in enumerate((("1001210", k+6, 4), ("1212110", k+5, 8))):
        # Split off the forced core of ones. The outside split must lead with one.
        raw = [("", "")]
        for i, q in enumerate(map(int, a)):
            raw = [(u+str(j), str(q-j)+v) for u, v in raw
                   for j in (0, 1) if (i or j) and 0 <= q-j <= 1]
        words = [u+"1"*c+v for u, v in raw]
        check(len(words) == len(set(words)) == count, "parent multiplicity")
        check(all(len(w) == len(s)-r and w != w[::-1] and route(w, 1) == s for w in words),
              "large parent")
    check(route(s, 5) == "10"+"1"*(k+10)+"01"+"0"*10, "V(8,k)")


def verify():
    small = audit_small()
    witnesses = []
    for s, steps, index in CASES:
        d = len(s)
        check(tuple(map(int, s)) in two_widths.words(2, d), "missing either parent")
        witnesses.append(dict(width=d, y=s, steps=steps, arrival=entrance(s, steps, index)))
    check([row["width"] for row in witnesses] == [10, *range(12, 20)], "coverage")
    for k in (0, 1, 2, 3, 31, 128, 1024):
        sample("10100"+"1"*(k+7)+"01001001")
    return dict(short_overlaps=small, strict_witnesses=witnesses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    store(REPORT, verify(), args.write)
    print("Checked all binary overlaps below 12 bits and the entrance witnesses")
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
        print("Both kernels verified the two complete width classifications")


if __name__ == "__main__":
    main()
