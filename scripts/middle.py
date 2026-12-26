"""Recheck centre splits and the first possible palindrome of a maximal repdigit."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

MODULES = (*replay.MODULES[:5], "PowerBases", "PowerAncestors", "PowerCount", "EvenEntrance",
           "PositiveSteps", "Repdigits", "MiddleDigits", "MiddleFlat", "MiddleGrowth",
           "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
           "MaximumSplit", "MaximumCross", "MaximumDelay", "Nines", "MaximumShort", "MaximumTriple",
           "CoefficientDigits", "CoefficientPairs", "CoefficientOdd", "MaximumOdd", "Maximal")

KEYS = ["Middle."+s for s in ("width_bound", "time_bound", "interrupt", "power", "recurring")]
KEYS += ["Maximum."+s for s in (
    "first_split", "formula", "below", "no_early", "growth", "delay", "eight_sharp",
    "crossing", "plus_residue", "no_even", "even_length", "boost", "two_maximal",
    "triple_iff", "log_delay")]
KEYS += ["Nines."+s for s in ("early", "later", "delay", "sharp", "first")]
KEYS += ["Maximum."+s for s in ("Aux.extremes", "Aux.after_one", "odd_iff", "odd_length")]


def reverse_width(b, x):
    v = length = 0
    while x:
        x, digit = divmod(x, b)
        v = b*v + digit
        length += 1
    return v, length


def core(b, x, width):
    """Read just the central two or three digits, preserving their zeroes."""
    x //= b**(width//2-1)
    return tuple((x//b**i) % b for i in range(2+width % 2))


def coeff(b, u):
    reverse, length = reverse_width(b, u)
    return u+b**length-reverse


def sample(b, d):
    n = b**d-1
    limit = b**(2*d) - 1
    x, u = n, 0
    split = hit = transfer = None
    t = 0
    while x <= limit:
        rev, length = reverse_width(b, x)
        if split is None:
            digits = core(b, x, length)
            if len(set(digits)) > 1:
                split = (t, length)
            else:
                check(digits[0] == b-1, "unexpected central digit")
        if t and x == rev:
            hit = t if hit is None else hit
            check(b < 4 or x == limit, "early positive palindrome")
        if x == limit:
            transfer = t
            check(d % 2 == 1, "doubling to an even exponent")
            check(b % 2 == 0, "doubling in an odd base")
            break
        r, m = reverse_width(b, u)
        check(x == (u+1)*n and length == m+d, "factor or length")
        check(rev == (b**m-r)*n, "reversal identity")
        check(t < 2 or (u+1) % (b+1) == 0, "plus residue")
        check(not t or (u-1) % (b-1) == 0, "minus residue")
        check((x+rev == limit) == (m == d and r == u), "crossing criterion")
        t += 1
        x += rev
        u = coeff(b, u)
    check(split and split[1] == 2*d-1, "first central split")
    if d == 3:
        check(bool(transfer) == (b & (b-1) == 0), "three-to-six classification")
    if d == 2 and b >= 4:
        while not hit and t <= b.bit_length()+2:
            rev = reverse_width(b, x)[0]
            if rev == x:
                hit = t
                break
            x += rev
            t += 1
        check(hit == b.bit_length()+2, "two maximal digits")
    return dict(base=b, digits=d, split_step=split[0], split_width=split[1],
                doubled_word_step=transfer)


def nines(d):
    n = 10**d-1
    for t in range(1, 2*d+11):
        n += int(str(n)[::-1])
        if str(n) == str(n)[::-1]:
            check(t == 2*d+10, "decimal lower bound")
            return t, n
    return None


def report():
    cases = [(b, d) for b in range(2, 65) for d in (2, 3, 4, 5, 8, 9, 16, 17)]
    values = [sample(b, d) for b, d in cases]
    u = 0
    for _ in range(98):
        u = coeff(10, u)
    check(u == 88978220815932788127045936811376048097722011, "coefficient 98")
    equality = [(d, *w) for d in range(3, 44) if (w := nines(d))]
    check(equality == [(3, 16, 8939779398)], "sharpness")
    return dict(sources={name: replay.digest(ROOT/"formal"/(name+".lean")) for name in MODULES},
                checked=len(values), displayed=[x for x in values if x["base"] in (4, 7, 8, 10)],
                decimal=dict(coefficient_98=str(u), widths_checked=[3, 43],
                             first_equalities=equality))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="compile and check both kernels")
    parser.add_argument("--keep", type=Path, help="directory for exports")
    parser.add_argument("--write", action="store_true", help="regenerate reports")
    args = parser.parse_args()
    if args.keep and not args.lean:
        parser.error("--keep requires --lean")
    data = report()
    store(ROOT/"results/middle.json", data, args.write)
    print("Checked", data["checked"], "maximal repdigits and the decimal cases", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(args.keep or Path(tmp), MODULES, KEYS)
        store(ROOT/"results/middle_lean.json", proof, args.write)
        print("Checked", proof["declarations_checked"], "declarations in both kernels")


if __name__ == "__main__":
    main()
