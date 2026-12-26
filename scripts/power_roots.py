"""Index complete one-level ancestor sets in every power-of-two base >= 4."""
from __future__ import annotations

import argparse
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.powers import power_of_two_family  # noqa: E402
from scripts import proof_replay  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402
from scripts.root_images import multiplicities, value  # noqa: E402

REPORT = ROOT/"results/power_roots.json"
LEAN = ROOT/"results/power_roots_lean.json"
MODULES = (*proof_replay.replay.MODULES[:5], "MiddleDigits", "ImagePairs", "PowerBases",
           "PowerRoots", "RootStrips", "RootCount")
KEYS = ["RootCount.every", "PowerRoots.root", "PowerRoots.forced", "PowerRoots.depth",
        "RootStrips.joins", "RootStrips.safe", "RootCount.matched", "RootCount.total",
        "RootCount.orientation", "RootCount.all"]


def profile(b, digits):
    check(b >= 4 and b & (b-1) == 0, "base must be a power of two at least 4")
    check(digits >= 23, "need at least 23 digits")
    k, even = divmod(digits-23, 2)
    h = b//2
    pairs = [1, 0, 2*b-2, 2*b-2, h-1, 0, b, 3*h-1, h-1, h-1]
    pairs += [b-1]*k+[2*b-2]+[2*b-3]*even
    count = (1+even)*(b-1)*h**4*b**k
    check(prod(multiplicities(b, pairs)) == count, "split count")
    return pairs, (() if even else (b-2,)), count


def digits_at(b, digits, index):
    pairs, center, count = profile(b, digits)
    check(0 <= index < count, "predecessor index out of range")
    left, right = [], []
    for i, m in reversed(list(enumerate(multiplicities(b, pairs)))):
        index, t = divmod(index, m)
        a = max(int(i == 0), pairs[i]+1-b)+t
        left.append(a)
        right.append(pairs[i]-a)
    return tuple(reversed(left))+center+tuple(right)


def recover(b, word, width):
    """Recover opposite sums for a proposed input width or reject it."""
    growth = len(word)-width
    if width < 2 or growth not in (0, 1) or (growth and word[0] != 1):
        return None
    sums, h, c = [], growth, 0
    for j in range(width//2):
        high = word[growth+j]+b*h
        low = word[-1-j]-c
        q = high-(high-low) % b
        if not int(j == 0) <= q <= 2*b-2 or high-q > 1:
            return None
        h, c = high-q, (q+c)//b
        sums.append(q)
    if width%2:
        mid = word[growth+width//2]+b*h-c
        if mid%2 or not 0 <= mid <= 2*b-2:
            return None
        return sums, (mid//2,)
    return (sums, ()) if h == c else None


def verify(b, digits, index):
    pairs, center, count = profile(b, digits)
    start = w = digits_at(b, digits, index)
    first = step(b, start)
    check(len(first) == digits and recover(b, first, digits) == (pairs, center), "sum profile")
    check(recover(b, first, digits-1) is None, "another input width")
    check(all(recover(b, start, d) is None for d in (digits, digits-1)), "incoming edge")
    m = b.bit_length()-1
    k, even = divmod(digits-23, 2)
    for j in range(m+1):
        check(w != w[::-1], "unexpected palindrome")
        if j:
            t = 2**j
            band = [a+c for a, c in zip(w[2:10], w[-3:-11:-1], strict=True)]
            check(band == [2*b-t-1]*2 + [b-1] + [t-1]*2 + [b-1]*3, "strip identity")
        prev, w = w, step(b, w)
        check(value(b, w) == value(b, prev)+value(b, reversed(prev)), "integer check")
    baseline = power_of_two_family(b, k+9+even)[0 if even else m+1][::-1]
    check(w == baseline, "family join")
    return dict(base=b, digits=digits, rank=index, proper_ancestors=count,
                start=list(start), target=list(first), steps_to_family=m+1)


def report():
    samples = []
    total = 0
    for m in range(2, 17):
        b = 2**m
        for digits in (23, 24, 25, 26, 43, 80):
            count = profile(b, digits)[-1]
            for i in (0, count//2, count-1):
                row = verify(b, digits, i)
                total += 1
                if not i and m in (2, 3, 4, 5, 10, 16) and digits in (23, 24):
                    samples.append(row)
    return dict(inputs_checked=total, samples=samples)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--base", type=int)
    ap.add_argument("--digits", type=int)
    ap.add_argument("--index", type=int)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    args = ap.parse_args()
    if any(x is not None for x in (args.base, args.digits, args.index)):
        if args.base is None or args.digits is None or args.lean or args.write:
            ap.error("select a start with --base and --digits, separately from proof replay")
        try:
            row = verify(args.base, args.digits, args.index or 0)
            for key, field in row.items():
                print(key, *field) if isinstance(field, list) else print(key, field)
        except ValueError as ex:
            ap.error(str(ex))
        return
    data = report()
    store(REPORT, data, args.write)
    print("Verified", data["inputs_checked"], "starts", flush=True)
    if args.lean:
        with TemporaryDirectory() as folder:
            result = proof_replay.verify(args.keep or Path(folder), MODULES, KEYS)
        store(LEAN, result, args.write)
        print("Checked", result["declarations_checked"], "declarations in both kernels")


if __name__ == "__main__":
    main()
