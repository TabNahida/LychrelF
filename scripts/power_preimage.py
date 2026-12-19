#!/usr/bin/env python3
"""Generate one ordinary Lychrel seed by rank, using a power-of-two base."""
import argparse
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lychrelf.powers import power_of_two_family  # noqa: E402
from scripts.native import executable  # noqa: E402


def value(base, digits):
    n = 0
    for d in digits:
        n = n*base+d
    return n


def verify(base, pairs, even, digits):
    m = base.bit_length()-1
    phases = power_of_two_family(base, pairs+2+int(even))
    target = phases[0 if even else m+1][::-1]
    w = digits
    for _ in range(m+1):
        if w == w[::-1]:
            raise ArithmeticError("palindrome before the join")
        n = value(base, w)+value(base, reversed(w))
        buf = []
        while n:
            n, d = divmod(n, base)
            buf.append(d)
        w = tuple(reversed(buf))
    if w != target:
        raise ArithmeticError("missed the certified family")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int)
    parser.add_argument("pairs", type=int, help="number of variable mirrored pairs")
    parser.add_argument("index", type=int, nargs="?", default=0, help="zero-based")
    parser.add_argument("--even", action="store_true", help="use the even-length family")
    parser.add_argument("--count", action="store_true", help="only print the count")
    parser.add_argument("--bin-dir", type=Path, help="use an existing C++ build")
    args = parser.parse_args()
    index = "-" if args.count else args.index
    request = f"{args.base} {args.pairs} {int(args.even)} {index}\n"
    with executable("power_preimage", bin_dir=args.bin_dir, gmp=True) as exe:
        result = subprocess.run([exe], input=request, text=True, capture_output=True)
    if result.returncode:
        parser.error(result.stderr.strip() or "C++ selection failed")
    total, *digits = result.stdout.split()
    if args.count:
        print(total)
        return
    w = tuple(map(int, digits))
    if len(w) != 9+2*args.pairs+int(args.even) or not all(0 <= d < args.base for d in w):
        raise ArithmeticError("invalid selected digits")
    verify(args.base, args.pairs, args.even, w)
    print("Count", total)
    print("Digits", *w)
    print("Integer", value(args.base, w))
    print("Verified steps to family", args.base.bit_length())


if __name__ == "__main__":
    main()
