#!/usr/bin/env python3
"""Evaluate an arbitrary ternary Lychrel code, including at large times."""
import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lychrelf.ternary import orbit_key, phase  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("code", nargs="?", default="", help="a string over 012")
    parser.add_argument("--step", type=int, default=0, help="number of additions")
    parser.add_argument("--k", type=int, default=0, help="initial padding")
    parser.add_argument("--decimal", action="store_true", help="also print in decimal")
    args = parser.parse_args()
    try:
        word = phase(args.code, args.k, args.step)
        key = orbit_key(args.code, args.k)
        decimal = str(int(word, 3)) if args.decimal else None
    except ValueError as exc:
        parser.error(str(exc))
    print("orbit", key, "step", args.step, "trits", len(word))
    print(word)
    if decimal is not None:
        print(decimal)


if __name__ == "__main__":
    main()
