#!/usr/bin/env python3
"""Index disjoint families of ordinary reverse-and-add orbits by added digit pairs."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.orbit_blocks import family, lift, path_labels  # noqa: E402
from scripts.native import executable  # noqa: E402

# Allowed strip periods, fastest-growing first. The ternary 20-step
# graph is the explicit subgraph constructed by joining two balls.
PERIODS = {3: (20, 10), 6: (8, 4), 9: (10, 5), 11: (12, 6)}


def query(b, length=None):
    f = family(b)
    choices = PERIODS.get(b, (f.period,))
    if length is None:
        length = choices[0]
    if length not in choices:
        raise ValueError(f"available strip periods for base {b} are {choices}")
    if f.power and b > 4:
        return query(4)
    bits, carries = f.schedule(length)
    radius = 57 if (b, length) == (3, 20) else 0
    return f"{b} {bits} {carries} {radius}"


def cut(row):
    data = list(map(int, row.split()))
    if len(data) < 3 or len(data) % 2 == 0:
        raise ValueError("bad cut row")
    return data[0], tuple(zip(data[1::2], data[2::2]))


def select(exe, b, pairs, index=None, *, length=None, all_paths=False):
    if type(pairs) is not int or pairs < 0:
        raise ValueError("pair count must be nonnegative")
    if index is not None and (type(index) is not int or index < 0):
        raise ValueError("index must be nonnegative")
    f = family(b)
    prefix = 0 if all_paths else f.growth
    job = f"U {query(b, length)} {pairs} {prefix} {-1 if index is None else index}\n"
    proc = subprocess.run([exe], input=job, text=True, capture_output=True)
    if proc.returncode:
        raise ValueError(proc.stderr.strip() or "native search failed")
    header, *records = proc.stdout.splitlines()
    tag, n = header.split()
    if tag != "N" or len(records) != (0 if index is None else pairs+1):
        raise ValueError("truncated path")
    if index is None:
        return int(n), (), ()
    ids, cuts = zip(*(cut(s) for s in records))
    if f.power and b > 4:
        cuts = tuple(lift(v, b.bit_length()-1) for v in cuts)
    if (index >= int(n) or ids[0] or ids[-1]
            or prefix and pairs >= prefix and not any(ids[:prefix+1])):
        raise ValueError("invalid orbit index or prefix")
    return int(n), ids, path_labels(f, cuts)


def display(b, digits):
    if b <= 16:
        return "".join("0123456789ABCDEF"[d] for d in digits)
    return " ".join(map(str, digits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int, help="3, 6, 9, 11 or a power of two")
    parser.add_argument("pairs", type=int, help="extra opposite pairs at time zero")
    parser.add_argument("index", nargs="?", type=int, help="zero-based index (default 0)")
    parser.add_argument("--count", action="store_true", help="print only the count")
    parser.add_argument("--all-paths", action="store_true", help="include nonminimal prefixes")
    parser.add_argument("--period", type=int, help="strip period, independent of the core")
    parser.add_argument("--step", type=int, default=0, help="time at which to print the word")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    try:
        f = family(args.base)
        if args.count and args.index is not None:
            raise ValueError("omit the index with --count")
        rank = None if args.count else (args.index or 0)
        with executable("paired_orbits", bin_dir=args.bin_dir, gmp=True) as exe:
            n, ids, labels = select(exe, f.b, args.pairs, rank, length=args.period,
                                    all_paths=args.all_paths)
        if args.count:
            print(n)
        else:
            word = f.phase(labels, args.step)
            print(display(f.b, word))
            print("index", rank, "of", n, "path", *ids)
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
