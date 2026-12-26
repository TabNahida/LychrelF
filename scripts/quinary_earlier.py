"""A 1,592-digit quinary start and every ancestor of its first image."""
from __future__ import annotations

import argparse
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, quinary_fibers as fibers, quinary_short as short  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402

DIGITS = ROOT/"results/quinary_earlier.txt"
REPORT = ROOT/"results/quinary_earlier.json"
LEAN = ROOT/"results/quinary_earlier_lean.json"
WIDTH, STEPS = 1592, 66
COUNT = 2**573 * 3**183 * 5**147
KEYS = ["QuinaryEarlier.certified", "QuinaryEarlier.allWidths", "QuinaryEarlier.periodic",
        "QuinaryEarlier.first", "QuinaryEarlyFiber.exact", "QuinaryEarlyFiber.lower",
        "QuinaryEarlyRoots.roots", "QuinaryEarlyRoots.bounds", "QuinaryEarlyRoots.sourceWidth",
        "QuinaryEarlyRoots.depth", "QuinaryEarlyRoots.odd"]
MODULES = (*short.q.paired.replay.MODULES, "RunInvariant", "RunMarker", "Quinary", "PowerBases",
           "PowerAncestors", "PowerCount", "EvenEntrance", "PositiveSteps", "PalEntrance",
           "MiddleDigits", "WidthRay", "QuinaryShort", "QuinaryTimes", "ImagePairs", "OrbitResidue",
           "QuinaryEarlier", "QuinaryEarlyTimes", "QuinaryEarlyFiber", "QuinaryEarlyRoots")


def advance(x, t):
    for _ in range(t):
        x = step(5, x)
    return x


def shared():
    return advance(tuple(map(int, short.DIGITS.read_text().strip())), 30)


def search(folder):
    found = short.search(folder, goal=shared(), phase=(30-short.STEPS) % 22, cut=609,
                         release=2, limit=36600, depth=38)
    first = step(5, tuple(map(int, found)))
    return short.text(fibers.unrank(*fibers.inverse(first, WIDTH), 0))


def verify(seed):
    record = short.verify(seed, WIDTH, STEPS)
    x = tuple(map(int, seed))
    check(advance(x, 38) == shared(), "changed join")
    y = step(5, x)
    sums, center = fibers.inverse(y, WIDTH)
    check(not center and x == fibers.unrank(sums, center, 0), "not the first split")
    m = int(short.text(y), 5)
    check(8*5**1590 <= m < 5**1592 and m % 4 == 2 and m % 5 == 1, "boundary data")
    sizes = fibers.sizes(sums)
    odd = sum(q % 2 for q in sums)
    check(odd > 0 and prod(sizes) == COUNT, "different fiber")
    for i in (COUNT//2, COUNT-1):
        word = fibers.unrank(sums, center, i)
        check(word != word[::-1] and step(5, word) == y, "wrong inverse")
    record.update(join=[38, 30], first_image=dict(mod4=m % 4, mod5=m % 5, odd_sums=odd,
                  sizes=[sizes.count(i) for i in range(1, 6)], ancestors=COUNT, depth=1))
    return record, sums


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--index", type=int, help="zero-based rank among all proper ancestors")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    args = ap.parse_args()
    seed = search(args.bin_dir) if args.search else DIGITS.read_text().strip()
    record, sums = verify(seed)
    if args.index is not None:
        if not 0 <= args.index < COUNT:
            ap.error("index outside the first inverse image")
        print(short.text(fibers.unrank(sums, (), args.index)))
        return
    files = {DIGITS: seed+"\n", ROOT/"formal/QuinaryEarlier.lean":
             short.source(seed, record, "QuinaryEarlier", "quinary_earlier"),
             ROOT/"formal/QuinaryEarlyFiber.lean": fibers.source(
                 sums, namespace="QuinaryEarlyFiber", driver="quinary_earlier",
                 start="QuinaryEarlier", width=WIDTH, center=(), factors="2^573 * 3^183 * 5^147",
                 lower="356*10^360", bits=1205)}
    for path, data in files.items():
        if args.write:
            path.write_text(data)
        check(path.read_text() == data, "changed "+path.name)
    store(REPORT, record, args.write)
    print("Checked", WIDTH, "digits,", STEPS, "steps and", len(sums), "pairs", flush=True)
    if args.lean:
        with TemporaryDirectory() as folder:
            report = proof_replay.verify(args.keep or Path(folder), MODULES, KEYS)
        store(LEAN, report, args.write)
        print("Checked", report["declarations_checked"], "declarations in both kernels")


if __name__ == "__main__":
    main()
