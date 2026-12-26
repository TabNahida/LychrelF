"""Replay the coprime overlap theorem and its elementary controls."""
from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402

SOURCE = ROOT / "formal/Overlap.lean"
LEAN = ROOT / "results/overlap_lean.json"
KEYS = ["Overlap."+name for name in (
    "movingAxis", "outsideFromOne", "allAxes", "makeCentered", "binary", "ternaryViews",
    "largeBase", "binaryForbidden", "equalMean", "regularCross", "thirdColor")]
BAD = ("0010", "1101", "000111", "111000", "0001100", "1110011")


def centered_images(b, width):
    """Direct addition on a whole reflected segment, with both initial carries.

    The raw sums are paired. At an odd center the sum need not be
    even because this segment can be centered on a translated axis.
    """
    images = set()
    for half in product(range(2*b-1), repeat=(width+1)//2):
        sums = half + half[:width//2][::-1]
        part = sum(q*b**i for i, q in enumerate(sums))
        for c in (0, 1):
            images.add((part+c) % (b**width))
    return images


def flat(word):
    """All reflection axes on a cyclic word."""
    n = len(word)
    return [j for j in range(n) if len({x + word[j-i] for i, x in enumerate(word)}) == 1]


def sample(k):
    """Split a known triple into two words without the coprimality assumption."""
    row = (ROOT / "results/triple197.txt").read_text().splitlines()[0]
    seed = tuple(map(int, row.split(",")))
    block = (3, 134, 3)
    return seed[:258] + block*k + (block*2)*k + seed[258:]


def controls():
    for n in (4, 6, 7):
        images = centered_images(2, n)
        for word in BAD:
            if len(word) == n:
                check(int(word[::-1], 2) not in images, "binary centered segment")
    for k in range(1, 9):
        for j in range(1, 9):
            word = (0,)+(1,)*(2*k-1)+(2,)+(1,)*(2*j-1)
            check(2*k in flat(word), "ternary reflection")
    check(not flat((3, 134, 3)), "noncoprime example")
    for k in (0, 1, 9):
        x = sample(k)
        for _ in range(18):
            check(x != x[::-1], "base 197 palindrome")
            x = step(197, x)
        check(x == sample(k+1), "noncoprime return")


def validate(folder):
    return dict(source_sha256=replay.digest(SOURCE),
                proof=proof_replay.verify(folder, ["Overlap"], KEYS))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--keep", type=Path)
    args = ap.parse_args()
    if (args.keep or args.write) and not args.lean:
        ap.error("--keep and --write require --lean")
    controls()
    if args.lean:
        with TemporaryDirectory() as tmp:
            record = validate(args.keep or Path(tmp))
            store(LEAN, record, args.write)
            print("Checked", len(KEYS), "theorems with both kernels")
    print("Checked the binary, ternary and noncoprime examples")


if __name__ == "__main__":
    main()
