"""Replay the four-pair growth bound and exact tight-gap obstruction."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import proof_replay, verify_growth_means as means  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ROOT = proof_replay.ROOT
MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGap", "FourLanes", "FourPrefix",
           "FourTail", "FourCount", "FourDigits", "FourSharp", "FourPeak")
KEYS = ["FourPair."+s for s in (
    "all_positive", "Sharp.peak", "Sharp.three", "length_growth", "Board.step", "Walk4.finite", "Streak.short",
    "noSix", "Best.beforeLast", "Link.depart", "Link.mark", "Link.tight", "Lane.third", "Lane.outer", "Lane.early")]
LEAN = ROOT/"results/four_pairs_lean.json"
REPORT = ROOT/"results/four_pairs.json"


def step(b, state, carry):
    """Add two outer blocks directly, then pair each output digit with its mirror."""
    check(carry in (0, 1) and state and state[0] > 0, "column input")
    upper, lower = carry, 0
    hi, lo = [], []
    for s, q in zip(state, reversed(state)):
        check(0 <= s <= 2*b-2, "digit sum")
        lower, x = divmod(s+lower, b)
        upper, y = divmod(q+upper, b)
        lo.append(x)
        hi.append(y)
    hi.reverse()
    if upper:
        hi.insert(0, 1)
        hi.pop()
    return tuple(x+y for x, y in zip(hi, lo, strict=True)), upper


def follow(b, start, bits):
    state, growth = start, []
    for h in bits:
        state, g = step(b, state, int(h))
        growth.append(g)
    return state, growth


def five(width):
    """The last word chooses zero interior carry at every step."""
    check(width >= 6, "width")
    b, p = (1 << width)-3, 1 << (width-6)
    m = width-6
    words = ["1"*m+"001101", "0"*m+"010001", "0"*m+"000111", "1"*width, "0"*(width+1)]
    start = (1, b-1, 2*b-10, 22)
    expected = [(1, b-1, 2*b-10, b-1), (1, b-1, 2*b-8, b-1),
                (1, b-1, 2*b-9, b-7), (1, b-1, 112*p-20, 80*p-27)]
    state = start
    rows = []
    for i, word in enumerate(words):
        state, growth = follow(b, state, word)
        check(growth == [0]*(len(word)-1)+[1], "unexpected increase")
        if i < 4:
            check(state == expected[i], "wrong frame")
        else:
            check(state[0] == 7*(1 << (width-3))+3, "wrong final outer sum")
        rows.append({"incoming": word, "end": list(state)})
    # Drop pair four and supply exactly the high carries entering pair three.
    three = "0"*(width-4)+"1100"
    end, growth = follow(b, start[:3], three)
    check(end == start[:3] and growth == [0]*(width-1)+[1], "three-pair cycle")
    return dict(base=b, start=list(start), three=three, four=rows)


def census(native):
    cases = []
    for width in (6, 7):
        example = five(width)
        graph = means.replay(native/"growth_means", (example["base"], 3))
        check(graph["lower"]["mean"] == f"1/{width}", "graph minimum")
        cases.append(dict(witness=example, graph=graph))
        print("Three-pair minimum", example["base"], graph["lower"]["mean"], flush=True)
    return cases


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    for width in [*range(6, 130), 256, 512, 1024]:
        five(width)
    print("Verified 127 families of tight paths", flush=True)
    if args.search:
        store(REPORT, census(args.native), args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)


if __name__ == "__main__":
    main()
