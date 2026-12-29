"""A sharp window for reading the first sum inside a neutral decimal cut."""
from __future__ import annotations

import argparse
from functools import cache
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_laps as laps, decimal_reset as reset, decimal_signal as signal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_seventeen.json"
LEAN = ROOT/"results/decimal_seventeen_lean.json"
MODULES = reset.MODULES[:-1]+(
    "ReadMasks", "StripPadded", "ReadLeading", "ReadBans", "ReadSearch", "ReadLocal", "ReadSound",
    "ReadAfter", "ReadCases", "ReadWitness", "ReadFinal",
)
KEYS = tuple("DecimalSeventeen."+name for name in (
    "seventeen_all", "seventeen", "sixteen", "leading_test", "avoid_of", "detected", "motion",
    "along", "across", "onSide", "jump_less", "stay_less", "root_gain", "root_flat",
    "legal", "first_ban", "second_ban", "two_high", "blockGood", "gainGood",
    "twins_ok", "total",
)) + (
    "Middle.full_high", "DecimalStrip.full_cell", "DecimalStrip.full_move",
    "DecimalStrip.full_track", "DecimalStrip.past_cut", "DecimalSignal.within",
    "DecimalSignal.full_warning", "DecimalSignal.nine_inside", "DecimalReset.full_force",
)
WITNESS = ("131259999991749993799999999529909143099999995999969909953704069072991"
           "599999909199999999960696922713899499999270084000000908000000000393030"
           "772861005000000000000470090856900000004000030090046295930009760009398"
           "7200000")


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


@cache
def right(sums, gate):
    return frozenset(y for q in sums for y, _ in laps.choices(gate)[q])


@cache
def moves(q, sums, g):
    d, c = 10**g, int(q < 9)
    return [(y, w) for y, gate in laps.choices((d, d*c-1, c))[q]
            if y != 9 and (w := right(sums, gate))]


@cache
def leading(sums, g):
    # For the outermost pair the leading output digit must be positive.
    m = laps.choices((10**g, 0, 0))
    return frozenset(y for q in sums for y, _ in m[q] if y > q % 10)


def lead_two(growth):
    """Straight application of the two cell equations with the root gate."""
    possible = {(q, r) for q in range(1, 19) for r in range(19)}
    for g in growth:
        m = laps.choices((10**int(g), 0, 0))
        possible = {(x, y) for q, r in possible for x, gate in m[q] if x > q % 10
                    for y, _ in laps.choices(gate)[r]}
    return possible


def relaxed(limit=17):
    """Require just one outer column until the last reading.

    At an ambiguous cut keep two copies with independently chosen inner
    sums. A label at the last time needs no move in either copy.
    """
    full = frozenset(range(19))
    start = full-{0}
    states = {(p, q, full, full, start, "", "") for p in full for q in full
              if p < q and (q < 9 or p > 9)}
    sizes = []
    for i in range(limit):
        histories, nxt = set(), set()
        for p, q, r, s, base, growth, carry in states:
            c = carry+str(int(p < 9))
            for g in (0, 1):
                v = leading(base, g)
                if not v:
                    continue
                word = growth+str(g)
                histories.add((word, c))
                if i+1 == limit:
                    continue
                for x, a in moves(p, r, g):
                    for y, b in moves(q, s, g):
                        if (x < 9) == (y < 9):
                            check(x < y, "lost strict order")
                            nxt.add((x, y, a, b, v, word, c))
        sizes.append(len(histories))
        states = nxt
    return sizes, histories


def example(seed, left, right):
    x, rows = seed, []
    for _ in range(16):
        y = signal.advance(x)
        d = 10**(len(y)-len(x))
        a, c = signal.gate(x, y, d, left)
        check(a == d*c-1 and signal.gate(x, y, d, right) == (a, c), "witness gates")
        u, v = (int(x[j])+int(x[-1-j]) for j in (left, right))
        check(u != 9 and v != 9 and u < v, "early nine or equality")
        rows.append([int(d == 10), c, u, v])
        x = y
    digits = [int(x[j])+int(x[-1-j]) for j in (left, right)]
    return dict(start=seed, cuts=[left, right], rows=rows, final=digits)


def evaluate():
    sample = example(WITNESS, 44, 88)
    check(len(WITNESS) == 214 and sample["rows"][0][2:] == [5, 6] and
          sample["final"] == [2, 17], "witness sums")
    sizes, h = relaxed()
    banned = ("1010111", "110001011")
    check(all(not lead_two(t) for t in banned), "forbidden outer word")
    check(len(h) == 26, "word count")
    for g, c in h:
        check(any(t in g for t in banned), "unexpected growth")
        check(not lead_two(g), "outer word survived")
        check((g, c.translate(str.maketrans("01", "10"))) in h, "missing complement")
    words = [[g, c] for g, c in sorted(h) if c[0] == "1"]
    return dict(witness=sample, counts=sizes, before_two_outer_columns=words,
                forbidden=list(banned), remaining=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    store(REPORT, evaluate(), args.write)
    print("Verified the 16-step ambiguity and its exclusion at 17.", flush=True)
    if args.lean:
        with TemporaryDirectory() as work:
            replay(args.write, Path(work))


if __name__ == "__main__":
    main()
