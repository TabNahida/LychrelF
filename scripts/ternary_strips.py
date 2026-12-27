"""Generate every ternary pair at maximal overlap with one period equal to two."""

import argparse
from itertools import combinations, product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, strip_limits as limits, strip_periods as strips  # noqa: E402
from scripts import strip_alternating as alternating  # noqa: E402
from scripts.strip_shapes import flip  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = (*alternating.MODULES, "AltWalks", "AltCodes", "AltSpelling", "AltRecords", "AltTernary",
           "AltBlocks", "AltExplicit")
KEYS = ["Ribbon.Farey.Alt."+name for name in (
    "explicitList", "Row.inside", "allCounts", "ternaryCount", "firstDigit", "membership", "quotient", "pathCycle",
    "eightStep", "explicit", "backToColumns", "startsSpec", "pathReduce", "encode", "recover"
)] + ["Ribbon.Farey.AltCount.exactWide", "Ribbon.Farey.integerRule"]
LEAN = ROOT/"results/ternary_strips_lean.json"
REPORT = ROOT/"results/ternary_strips.json"

# Low pair, eight-letter block, suffix, initial carry code 2c+d.
ROWS = (
    ((1, 2), "02202211", "022", 2),
    ((1, 2), "02211022", "02211", 3),
    ((0, 1), "01120020", "0112002", 0),
    ((0, 1), "00112002", "001120020", 1),
    ((1, 2), "22110220", "221102201", 1),
    ((1, 2), "11022022", "110220221", 3),
)


def patterns(v):
    check(v >= 3 and v % 2 == 1, "need odd v >= 3")
    for x, block, suffix, p in ROWS:
        k, rem = divmod(v-len(suffix), 8)
        if rem == 0:
            row = x, tuple(map(int, block*k+suffix)), divmod(p, 2)
            yield row
            yield flip(3, *row)


def all_paths(v):
    """Enumerate simultaneously two copies and a third prefix using the original carries."""
    r = 1 if v % 8 == 1 else 3
    for x, z in combinations(range(3), 2):
        for p, q, h in product(range(4), repeat=3):
            stack = [(p, q, h, ())]
            while stack:
                a, b, c, w = stack.pop()
                i = len(w)
                if i == v:
                    if a == q and b == h:
                        yield (x, z), w, divmod(p, 2)
                    continue
                u, t = (z, x) if i % 2 else (x, z)
                e, f = alternating.edges(3, u, a), alternating.edges(3, t, b)
                g = alternating.edges(3, u, c) if i < r else None
                for y in e.keys() & f.keys():
                    if g is None or y in g:
                        stack.append((e[y], f[y], 0 if g is None else g[y], w+(y,)))


def verify(v, exhaustive):
    m = limits.limit(3, 2, v)
    rows = list(patterns(v))
    check(len(rows) == len({(x, y[0]) for x, y, _ in rows}) == (6 if v % 8 == 1 else 2),
          "duplicated label or wrong size")
    if exhaustive:
        check(sorted(rows[::2]) == sorted(all_paths(v)), "incomplete list")
    for x, y, h in rows:
        check(len(y) == v, "wrong high period")
        check([s for s in product(range(2), repeat=2) if strips.trace(3, x, y, s, m)] == [h],
              "ambiguous start")
        check(strips.trace(3, x, y, h, m+1) is None, "exceeds the maximum")
        strips.integer(3, x, y, h, m, cycle=False)
    return len(rows)


def report(data):
    rows = [r for r in data["rows"] if r[:2] == [3, 2]]
    check([tuple(r[:3]) for r in rows] == [r for r in limits.jobs() if r[:2] == (3, 2)],
          "unexpected census list")
    counts = {v: verify(v, exhaustive=v <= 41) for v in (*range(3, 42, 2), 99, 101, 103, 105,
                                                        995, 997, 999, 1001)}
    for _, _, v, m, n, _ in rows:
        check(n == counts[v] and m == limits.limit(3, 2, v), "census differs")
    examples = [strips.example(3, x, y, h, 19, cycle=False) for x, y, h in patterns(9)]
    return dict(native_jobs=len(rows), native_maximizers=sum(r[4] for r in rows),
                native_reach_v=sum(r[5] for r in rows), complete_lists_through=41,
                integers=sum(counts.values()), counts=sorted([v, n] for v, n in counts.items()),
                period_nine=examples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="recompute the independent native census")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = json.loads(limits.REPORT.read_text())
    if args.search:
        check(limits.census(ROOT/"build/native/strip_limits") == data["rows"], "census differs")
    result = report(data)
    store(REPORT, result, args.write)
    print("Verified", result["integers"], "integer witnesses", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
