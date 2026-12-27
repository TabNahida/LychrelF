"""Enumerate all sharp pairs for two coprime least periods of at least three."""

import argparse
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, strip_limits as limits, strip_periods as strips  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = (*limits.MODULES, "StripEnds", "StripEdge", "StripPatch", "StripPattern",
           "StripShape", "StripTrack", "StripBottom", "StripBands", "StripLabels", "StripList")
KEYS = ["Ribbon.Farey."+name for name in (
    "exactList", "Basis.all", "Basis.noDuplicates", "Basis.topAt", "Range.basis",
    "Range.bot", "Top.bottom", "Top.unique", "Top.opposite", "Top.translate",
    "Top.patch", "shortPatch", "doubleEdge", "both3bits", "excludeEnd", "integerRule")]
LEAN = ROOT/"results/strip_shapes_lean.json"
REPORT = ROOT/"results/strip_shapes.json"


def slots(b, u, v):
    check(b >= 3 and min(u, v) >= 3 and gcd(u, v) == 1, "need b >= 3, coprime u,v >= 3")
    return b-2 if b == 3 or u*v % 2 == 0 else b-3


def flip(b, x, y, start):
    return (tuple(b-1-i for i in x), tuple(b-1-i for i in y),
            tuple(1-i for i in start))


def basis(b, u, v):
    """Choose a pair on the lowest available band."""
    bottom = b-2-slots(b, u, v)
    if bottom:
        seed = limits.extremal(b, u, v)
    else:
        seed = limits.extremal(3, u, v)
        if min(seed[0]) == 1:
            seed = flip(3, *seed)
    x, y, _ = seed
    check(set(x) == set(y) == {bottom, bottom+1}, "wrong basis band")
    return seed


def patterns(b, u, v):
    """Words are in the direction read. The third item is the outer carry state."""
    x, y, h = basis(b, u, v)
    for j in range(slots(b, u, v)):
        a, z = tuple(k+j for k in x), tuple(k+j for k in y)
        yield a, z, h
        yield flip(b, a, z, h)


def verify(b, u, v, m, count):
    seen = set()
    check(m == limits.limit(b, u, v) and count == 2*slots(b, u, v), "native census")
    for x, y, h in patterns(b, u, v):
        check((x, y) not in seen, "duplicate sharp pair")
        seen.add((x, y))
        check(len(x) == u and len(y) == v, "wrong periods")
        ok = [s for s in product(range(2), repeat=2) if strips.trace(b, x, y, s, m)]
        check(ok == [h], "wrong or ambiguous boundary")
        check(strips.trace(b, x, y, h, m+1) is None, "past the ceiling")
        strips.integer(b, x, y, h, m, cycle=False)
    check(len(seen) == count, "missing sharp pair")


def report(data):
    rows = [r for r in data["rows"] if r[1] >= 3]
    check([tuple(r[:3]) for r in rows] == [r for r in limits.jobs() if r[1] >= 3],
          "unexpected parameter list")
    for b, u, v, m, count, _ in rows:
        verify(b, u, v, m, count)
        verify(b, v, u, m, count)
    examples = []
    for b, u, v in ((3, 3, 5), (10, 3, 4), (10, 3, 5)):
        words = [["".join(map(str, w)) for w in item] for item in patterns(b, u, v)]
        examples.append(dict(base=b, u=u, v=v, pairs=limits.limit(b, u, v),
                             low_high_state=words))
    return dict(jobs=len(rows), native_reach_v=sum(r[5] for r in rows),
                native_maximizers=sum(r[4] for r in rows),
                integers_both_orders=2*sum(r[4] for r in rows), examples=examples)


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
    print("Verified", result["integers_both_orders"], "integer witnesses", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
