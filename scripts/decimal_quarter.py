"""Check the slow decimal growth bound and the low-surplus classifications."""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_deficit as deficit  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_quarter.json"
LEAN = ROOT/"results/decimal_quarter_lean.json"
ENGINE = ROOT/"build/native/decimal_quarter"
TABLE = ROOT/"formal/QuarterData.lean"
PRICE = (0, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1) + (0,)*8
MODULES = deficit.MODULES[:deficit.MODULES.index("DeficitVisit")+1] + (
    "QuarterCost", "QuarterData", "QuarterCheck", "QuarterTable", "QuarterFlow", "QuarterLimit",
    "QuarterPeriod", "QuarterWalk", "QuarterTiny", "QuarterExamples", "QuarterShape", "DecimalQuarter",
)
KEYS = tuple("DecimalRead.Quarter."+name for name in (
    "numbers", "balance", "lower", "sharp", "certificate", "atCut", "gap", "shapes",
    "exampleThree", "exampleTriple", "exampleFive", "exampleLeft", "exampleRight",
    "permanent", "limit_iff", "everyFour", "escape", "periodicFee", "count", "rotate",
    "periodGap", "surplus", "cycleShape", "noOne", "exactlyTwo", "exactlyZero",
))


def replay(folder, write):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def image(sums, upper):
    """Add separately along each end. The first new high digit can be a carry."""
    lo = []
    lower = 0
    for v in sums:
        lower, d = divmod(v+lower, 10)
        lo.append(d)
    hi = []
    for v in reversed(sums):
        upper, d = divmod(v+upper, 10)
        hi.append(d)
    if upper:
        hi.append(1)
    out = tuple(x+y for x, y in zip(lo, reversed(hi)))
    charge = 4*upper+PRICE[sums[0]]-1-PRICE[out[0]]
    check(0 < out[0] <= 18 and 0 <= charge <= 3, "charge range")
    return out, upper, charge


def side(graph):
    """First nine exact zero-cost images. Then ordinary reachability on (vertex, cost)."""
    heights = dict.fromkeys(graph, 0)
    layer = set(graph)
    for i in range(1, 10):
        layer = {v for w in layer for v, cost in graph[w] if not cost}
        heights.update(dict.fromkeys(layer, i))
    masks = dict.fromkeys(graph, 0)
    queue = deque((v, 0) for v in layer)
    for v in layer:
        masks[v] = 1
    while queue:
        w, i = queue.popleft()
        for v, cost in graph[w]:
            j = i+cost
            if j <= 5 and not masks[v] >> j & 1:
                masks[v] |= 1 << j
                queue.append((v, j))
    return heights, masks


def rows(packed):
    found = re.findall(r'^\s*\| (\d+) => bigHex% "([0-9a-f]{1805})"$', packed, re.M)
    check([int(i) for i, _ in found] == list(range(1, 19)), "missing data row")
    return [s for _, s in found]


def verify_rows(lines):
    states = list(product(range(1, 19), range(19), range(19)))
    back, forth = {s: [] for s in states}, {s: [] for s in states}
    for s in states:
        for high in range(2):
            v, _, u = image(s, high)
            forth[s].append((v, u))
            back[v].append((s, u))
    past, left = side(forth)
    future, right = side(back)
    allowed = defaultdict(set)
    for s in states:
        a, b, c = s
        k = 5*(360-19*b-c)
        value = int(lines[a-1][k:k+5], 16)
        check((value & 15, value >> 4 & 15, value >> 8 & 63, value >> 14) ==
              (past[s], future[s], left[s], right[s]), f"reachability at {s}")
        for i in range(6):
            for j in range(6-i):
                if left[s] >> i & 1 and right[s] >> j & 1:
                    allowed[i, j].add(a)
    check({i+j for i, j in allowed} == {0, 3, 5}, "gap")
    return dict(states=len(states), edges=2*len(states), quiet=9,
                possible=[[i, j, sorted(allowed[i, j])] for i, j in sorted(allowed)],
                table_sha256=sha256(("\n".join(lines)+"\n").encode()).hexdigest())


def examples():
    result = []
    for start, l, middle, r in (
        (10349, 9, "0", 9), (100474, 13, "3", 9), (10019949, 13, "1001001", 9),
        (1001874, 14, "23", 9),
        (10124, 9, "30001", 8), (10806592960, 8, "1001001001", 9),
    ):
        x, fees, growth = str(start), "", ""
        for _ in range(l+len(middle)+r):
            y = str(int(x)+int(x[::-1]))
            a, b = int(x[0])+int(x[-1]), int(y[0])+int(y[-1])
            growth += str(len(y)-len(x))
            fees += str(4*(len(y)-len(x))+PRICE[a]-PRICE[b]-1)
            x = y
        check(fees == "0"*l+middle+"0"*r, "decimal example")
        result.append(dict(start=str(start), end=x, growth=growth, charges=fees))
    return result


def periods(p, excess):
    """Independent finite screen. The two deeper sums are free to change on each turn."""
    circuits = []

    def walk(w, a, remaining):
        if len(w) == p:
            if a == w[0] and remaining == 0:
                circuits.append(w)
            return
        for (b,), _, cost in {image((a,), h) for h in range(2)}:
            if cost <= remaining and (w or cost):
                walk(w+(a,), b, remaining-cost)

    for a in range(1, 19):
        walk((), a, excess)

    def can_follow(w, depth, horizon):
        live = {(w[0],)+s for s in product(range(19), repeat=depth-1)}
        for i in range(1, horizon+1):
            following = set()
            for s in live:
                for h in range(2):
                    t, _, _ = image(s, h)
                    if t[0] == w[i % p]:
                        following.add(t)
            if not following:
                return False
            live = following
        return True

    keep = [w for w in circuits if can_follow(w, 2, max(9, p+5))]
    final = [w for w in keep if p not in {3, 6} or can_follow(w, 3, 9)]
    check(final == ([(17, 8)] if p == 2 else []), "unexpected small period")
    return [excess, p, len(circuits), len(keep), len(final)]


def compute(search=False):
    lines = rows(TABLE.read_text())
    if search:
        check(subprocess.check_output([ENGINE], text=True) == "\n".join(lines)+"\n",
              "native table differs")
    screen = [periods(p, k) for k in (1, 2) for p in range(4-k, 9*k+1, 4)]
    return dict(price=list(PRICE), certificate=verify_rows(lines), examples=examples(),
                screen_fields=["excess", "period", "closed", "two_pairs", "remaining"],
                screen=screen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="rebuild the table in C++")
    parser.add_argument("--lean", action="store_true", help="run both proof checkers")
    parser.add_argument("--write", action="store_true", help="rebuild, replay and save reports")
    args = parser.parse_args()
    data = compute(args.search or args.write)
    store(REPORT, data, args.write)
    if args.lean or args.write:
        with TemporaryDirectory() as tmp:
            replay(Path(tmp), args.write)
    print("Checked", data["certificate"]["edges"], "moves and", len(data["screen"]), "periods.")


if __name__ == "__main__":
    main()
