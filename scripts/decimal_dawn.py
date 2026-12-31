"""Growing decimal palindromes from the 29th addition onward."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache
import re
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_dawn_lean.json"
REPORT = ROOT / "results/decimal_dawn.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
    "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "GuardTime",
    "GuardFirst", "GuardCopy", "CopyColumns", "GaugeColumns", "HexLiteral", "GaugeGrowth",
    "GaugeWords", "MarkerHit", "DawnGate", "DawnTree", "DawnCheck", "DawnRank", "LookTen",
    "LookPal", "SpatialBase", "SpatialCarry", "SpatialBreak", "SpatialMove", "SpatialWall",
    "SpatialRun", "SpatialCompare", "SpatialClock", "DawnProfile", "DawnExamples",
    "RunCertificate", "DecimalDelay", "DawnFollow", "DawnFork", "DawnTriple", "DecimalDawn",
)
KEYS = tuple("DecimalRead.Back."+name for name in (
    "late", "late_ends", "late_record", "sharp", "at_bound", "first", "overlap", "real_all",
    "earlier", "targets", "passed", "future",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


RECORD = "10001010101010101001001010101010010"
STARTS = {28: 17090032000000000000020600002212919282335405694399069190,
          29: 120004000001270000000100001960749427770499997054962891}


def source(module):
    return (ROOT / "formal" / (module+".lean")).read_text()


def inverses():
    """Recover possible inputs from the output sum and the next low carry."""
    tables = []
    for tag in range(28):
        outer = tag >= 26
        j = (2, 6)[tag-26] if outer else tag
        growth = j >= 4
        d = 10 if growth else 1
        a, c = divmod(j-4*growth, 2)
        moves = [[] for _ in range(19)]
        for s in range(19):
            for lo in range(10):
                hi = s-lo
                if not int(outer) <= hi < 10:
                    continue
                for carry in range(2):
                    q = lo+10*carry-c
                    b = q+10*(a-1)-d*hi
                    if int(outer) <= q <= 18 and -1 <= b < d:
                        moves[s].append((q, 4*growth+2*(b+1)+carry))
        tables.append([sorted(hits) for hits in moves])
    rows = [int(s, 16) for s in re.findall(r"=> 0x([0-9a-f]+)", source("DawnGate"))]
    check(len(rows) == len(tables), "missing inverse table")
    for word, table in zip(rows, tables):
        for hits in table:
            check(len(hits) <= 2, "inverse branching")
            fields = sorted((u//32-1, u%32) for u in (word % 1024, word//1024 % 1024) if u)
            check(fields == hits, "Lean inverse moves")
            word >>= 20
        check(not word, "extra fields")
    return tables


def parents(x, width, moves):
    stack = [(26, 0), (27, 0)]
    for j in range(width):
        stack = [(k, y + (q << (5*j))) for tag, y in stack for q, k in moves[tag][x % 32]]
        x >>= 5
    return [y for _, y in stack]


def covered(x, width, rank, table):
    for size in range(1, width+1):
        y = x % (32**size)
        if table.get((size, y), rank) < rank:
            return True
    return False


def check_ranks(rows, heights):
    salts, words = [int(s, 16) for s in re.findall(r'bigHex% "([0-9a-f]+)"', source("DawnCheck"))]
    table = {(d, x): h for d, x, h in rows}
    check(len(rows) == len(table) == 963, "rank table")
    taken = set()
    for d, x, h in rows:
        check(0 < h <= 28 and 1 <= d <= 8 and 0 <= x < 32**d, "rank range")
        key = (d << 40)+x
        slot = (key % 12353+((salts >> (10*(key % 701))) % 1024)) % 1024
        check(slot not in taken, "hash collision")
        taken.add(slot)
        check((words >> (49*slot)) % (1 << 49) == 32*key+h, "Lean rank literal")
    check(all(not (words >> (49*i)) % (1 << 49) for i in set(range(1024))-taken), "padding")
    moves = inverses()
    for d, x, h in rows:
        check(all(covered(y, d, h, table) for y in parents(x, d, moves)), "rank induction")

    @cache
    def height(x):
        return max((1+height(y) for y in parents(x, 8, moves)), default=0)

    counts = Counter()
    for w in range(1, 256, 2):
        if w % 64 == 3:
            continue
        x = sum(11 << (5*j) for j in range(8) if (w >> j) & 1)
        check(covered(x, 8, 29, table), "missing forbidden prefix")
        check(height(x) == heights[w] < 28, "height disagreement")
        if w & 2:
            check(heights[w] <= 7, "second 11 with an incorrect six-column prefix")
        counts[height(x)] += 1
    check(len(heights) == 124 and counts[27] == 4, "boundary heights")
    return [[h, counts[h]] for h in sorted(counts)]


def evaluate(q, carry):
    hi, lo = [], []
    head = carry
    for s in reversed(q):
        head, v = divmod(s+head, 10)
        hi.append(v)
    if head:
        hi.append(1)
    hi.reverse()
    low = 0
    for s in q:
        low, v = divmod(s+low, 10)
        lo.append(v)
    return head, hi[:len(q)] != lo, [a+b for a, b in zip(hi, lo)]


def check_plans(plans, roots):
    check(len(plans) == 181 and roots == [(0, 167), (8, 180)], "plan count")
    statements = source("DawnFork")
    for i, (idx, left, right, t, *q) in enumerate(plans):
        check(i == idx and 0 <= t < 32, "plan order")
        children = []
        for bit, j in enumerate((left, right)):
            g, miss, out = evaluate(q, bit)
            check(g == int(RECORD[t+3]) and (miss or t >= 22), "bad plan")
            if j == -1:
                check(t == 31, "early stop")
                children.append("endPlan")
            else:
                check(0 <= j < i, "cyclic plan")
                _, _, _, u, *p = plans[j]
                check(u == t+1 and out[:len(p)] == p, "bad projection")
                children.append(f"sub{j}")
        prefix = ",".join(map(str, q))
        goal = f"sub{i} : Plan [{prefix}] {32-t} {int(RECORD[3+t:], 2)}"
        check((goal+" := branch "+" ".join(children)+" ") in statements, "Lean plan")
    for q, i in roots:
        check(plans[i][3:] == (0, 8, 16, 8, 0, 0, 0, q), "bad root")


def witness(start, step):
    check(start > 0, "positive input")
    hits, growth = [], ""
    x = start
    for i in range(step+35):
        s = str(x)
        if s == s[::-1]:
            hits.append(i)
        y = x+int(s[::-1])
        growth += str(int(len(str(y)) > len(s)))
        if i == step-1:
            entry = str(y)
            q = [int(a)+int(b) for a, b in zip(s, s[::-1])]
            check(q[0] == 11 and set(q) <= {0, 11}, "not a growing palindrome")
        x = y
    check(step in hits and growth[step-1] == "1", "bad landing")
    if step == 28:
        check(entry.startswith("11") and not entry.startswith("121000"), "wrong counterexample")
    if step == 29:
        check(entry.startswith("121000") and growth[28:63] == RECORD, "wrong record")
        check([i for i in hits if step <= i <= step+24] == [29, 30, 31], "gap")
    return dict(step=step, start=str(start), output=entry, through=step+34,
                visits=hits, growth=growth[:-1])


def verify(output):
    parts = defaultdict(list)
    for line in output.splitlines():
        key, *cols = line.split()
        parts[key].append(tuple(map(int, cols)))
    check(set(parts) == {"rank", "plan", "height", "root"}, "bad record types")
    heights = check_ranks(parts["rank"], dict(parts["height"]))
    check_plans(parts["plan"], parts["root"])
    cases = [witness(x, n) for n, x in STARTS.items()]
    for x in STARTS.values():
        check(f": Nat := {x}\n" in source("DawnExamples"), "Lean sample literal")
    check(cases[1]["visits"][0] == 29, "earlier visit")
    check([t for t in range(1, 35) if RECORD[t:] == RECORD[:-t]] == [33], "overlaps")
    return dict(ranks=len(parts["rank"]), forbidden_profiles_by_height=heights,
                forward_nodes=len(parts["plan"]), forced_record=RECORD, witnesses=cases)


def compute(engine, *args):
    return subprocess.run([engine.resolve(), *args], check=True, text=True, capture_output=True).stdout


def small_centres(output):
    from scripts.decimal_gauge import representatives

    rows = {}
    for d in (2, 3):
        for width in (2*d, 2*d+1):
            best = {}
            for start, count in representatives(width):
                x = start
                for step in range(1, 11):
                    s = str(x)
                    x += int(s[::-1])
                    out = str(x)
                    if step > 1 and len(out) > len(s) and out == out[::-1]:
                        a, b = best.get(step, (start, 0))
                        best[step] = (min(start, a), b+count)
            for step, pair in best.items():
                rows.setdefault((d, step), pair)
    expected = [(d, step, *rows.get((d, step), (0, 0))) for d in (2, 3)
                for step in range(2, 11)]
    check([tuple(map(int, row.split())) for row in output.splitlines()] == expected,
          "small cuts differ from the independent integer counts")
    return expected


def minima(engine):
    small_centres(compute(engine, "--small"))
    result = compute(engine)
    check(compute(engine, "--second-cut") == result, "changing the cut changed the answer")
    rows = []
    for s in result.splitlines():
        step, x, count = map(int, s.split())
        w = witness(x, step)
        check(count > 0 and x == STARTS[step], "least start differs from the Lean witness")
        rows.append(dict(step=step, width=len(str(x)), least=str(x), output=w["output"],
                         count_at_first_width=str(count)))
    check([r["step"] for r in rows] == [28, 29], "unexpected steps")
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin", type=Path, default=ROOT/"build/native")
    p.add_argument("--write", action="store_true")
    p.add_argument("--centres", action="store_true")
    p.add_argument("--lean", action="store_true")
    args = p.parse_args()
    result = verify(compute(args.bin/"decimal_dawn"))
    store(REPORT, result, args.write)
    print("Verified 963 ranks, 181 forward nodes and both witnesses.", flush=True)
    if args.centres:
        rows = minima(args.bin/"decimal_dawn_centres")
        store(ROOT/"results/decimal_dawn_centres.json", rows, args.write)
        print("Reproduced the least starts with two cuts.", flush=True)
    if args.lean:
        with TemporaryDirectory() as d:
            replay(args.write, Path(d))


if __name__ == "__main__":
    main()
