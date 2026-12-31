"""Verify sharp finite decimal growth periods and the restriction on periodic tails."""

from __future__ import annotations

import argparse
import subprocess
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_dawn as dawn, decimal_gauge as gauge, decimal_outlook as outlook  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_short_period_lean.json"
REPORT = ROOT / "results/decimal_short_period.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
    "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "GuardTime",
    "GuardFirst", "GuardCopy", "CopyColumns", "GaugeColumns", "HexLiteral", "GaugeGrowth",
    "GaugeWords", "MarkerHit", "DawnGate", "DawnTree", "DawnCheck", "DawnRank", "LookTen",
    "LookPal", "SpatialBase", "SpatialCarry", "SpatialBreak", "SpatialMove", "SpatialWall",
    "SpatialRun", "SpatialCompare", "SpatialClock", "DawnProfile", "DawnExamples",
    "RunCertificate", "DecimalDelay", "DawnFollow", "DawnFork", "DawnTriple", "DecimalDawn",
    "PulseWord", "LookTriple", "GaugeTrace", "GaugeLeading", "GaugeOrbit", "ShortCarry",
    "ShortBranch", "ShortCover", "ShortTable0", "ShortTable1", "ShortTable2", "ShortTable3",
    "ShortTable4", "ShortTable5", "ShortTable6", "ShortTable7", "ShortTable8", "ShortTable9",
    "ShortTable10", "ShortCycle", "ShortBound", "ShortList", "DecimalShortPeriod",
)
KEYS = tuple("DecimalRead.ShortPeriod."+name for name in (
    "all_bounds", "forty", "short_list", "eventual_list", "all_records", "genuine", "extendsFrom",
    "mustReturn", "constant", "best3", "best5", "best6", "best8", "best10",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)

# Linear factors. No assumption about the phase of a periodic record.
FACTORS = (
    "1000101000100",
    "100010100010100",
    "100010101000",
    "10001110001000111",
    "100100100100",
    "10010100101",
    "100101010010010101001001010100100",
    "1001100010011",
    "1010010010100",
    "10100100101010010010101001001010100",
    "1100011000110001100011000110001100011",
)
# Block, maximum duration (including a possible final fragment), example.
CASES = (
    ("0", 4, 10),
    ("001", 13, 1002),
    ("10001", 40, 100000019084039),
    ("000101", 19, 160079690),
    ("00110001", 19, 1004591),
    ("0010101001", 38, 105034903),
)
SURVIVORS = [2, 4, 7, 9]
ENGINE = ROOT/"build/native/decimal_pulse"


def transition(q, carry):
    growth, _, after = dawn.evaluate(q, carry)
    bottom = 0
    for r in q:
        bottom = (r+bottom)//10
    # The high digit hidden just beyond the retained prefix is 0 or 9.
    # In these two cases a contrary carry would require infinitely many 9s.
    mask = 3
    if growth and q[-1] == 9 and bottom != carry:
        mask = 1 << bottom
    return growth, after, mask


def commands():
    sums, _, _ = gauge.prefix_table()
    return [(w, sums[int(w[:9], 2)]) for w in FACTORS]


def request(engine):
    jobs = "".join(f"{w} {a}\n" for w, a in commands())
    return subprocess.check_output([str(engine), "--short"], input=jobs, text=True).splitlines()


def audit(rows, word, first, index):
    nodes, roots, packed = [], [], 0
    for line in rows:
        if line.startswith("r "):
            roots.append(int(line[2:]))
            continue
        i, left, right, t, mask, *q = map(int, line.split())
        check(i == len(nodes) < 2048 and mask in (1, 2, 3), "row index or carry set")
        check(0 <= t < len(word) and 1 <= len(q) <= 5 and q[0] > 0
              and all(0 <= r <= 18 for r in q), "row domain")
        for c, child in enumerate((left, right)):
            if not (mask >> c & 1):
                check(child == -2, "excluded carry")
                continue
            gain, out, allowed = transition(q, c)
            if gain != int(word[t]):
                check(child == -1, "immediate mismatch")
                continue
            check(0 <= child < i, "missing successor")
            k, f, v = nodes[child]
            check(k == t+1 and v == out[:len(v)], "successor data")
            check(f == 3 or (len(v) == len(q) and f == allowed), "unjustified carry")
        nodes.append((t, mask, q))
        pairs = sum(v << (5*j) for j, v in enumerate(q))
        code = (max(0, left) + (max(0, right) << 11) + (mask << 22)
                + ((len(word)-t) << 24) + (len(q) << 30) + (pairs << 33))
        packed |= code << (58*i)

    tree = [None]
    pos = 0

    def visit(q, i):
        nonlocal pos
        check(pos < len(roots) and 0 <= roots[pos] < len(nodes), "root reference")
        r = roots[pos]
        if nodes[r] == (0, 3, q):
            tree[i] = r
            pos += 1
            return
        check(len(q) < 5, "incomplete prefix cover")
        start = len(tree)
        tree[i] = 2048 + (start-1)//19
        tree.extend([None]*19)
        for v in range(19):
            visit(q+[v], start+v)

    visit([first], 0)
    check(pos == len(roots), "unused roots")
    tree_code = sum(v << (12*j) for j, v in enumerate(tree))
    module = f"ShortTable{index}"
    check(gauge.literals(module) == ([], [packed, tree_code]), "Lean certificate")
    check(f"each {len(nodes)} (audit rowsCode{index} 0b{word})" in dawn.source(module),
          "Lean target or length")
    return dict(word=word, first=first, nodes=len(nodes), roots=len(roots),
                pairs=max(len(q) for _, _, q in nodes),
                constrained=sum(f != 3 for _, f, _ in nodes))


def bans(lines):
    result, pos = [], 0
    for i, (word, first) in enumerate(commands()):
        check(pos < len(lines) and lines[pos] == "word "+word, "factor header")
        pos += 1
        start = pos
        while pos < len(lines) and not lines[pos].startswith("word "):
            pos += 1
        result.append(audit(lines[start:pos], word, first, i))
    check(pos == len(lines), "unexpected certificate")
    return result


def least(word):
    return next(p for p in range(1, len(word)+1) if word[p:] == word[:-p])


def verify(lines):
    factors = bans(lines)
    allowed = {f"{w:010b}" for w in outlook.loose_words()-{656, 663}}
    check(len(allowed) == 208 and sum(1 << int(w, 2) for w in allowed)
          == outlook.masks("LookTen")[0], "ten-step language")
    bounds = []
    for block, m, start in CASES:
        p = len(block)
        growth = f"{outlook.measure(start, m+1)[0]:0{m+1}b}"
        check(growth[:m] == (block*m)[:m] and least(growth[:m]) == p
              and growth[m] != block[m % p], "sharpness")
        primitive = longer = 0
        for k in range(1 << p):
            w = f"{k:0{p}b}"
            if w in (w+w)[1:-1]:
                continue
            primitive += 1
            test = (w*(m+1))[:m+1]
            if len(test) < 10:
                check(not any(a.startswith(test) for a in allowed), "constant block")
            elif all(test[i:i+10] in allowed for i in range(len(test)-9)):
                longer += 1
                check(any(b in test for b in FACTORS), "missing exclusion")
        bounds.append(dict(period=p, maximum=m, block=block, start=start,
                           primitive=primitive, need_longer_test=longer))
    check(sorted([row["period"] for row in bounds]+SURVIVORS) == list(range(1, 11)),
          "period partition")
    return dict(bounds=bounds, factors=factors, threshold=max(r["maximum"] for r in bounds)+1,
                remaining_periods_through_ten=SURVIVORS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, default=ENGINE)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = verify(request(args.engine))
    store(REPORT, data, args.write)
    print("Verified", len(data["bounds"]), "sharp durations and", len(FACTORS),
          "forbidden factors. Threshold", data["threshold"])
    if args.lean:
        with TemporaryDirectory() as folder:
            replay(args.write, Path(folder))


if __name__ == "__main__":
    main()
