"""Check growing-palindrome gaps and sharp matches to seven decimal growth schedules."""

from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_dawn as dawn  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_growing_lean.json"
REPORT = ROOT / "results/decimal_growing.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
    "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "GuardTime",
    "GuardFirst", "GuardCopy", "CopyColumns", "GaugeColumns", "HexLiteral", "GaugeGrowth",
    "GaugeWords", "MarkerHit", "DawnGate", "DawnTree", "DawnCheck", "DawnRank", "LookTen",
    "LookPal", "SpatialBase", "SpatialCarry", "SpatialBreak", "SpatialMove", "SpatialWall",
    "SpatialRun", "SpatialCompare", "SpatialClock", "DawnProfile", "DawnExamples",
    "RunCertificate", "DecimalDelay", "DawnFollow", "DawnFork", "DawnTriple", "DecimalDawn",
    "PulseBan", "PulseA1", "PulseA2", "PulseA3", "PulseA4", "PulseA5", "PulseA6", "PulseA7",
    "PulseB1", "PulseC1", "PulseWord", "DecimalPulse",
)
KEYS = tuple("DecimalRead.Pulse."+name for name in (
    "exactTwo", "lateTwo", "exactFour", "lateFour", "exactEleven", "lateEleven", "exactA",
    "lateA", "exactB", "lateB", "exactThirtyFour", "lateThirtyFour", "exactTwentyOne",
    "lateTwentyOne", "blockA", "blockB", "blockC",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


# Pattern, first phase at a maximum, maximal length, witness, late maximum.
PATTERNS = (
    ("01", 1, 2, 29, 2),
    ("0001", 3, 6, 29, 6),
    ("00001110001", 6, 6, 29, 6),
    ("00001010100101010010100010001010100100111000011100011", 24, 44, 202200202909009909, 10),
    ("00010101001010101010101010101001001010101001010100101", 52, 17, 2009, 10),
    ("0001010101001001010101001010100101", 33, 12, 29, 12),
    ("001001010101001010101", 2, 3, 29, 3),
)
JOBS = (("any", 1, 100, 63000000), ("late", 101, 120, 63000000),
        ("record", 1, 77, 2250000))


def run(engine, data):
    return subprocess.run([str(engine)], input=data, text=True,
                          stdout=subprocess.PIPE, check=True).stdout.splitlines()


def cycle(w, i, n):
    return "".join(w[(i+t) % len(w)] for t in range(n))


def common(a, b):
    return next((i for i, (u, v) in enumerate(zip(a, b)) if u != v), min(len(a), len(b)))


def verify_bans(lines, letter, target):
    """Check the two possible high carries and the complete binary input tree."""
    proof = "\n".join(dawn.source(m) for m in MODULES
                      if re.fullmatch(r"Pulse"+letter+r"\d+", m))
    nodes, leaves = [], []
    for line in lines:
        if line.startswith("leaf "):
            _, s, n = line.split()
            check(0 <= int(s) < len(nodes), "invalid root reference")
            q, t = nodes[int(s)]
            check(t == 0 and len(q) == int(n) and q[0] == 11 and set(q) <= {0, 11},
                  "invalid initial sums")
            leaves.append(q)
            continue
        index, left, right, t, *q = map(int, line.split())
        check(index == len(nodes) and 0 <= t < len(target) and 1 <= len(q) <= 9
              and min(q) >= 0 and max(q) <= 18, "bad branch")
        children = []
        for c, j in enumerate((left, right)):
            g, _, out = dawn.evaluate(q, c)
            if g != int(target[t]):
                check(j == -1, "incorrect stop")
                children.append("stop")
            else:
                check(0 <= j < index, "missing subproof")
                p, u = nodes[j]
                check(u == t+1 and out[:len(p)] == p, "incorrect child")
                children.append(f"p{letter}{j}")
        text = (f"theorem p{letter}{index} : Ban [{','.join(map(str, q))}] "
                f"{len(target)-t} {int(target[t:], 2)} := fork {' '.join(children)} ")
        check(text in proof, "branch differs from Lean")
        nodes.append((q, t))
    for a in product((0, 11), repeat=8):
        q = [11, *a]
        check(sum(q[:len(p)] == p for p in leaves) == 1, "binary cases do not partition")
    check(proof.count(" : Ban [") == len(nodes), "branch count")
    return dict(roots=len(leaves), nodes=len(nodes))


def schedules(engine):
    table = dawn.source("DecimalPulse")
    result = []
    for row, (word, j, length, seed, late) in enumerate(PATTERNS):
        rotations = [cycle(word, i, max(35, length+1)) for i in range(len(word))]
        target = rotations[j][:length+1]
        x = seed
        growth = ""
        for t in range(length+1):
            inp = str(x)
            x += int(inp[::-1])
            out = str(x)
            growth += str(int(len(out) > len(inp)))
            if t == 0:
                check(growth == "1" and out == out[::-1], "witness misses the test")
        check(common(growth, target) == length, "wrong sharp example")
        check(max(common(dawn.RECORD, w) for w in rotations) == late <= 34, "late cutoff")
        check(f": Exact {len(word)} 0b{word} {length} :=" in table and
              f": Late {len(word)} 0b{word} {late} :=" in table, "Lean schedule")
        r = dict(schedule=word, phase=j, maximum=length, start=seed, late_maximum=late)
        candidates = [i for i, w in enumerate(rotations) if w[:10] == dawn.RECORD[:10]]
        if length < 10:
            check(max(common(dawn.RECORD[:10], w) for w in rotations) == length,
                  "short cutoff")
        else:
            check(candidates == [j], "extra phase")
            r.update(verify_bans(run(engine, target+"\n"), "ABC"[row-3], target))
        result.append(r)
    return result


def windows(engine, kind, first, last, limit):
    lines = run(engine, "".join(f"{kind} {s} {limit}\n" for s in range(first, last+1)))
    check(len(lines) == last-first+1, "incomplete set of lags")
    rows = []
    for s, line in enumerate(lines, first):
        name, *values = line.split()
        lag, depth, end, peak = map(int, values)
        check(name == kind and s == lag, "wrong lag")
        record = kind == "record"
        clash = record and s < 35 and dawn.RECORD[s:] != dawn.RECORD[:-s]
        check((depth == 0 if clash else 1 <= depth <= 64), "inconsistent depth")
        check(lag <= end <= lag+(35 if record else 0), "missing marked time")
        check(0 <= peak <= limit, "excessive graph size")
        rows.append((depth, end, peak))
    return rows


def gaps(folder):
    results = []
    for kind, first, last, limit in JOBS:
        print(f"Checking {kind} at lags {first} to {last}", flush=True)
        args = kind, first, last, limit
        main = windows(folder/"decimal_growing", *args)
        audit = windows(folder/"audit_decimal_growing", *args)
        # The first program seeds column one without pruning. In 'any'
        # the auditor also omits the initial ten-bit growth restriction.
        check(all((max(2, y[0]) if kind == "any" else y[0]) == x[0] and x[1] == y[1]
                  for x, y in zip(main, audit)), "carry calculations disagree")
        row = dict(test=kind, first_lag=first, last_lag=last, vertex_limit=limit,
                   maximum_vertices=max(p for _, _, p in main+audit),
                   sufficient_columns=[x[0] for x in main])
        if kind == "record":
            row["retained_steps_after_lag"] = [x[1]-s for s, x in enumerate(main, first)]
        results.append(row)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, default=ROOT/"build/native")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true", help="also replay the exact schedule tests")
    args = parser.parse_args()
    data = dict(schedules=schedules(args.bin/"decimal_pulse"), gaps=gaps(args.bin))
    store(REPORT, data, args.write)
    print("Verified seven exact cutoffs and 197 exclusions with both carry calculations.")
    if args.lean:
        with TemporaryDirectory() as folder:
            replay(args.write, Path(folder))


if __name__ == "__main__":
    main()
