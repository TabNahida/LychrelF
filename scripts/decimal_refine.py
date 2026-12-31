"""Check a finite no-palindrome proof by conditioning on a possible match.

Each pass uses its predecessor only to rule out transitions that cannot
lead to a match. The last pass must have none left at any tested step.
"""
from __future__ import annotations

import argparse
from array import array
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_continuation as u  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_refine.json"
ENGINE = u.db.ENGINE/"decimal_refine"
STEPS, CAP, PASSES = 599, 262144, 3
PROOF = ROOT/"results/decimal_refine_lean.json"
MODULES = tuple("""
CodedLychrel EndpointGrowth DyadicGrowth Ordinary MiddleDigits
MiddleFlat MiddleGrowth MiddleDefect MiddleBound MaximumWord
MaximumFactor MaximumTime MaximumSplit MaximumCross GuardColumns
GuardStep GuardReference GuardTime GuardFirst GuardCopy
CopyColumns GaugeColumns RefineColumns RefineGraph PowerRoots
ColumnTape PalColumns RefineMatch RefineFit RefineExact
HexLiteral CopyPrice CopyStep CopyBudget CopyPattern CopyRows CopyBuild
MarkerHit MarkerBand MarkerBudget EchoBand EchoZeros EchoBuild DecimalEcho
RefineReal RefineBudget RefineWitness RefineHorizon
""".split())
KEYS = ["DecimalRead.Refinement."+s for s in (
    "exclude", "Sound.pass_valid", "half_iff", "all_splits", "complete", "all_times",
    "project", "marked", "Buffer.real", "budget_path", "three_fifths", "three_fifths196",
    "possible_iff", "exact_times", "longer", "original", "exact_delay", "stable",
    "unbounded", "alternative", "for196", "strict196")]


def decode(text):
    rows, data = iter(text.splitlines()), []
    for line in rows:
        _, i, n = line.split()
        check(line.startswith("pass ") and int(i) == len(data), "pass header")
        block = [list(map(int, next(rows).split())) for _ in range(int(n))]
        check(block and all(len(row) == 5 for row in block), "incomplete pass")
        data.append(block)
    check(data, "no results")
    return data


def run(seed, steps, cap, passes):
    text = subprocess.check_output([ENGINE, str(steps), str(cap), str(passes)],
                                   input=u.encode(seed)+"\n", text=True)
    return decode(text)


@dataclass
class Layer:
    width: int
    edges: array


def project(candidates, addresses, depth, least, cap):
    """Merge words in first-seen order, independently of the C++ sort."""
    if len(candidates) <= cap:
        return candidates, depth
    original = list(candidates)
    while len(candidates) > cap:
        depth -= 1
        check(depth >= least, "state budget too small")
        joined = {}
        for x, (_, parent) in candidates.items():
            y = x[:depth]
            prev = joined.get(y)
            if prev is None:
                joined[y] = len(joined)+1, parent
            else:
                check(prev[1] == parent, "ambiguous earlier projection")
        candidates = joined
    rename = [0]+[candidates[x[:depth]][0] for x in original]
    for k, value in enumerate(addresses):
        if value > 1:
            addresses[k] = 2*rename[value//2]+value%2
    return candidates, depth


LEFT = bytes(48+min(t, 9) for t in range(19))+bytes(237)
RIGHT = bytes(48+max(0, t-9) for t in range(19))+bytes(237)


def forward(seed, prior, steps, cap):
    """Add two whole integers, formed by splitting the sums.

    A positive quotient after dividing an edge code by two is the next
    vertex index, numbered from one. An odd value allows an immediate match.
    """
    states = {seed: (1, 1)}
    depth = len(seed)
    path = []
    for t in range(steps):
        limit = prior[t].width if prior else depth
        check(1 <= limit <= depth, "lost preceding cut")
        old = prior[t].edges if prior else None
        scale = 10**(depth-limit)
        modulo = 10**depth
        offset = 2*int.from_bytes(b"0"*depth, "big")
        output, edges = {}, array("I", [0])*(2*len(states))
        for q, (index, parent) in states.items():
            left, right = q.translate(LEFT), q.translate(RIGHT)
            high = int(left)+int(right)
            suffix = str((int(left[::-1])+int(right[::-1])) % modulo).zfill(depth).encode()[::-1]
            bias = int.from_bytes(suffix, "big")-offset
            prefix = int(left[:limit])+int(right[:limit]) if old else 0
            for bit in (1, 0):
                x = high+bit
                # The high carry across the older cut is a difference of
                # whole quotients. The C++ reader instead inspects a column.
                if old:
                    carry = x//scale-prefix
                    check(parent > 0 and carry in (0, 1), "impossible quotient")
                    edge = old[2*(parent-1)+carry]
                    if not edge:
                        continue
                else:
                    edge = 3
                front = str(x).encode()[:depth]
                pos = 2*(index-1)+bit
                if edge % 2 and front == suffix:
                    edges[pos] = 1
                if edge > 1 and t+1 < steps:
                    dest = (int.from_bytes(front, "big")+bias).to_bytes(depth, "big")
                    label = output.get(dest)
                    if label is None:
                        label = len(output)+1, edge//2
                        output[dest] = label
                    else:
                        check(label[1] == edge//2, "two older images")
                    edges[pos] += 2*label[0]
        path.append(Layer(depth, edges))
        if not output:
            break
        minimum = prior[t+1].width if prior else 1
        states, depth = project(output, edges, depth, minimum, cap)
    return path


def backward(path):
    """Retain immediate matches as well as paths to future matches."""
    live = bytearray([0])
    rows = []
    for layer in reversed(path):
        edges = layer.edges
        active = bytearray(len(edges)//2+1)
        count = score = 0
        for k, code in enumerate(edges):
            if live[code//2]:
                count += 1
            elif code > 1:
                edges[k] = code = code % 2
            score += code%2
            if code:
                active[k//2+1] = 1
        live = active
        rows.append([layer.width, len(edges)//2, score, sum(active), count])
    return rows[::-1]


def replay(seed, steps, cap, passes, verbose=False):
    path, data = [], []
    for i in range(passes):
        path = forward(seed, path, steps, cap)
        rows = backward(path)
        data.append(rows)
        if verbose:
            print("Replayed pass", i, "through", len(rows), "layers.", flush=True)
        if not rows[0][3]:
            break
    return data


def summary(graph):
    return dict(layers=len(graph), vertices=sum(r[1] for r in graph),
                live=sum(r[3] for r in graph), live_arcs=sum(r[4] for r in graph),
                marks=[[t, m] for t, (_, _, m, _, _) in enumerate(graph, 1) if m],
                sha256=u.c.orbit.digest(json.dumps(graph, separators=(",", ":"))))


def report(data, source):
    d = [summary(g) for g in data]
    check(len(d) == PASSES and d[0]["layers"] == STEPS and
          d[0]["marks"][0] == [source["clear"]+1, source["first_possible"]], "first mark")
    check(not d[-1]["marks"] and d[-1]["live"] == 0, "remaining candidates")
    check(all(any(x[3] for x in g) for g in data[:-1]), "redundant pass")
    return dict(sums=source["sums"], checkpoint=source["checkpoint"],
                guaranteed_steps=STEPS, through=source["checkpoint"]+STEPS,
                budget=CAP, passes=d)


def kernel(folder, write):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, KEYS)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true", help="run all passes in C++ and Python")
    parser.add_argument("--lean", action="store_true", help="verify the general projection proof")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check(not args.write or args.verify or args.lean, "--write requires --verify or --lean")
    source = json.loads(u.REPORT.read_text())
    for q in ([9], [9, 9, 13], [7, 12, 5, 8, 16, 4]):
        seed = bytes(q)
        check(run(seed, 16, 32, 3) == replay(seed, 16, 32, 3), "short check")
    if args.lean:
        with TemporaryDirectory() as folder:
            kernel(Path(folder), args.write)
    if args.verify:
        seed = bytes(u.DIGITS.index(x) for x in source["sums"])
        data = run(seed, STEPS, CAP, PASSES)
        print("Checking with ordinary decimal integers.", flush=True)
        check(data == replay(seed, STEPS, CAP, PASSES, True), "independent graph disagreement")
        info = report(data, source)
        store(REPORT, info, args.write)
        print("Through step", info["through"])
    else:
        print("Short controls passed. Use --verify to check the three large graphs.")


if __name__ == "__main__":
    main()
