"""Compare exact period limits with ordinary integer additions and a native census."""

import argparse
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, strip_periods as strips  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits",
           "Overlap", "RibbonCore", "RibbonLarge", "RibbonTriples",
           "RibbonMasks", "RibbonAlternating", "RibbonTable", "RibbonPulse",
           "RibbonObstruction", "RibbonBuild", "RibbonWindow", "RibbonFinite",
           "RibbonEmbed", "FareyFloor", "FareyCarry", "FareyOdd",
           "FareyAlphabet", "FareyWeights", "FareyParity", "FareyLocal",
           "FareyDecode", "FareyTilt", "FareyLane", "FareyTernary",
           "FareyTwo", "FareyWide", "FareyEight", "FareyWalk",
           "FareyJoin", "FareyExact", "FareyActual")
KEYS = ["Ribbon.Farey."+name for name in (
    "integerRule", "readDigits", "writeDigits", "exactLength", "finiteCap",
    "oddExact", "evenExact", "threeExact", "wideExact", "Alt.base3", "Alt.outcome",
    "Alt.cycle", "baseline", "shortOdd", "inheritOdd", "Pair.window", "least"
)] + ["Ribbon.sharedFactor", "Ribbon.Embed.actual"]
LEAN = ROOT/"results/strip_limits_lean.json"
REPORT = ROOT/"results/strip_limits.json"


def limit(b, u, v):
    """Largest possible number of opposed pairs. None means unbounded."""
    check(b >= 3 and min(u, v) >= 2, "base >= 3 and both periods >= 2")
    if gcd(u, v) != 1:
        return None
    u, v = sorted((u, v))
    if u > 2:
        return u*v+(u+v)*(1 if b == 3 or u*v % 2 == 0 else 2)-3
    if b == 3:
        return 2*v+(1 if v % 8 == 1 else 3)
    return 5 if v == 3 and b >= 5 else v+4


def alternating(b, v):
    if b >= 4:
        if v > 3:
            return (0, 1), (0, 0, 1, 1, b-1)+(1, 0)*((v-5)//2), (0, 1)
        if b == 4:
            return (2, 0), (3, 1, 1), (0, 0)
        return (0, 1), (1, 1, b-1), (0, 0)
    low, head, block, start = {
        3: ("10", "200", "20011200", (0, 1)),
        5: ("10", "20011", "20020011", (0, 0)),
        7: ("01", "0112002", "00112002", (0, 0)),
        1: ("10", "112002001", "12002001", (0, 0)),
    }[v % 8]
    return tuple(map(int, low)), tuple(map(int, head+block*((v-len(head))//8))), start


def extremal(b, u, v):
    """Two primitive output words, with the entering low and exiting high carry."""
    m = limit(b, u, v)
    if m is None:
        return strips.build(u, v)
    if u == 2:
        return alternating(b, v)
    if v == 2:
        x, y, start = alternating(b, u)
        _, (c, d) = strips.trace(b, x, y, start, m)

        def backwards(w):
            return tuple(w[(m-1-i) % len(w)] for i in range(len(w)))

        return backwards(y), backwards(x), (d, c)

    s = pow(u, -1, v)
    r = (u*s-1)//v

    def a(i):
        return (i+1)*r//u

    def z(i):
        return ((i+1)*s-1)//v

    long = b > 3 and u*v % 2 == 1

    def slot(i):
        return (i+u*v-1)//2 if long and i % 2 == 0 else i//2 if long else i

    def word(p, f):
        def digit(i):
            j = slot(i)
            return 1+f(j+1)-f(j) if long else f(j+2)-f(j)

        return tuple(digit(i) for i in range(p))

    return word(u, a), word(v, z), (z(slot(0))-a(slot(0)), z(slot(1))-a(slot(1)))


MAX_PAIRS = 1 << 26


def jobs():
    for b in (3, 4, 5, 6, 10):
        for u in range(2, 20):
            for v in range(u+1, 21):
                if gcd(u, v) == 1 and (4*b**u << v) <= MAX_PAIRS:
                    yield b, u, v


def census(engine):
    tasks = list(jobs())
    spec = "".join(f"{b} {u} {v}\n" for b, u, v in tasks)
    result = subprocess.run([engine], input=spec, text=True, stdout=subprocess.PIPE,
                            check=True).stdout.splitlines()
    rows = []
    for job, line in zip(tasks, result, strict=True):
        b, u, v = job
        *fields, xs, ys, state = line.split()
        rb, ru, rv, pairs, count, complete = map(int, fields)
        check(job == (rb, ru, rv) and pairs == limit(b, u, v), "incorrect search result")
        check(0 < count <= complete <= (4*b**u << v), "bad totals")
        x, y, start = tuple(map(int, xs)), tuple(map(int, ys)), divmod(int(state), 2)
        check(len(x) == u and len(y) == v, "period mismatch")
        strips.integer(b, x, y, start, pairs, cycle=False)
        rows.append([b, u, v, pairs, count, complete])
    return rows


def report(rows):
    for (b, u, v), row in zip(jobs(), rows, strict=True):
        check(row[:4] == [b, u, v, limit(b, u, v)], "ceiling")
    examples = []
    for b, u, v in ((3, 3, 5), (10, 3, 5), (6, 5, 4), (4, 2, 3),
                    (5, 2, 3), (3, 2, 7), (3, 2, 9), (3, 17, 2)):
        m = limit(b, u, v)
        x, y, start = extremal(b, u, v)
        examples.append(strips.example(b, x, y, start, m, cycle=False))
    total = 0
    for b in (3, 4, 5, 10, 257):
        for u in range(2, 19):
            for v in range(2, 19):
                x, y, start = extremal(b, u, v)
                check((len(x), len(y)) == (u, v), "witness length")
                m = limit(b, u, v)
                if m is not None:
                    check(strips.trace(b, x, y, start, m+1) is None, "one too many pairs")
                strips.integer(b, x, y, start, m or 2*u*v, cycle=m is None)
                total += 1
    return dict(verified_integers=total, examples=examples,
                columns=["base", "u", "v", "maximum", "maximizers", "reach_v"],
                rows=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="rerun the native exhaustive checks")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rows = (census(ROOT/"build/native/strip_limits") if args.search
            else json.loads(REPORT.read_text())["rows"])
    data = report(rows)
    store(REPORT, data, args.write)
    print("Verified", data["verified_integers"], "integer constructions and",
          len(rows), "entries in the finite table", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
