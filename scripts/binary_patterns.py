"""All binary output words at the sharp finite alternating limit."""

import argparse
from itertools import product
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import binary_ceiling as top, binary_strips as bits, proof_replay  # noqa: E402
from scripts import strip_periods as strips  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = (*top.MODULES, "AltPaths", "BitQuads", "BitGrid", "BitSplice", "BitBlocks",
           "BitPrimitive", "BitCases", "BitPlacement", "BitRecords", "BitCounting")
KEYS = ["Ribbon.Binary.Four."+name for name in (
    "exactCount", "bothSigns", "locations", "place", "fiveRule", "oneRule", "shape",
    "showPath", "least", "spellingA", "spellingB", "roundA", "roundB", "restore",
    "translate", "grid", "boundaries", "ends", "edge",
)] + ["Ribbon.Binary.binaryTwo"]
LEAN = ROOT/"results/binary_patterns_lean.json"
REPORT = ROOT/"results/binary_patterns.json"


def count(v):
    check(v >= 5 and v % 6 in (1, 5), "expected 6k+5 or 6k+7")
    return 1 << ((v+1)//6)


def select(v, index):
    """The leading index bit chooses the low word. The others choose six-bit blocks."""
    total = count(v)
    check(0 <= index < total, "index")
    a, t = divmod(index, total//2)
    u, w, p = ("010", "10", 3) if v % 6 == 5 else ("1010", "101", 2)
    body = "".join("101010" if t >> j & 1 else "010101" for j in reversed(range((v-5)//6)))
    y = tuple(int(z) ^ a for z in u+body+w)
    return (a, 1-a), y, 3-p if a else p


def integer(x, y, p, m):
    """Place a prescribed walk at offset three, without adjusting either phase."""
    check(strips.primitive(x) and strips.primitive(y), "smaller period")
    check(m > 0 and 0 <= p < 4, "boundary")
    a, f = divmod(p, 2)
    path = strips.trace(2, x, y, (a, f), m)
    check(path, "no carry path")
    sums, (c, d) = path
    totals = (1, 0, 2*a)+sums+(2*d,)
    left = tuple(min(s, 1) for s in totals)
    right = tuple(s-l for s, l in zip(totals, left, strict=True))
    word = left+right[::-1]
    n = strips.value(2, word)
    check(strips.digits(2, n) == word, "input width")
    output = strips.digits(2, n+strips.value(2, word[::-1]))
    low = tuple(x[i % len(x)] for i in range(m))
    high = tuple(y[i % len(y)] for i in range(m))
    check(output == (1, a, f)+high+(d, c)+low[::-1]+(0, 0, 1), "literal sum")
    return word, output


def graph():
    """Test every possible combination of the four incoming states."""
    edges, arcs = bits.table(), {}
    for q in product(range(4), repeat=4):
        a, b, c, d = q
        if (a-c) % 3 == 0 or (a+b-c-d) % 3:
            continue
        row = arcs[q] = {}
        for z in (0, 1):
            nxt = tuple(edges.get((x, z, p)) for x, p in zip((0, 1, 0, 1), q, strict=True))
            if None not in nxt:
                i, j, k, l = nxt
                row[z] = (j, i, l, k)
    support = {q for q in arcs if arcs[q]}
    check({r for row in arcs.values() for r in row.values()} == support, "support")
    return {q: arcs[q] for q in sorted(support)}


def accepted(arcs, v):
    """Enumerate via the four simultaneous traces, independently of the block formula."""
    def visit(q, end, ys):
        if len(ys) == v:
            if (q[0], q[1], q[3]) == end:
                yield ys
            return
        for y, r in arcs[q].items():
            yield from visit(r, end, ys+(y,))

    words = set()
    for q in arcs:
        a, b, c, d = q
        for ys in visit(q, (c, b, d), ()):
            check((ys, a) not in words, "multiple seams")
            words.add((ys, a))
    return words


def verify_record(v, i):
    x, y, p = select(v, i)
    m = 4*v
    states = [q for q in range(4) if strips.trace(2, x, y, divmod(q, 2), m)]
    check(states == [p], "initial state")
    check(strips.trace(2, x, y, divmod(p, 2), m+1) is None, "one more pair")
    w, out = integer(x, y, p, m)
    _, (c, d) = strips.trace(2, x, y, divmod(p, 2), m)
    check(2*c+d == (p ^ 1), "terminal state")
    integer(y[::-1], x[::-1], 2*d+c, m)
    return w, out


def report():
    arcs = graph()
    rows = json.loads(bits.REPORT.read_text())["rows"]
    jobs = tests = 0
    for _, u, v, length, total, *_ in rows:
        if u != 2:
            continue
        actual = accepted(arcs, v)
        if v % 3 == 0:
            check(not actual and length == -1, "must be a closed walk")
            continue
        check(length == 4*v and total == count(v), "C++ census")
        check(actual == {select(v, i)[1:] for i in range(total//2)}, "four-block paths")
        for i in range(total):
            verify_record(v, i)
            tests += 2
        jobs += 1
    for v in (59, 61, 599, 601):
        for i in (0, count(v)//3, count(v)//2, count(v)-1):
            verify_record(v, i)
            tests += 2
    return dict(vertices=len(arcs), edges=sum(map(len, arcs.values())), finite_jobs=jobs,
                integers=tests, counts=[[n, count(n)] for n in (5, 7, 11, 13, 35, 37, 599, 601)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    result = report()
    store(REPORT, result, args.write)
    print("Verified", result["integers"], "integers and", result["finite_jobs"], "finite counts")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
