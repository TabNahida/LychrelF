"""Recover all nine short decimal growth blocks from three opposite sums."""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
from dataclasses import dataclass
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_dawn as dawn, decimal_periods as periods  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

# A block starts at phase zero. The decoder uses a single consecutive
# numbering of all phases, with the indicated number of columns per block.
BLOCKS = (("01", 3), ("0001", 3), ("0000111", 3), ("000100011", 4),
          ("001010101", 4), ("00001110001", 5), ("00010010111", 3),
          ("000100100011", 3), ("00100101010101", 3))
END = -1


def pack(v):
    a = 0
    for q in v[:3]:
        a = 19*a+q
    return a


@dataclass(frozen=True)
class Vertex:
    phase: int
    q: tuple


def prune(arcs):
    """Retain all edges supported arbitrarily far in both time directions."""
    while True:
        keep = {i for i, _, _ in arcs} & {j for _, j, _ in arcs}
        new = [(i, j, u) for i, j, u in arcs if i in keep and j in keep]
        if len(new) == len(arcs):
            return keep
        arcs = new


class Heights:
    """Lower and upper scores at a vertex bound all its children.

    Each condition is of the form value(y) >= value(x) + weight.
    """
    def __init__(self):
        self.arcs = [[]]
        self.indegree = [0]

    def new(self):
        self.arcs.append([])
        self.indegree.append(0)
        return len(self.arcs)-1

    def constrain(self, x, y, weight=0):
        self.arcs[x].append((y, weight))
        self.indegree[y] += 1

    def solve(self, avoid):
        queue = deque(i for i, n in enumerate(self.indegree) if not n)
        height = [0]*len(self.arcs)
        seen = 0
        while queue:
            i = queue.popleft()
            seen += 1
            if i in avoid and height[i] == 18:
                height[i] += 1
            for j, w in self.arcs[i]:
                height[j] = max(height[j], height[i]+w)
                self.indegree[j] -= 1
                if not self.indegree[j]:
                    queue.append(j)
        check(seen == len(height), "cycle in rank constraints")
        return height


def make(blocks=BLOCKS):
    moves = dawn.inverses()
    states, edges, counts, lookup = [], [], [], {}
    cap, root, heights = [], [], Heights()
    for w, depth in blocks:
        a = len(root)
        for i, bit in enumerate(w):
            cap.append(depth)
            root.append(Vertex(a+i, ()))
            edges.append([(a+(i+1)%len(w), 26+int(bit))])
    states.extend(root)
    low = [heights.new() for _ in states]
    high = [heights.new() for _ in states]
    cells = []
    first = 0
    while first < len(states):
        stop = len(states)
        arcs = [(19*i+q, 19*j+r, v)
                for i in range(first, stop) for j, u in edges[i]
                for r, choices in enumerate(moves[u]) for q, v in choices]
        active = prune(arcs)
        counts.append([stop-first, len(arcs), len(active)])
        for i in range(first, stop):
            s = states[i]
            for q in range(19):
                if i*19+q not in active:
                    a = b = heights.new()
                    child = None
                else:
                    z = s.q+(q,)
                    if len(z) == cap[s.phase]:
                        a = b = 0  # central rank
                        check(lookup.setdefault(pack(z), s.phase) == s.phase, "ambiguous triple")
                        child = END
                    else:
                        child = len(states)
                        states.append(Vertex(s.phase, z))
                        edges.append([])
                        a, b = heights.new(), heights.new()
                        low.append(a)
                        high.append(b)
                cells.append((a, b, child))
                heights.constrain(low[i], a)
                heights.constrain(b, high[i])
        for i, j, u in arcs:
            _, p, src = cells[i]
            r, _, dst = cells[j]
            if src is None or dst is None:
                heights.constrain(p, r, 1)
            elif src == END or dst == END:
                check(src == dst == END, "unequal depths")
            else:
                edges[src].append((dst, u))
        first = stop
    h = heights.solve({a for a, b, child in cells if child is None})
    check(h[0] == 18 and max(h) == 80, "unexpected score range")
    bounds = [(h[a], h[b]) for a, b in zip(low, high)]
    cells = [(h[a], h[b], child) for a, b, child in cells]
    return states, edges, bounds, cells, lookup, counts, h[0]

def emit_tree(values, bits, size):
    """Emit a binary search among modest constant blocks, then a shift."""
    def tree(a, b, pad):
        if b-a == 1:
            word = sum(v << (bits*j) for j, v in enumerate(values[size*a:size*b]))
            return f"0x{word:x}"
        c = (a+b)//2
        left, right = (tree(i, j, pad+"  ") for i, j in ((a, c), (c, b)))
        return f"if i < {size*c} then\n{pad}  {left}\n{pad}else\n{pad}  {right}"
    check(all(0 <= x < 1 << bits for x in values), "word capacity")
    return tree(0, (len(values)+size-1)//size, "  ")


def table(built):
    states, edges, bounds, cells, lookup, counts, m = built
    check(len(states) == 815 and max(map(len, edges)) <= 2, "table size")
    rows = []
    for i, s in enumerate(states):
        a, b = bounds[i]
        z = a+(b << 7)+(s.phase << 14)+(len(s.q) << 21)+(pack(s.q) << 24)
        for h, (j, u) in enumerate(edges[i]):
            z += (32*(j+1)+u) << (37+15*h)
        for q in range(19):
            l, r, child = cells[19*i+q]
            code = l if child is None or child == END else 128+child
            check(0 <= code < 1024, "pointer")
            z += code << (67+10*q)
        rows.append(z)
    triples = [lookup.get(i, 127) for i in range(19**3)]
    return f"""import Init

/-! Generated by scripts/decimal_compass.py. Each 257-bit record gives
the score interval, phase, depth, first three sums (base 19), two edges
and nineteen scores or pointers. Unused triples have label 127. -/
namespace DecimalRead.Compass

def block (i : Nat) : Nat :=
  {emit_tree(rows,257,16)}

def row (i : Nat) := (block i >>> (257*(i%16))) % (2^257)

def labels (i : Nat) : Nat :=
  {emit_tree(triples,7,256)}

def identify (i : Nat) := (labels i >>> (7*(i%256))) % 128

end DecimalRead.Compass
"""


REPORT = ROOT/"results/decimal_compass.json"
PROOF = ROOT/"results/decimal_compass_lean.json"
SOURCE = ROOT/"formal/CompassTable.lean"
EXAMPLES = [(4, 56919999352210400), (31, 129099971130700)]
KEYS = tuple("DecimalRead.Compass."+name for name in (
    "interior", "unique", "closed", "roots", "audited", "advance_score", "decoded",
    "past", "future", "exampleA", "exampleB", "ambiguous",
))


def positions():
    pos, nxt = [], []
    for w, _ in BLOCKS:
        base = len(pos)
        for i in range(len(w)):
            pos.append((w, i))
            nxt.append(base+(i+1)%len(w))
    return pos, nxt


def independent(built):
    """Check all intervals using ordinary carries without the signed edge table."""
    from scripts.decimal_phase import column
    states, _, bounds, cells, lookup, _, m = built
    pos, nxt = positions()
    by = {s: i for i, s in enumerate(states)}
    check(len(states) == len(by) and len(pos) == 79 and m == 18, "state indices")
    for i in range(len(pos)):
        check(states[i] == Vertex(i, ()), "root")
    owners = {}
    links = 0
    for i, s in enumerate(states):
        w, t = pos[s.phase]
        l, h = bounds[i]
        check(0 <= l <= h <= 80, "score range")
        for q in range(19):
            a, b, child = cells[19*i+q]
            check(l <= a <= b <= h, "containment")
            digits = s.q+(q,)
            if child is None:
                check(a == b != m, "rejected prefix")
            elif child == END:
                check(3 <= len(digits) <= 5 and a == b == m, "decoder depth")
                key = pack(digits)
                check(owners.setdefault(key, s.phase) == s.phase, "collision")
            else:
                check(by[Vertex(s.phase, digits)] == child and bounds[child] == (a, b), "child")
            if not digits[0]:
                continue
            for bit in (0, 1):
                gain, out = column(digits, bit)
                j = by.get(Vertex(nxt[s.phase], out[:-1]))
                if gain != int(w[t]) or j is None:
                    continue
                links += 1
                c, _, dest = cells[19*j+out[-1]]
                check(b < c or child == dest == END or
                      child not in (None, END) and dest not in (None, END), "edge inequality")
    check(owners == lookup and len(lookup) == 360, "triple table")
    return links


def literal(x, i, steps, built):
    """Verify the decoded interior by direct decimal reversal."""
    pos, nxt = positions()
    check(0 < x and i < len(pos) and steps >= 80, "test size")
    y, j = x, i
    sample = None
    for t in range(steps):
        a = str(y)
        if 18 <= t <= steps-62:
            q = [int(a[k])+int(a[-k-1]) for k in range(3)]
            check(built[4][pack(q)] == j, "wrong phase on integer")
            if t == 18:
                sample = [j, a, q]
        w, p = pos[j]
        y += int(a[::-1])
        check(len(str(y))-len(a) == int(w[p]), "growth bit")
        j = nxt[j]
    return dict(start=str(x), initial_phase=i, steps=steps, at_18=sample)


def report(built):
    states, _, _, _, lookup, counts, _ = built
    links = independent(built)
    samples = [literal(x, i, 80, built) for i, x in EXAMPLES]
    for (j, x, q), target in zip([s["at_18"] for s in samples], (2, 38), strict=True):
        check(j == target and x.startswith("10") and x.endswith("50") and q[:2] == [1, 5],
              "two-sum ambiguity")
    check({w for w, _ in BLOCKS} == set(json.loads(periods.REPORT.read_text())
                                        ["short"]["remaining_words"]), "list of blocks")
    return dict(words=[[w, k] for w, k in BLOCKS], phases=len(positions()[0]), left=18, right=62,
                nodes=len(states), layers=counts, ordinary_transitions=links, triples=len(lookup),
                examples=samples, entries=[[label, key//361, key//19%19, key%19]
                                            for key, label in sorted(lookup.items())])


def replay(folder, write):
    from scripts import proof_replay as pr
    modules = dawn.MODULES[:dawn.MODULES.index("DawnGate")+1] + (
        "CompassTable", "CompassCheck", "CompassRank", "CompassPath", "CompassExamples",
    )
    data = pr.verify(folder, modules, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in modules}
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="rebuild and check the exported proofs")
    parser.add_argument("--write", action="store_true", help="regenerate the table and both reports")
    args = parser.parse_args()
    check(not args.write or args.lean, "use --lean to regenerate the reports")
    built = make()
    data = report(built)
    content = table(built)
    if args.write:
        SOURCE.write_text(content)
    check(content == SOURCE.read_text(), "rank data")
    if args.lean:
        with TemporaryDirectory() as tmp:
            replay(Path(tmp), args.write)
    store(REPORT, data, args.write)
    print(data["phases"], "phases,", data["nodes"], "nodes,", data["triples"], "triples.")


if __name__ == "__main__":
    main()
