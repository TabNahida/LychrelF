"""Independent quaternary proof checker and generator for layers four through seven."""
from __future__ import annotations

import argparse
from functools import cache
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, quad_delay as q, quad_layers as layers  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


NAMES = (*layers.NAMES, "fourBySixteen", "fiveByEighteen", "sixByTwenty", "sevenByTwentyTwo")
DEADLINE = (*layers.R, 16, 18, 20, 22)
MODULE = {**layers.MODULE, 4: "QuadFour", 5: "QuadFive", 6: "QuadSix", 7: "QuadSeven"}
TARGETS = range(4, len(DEADLINE))
REPORT = ROOT/"results/quad_sweeps.json"
LEAN = ROOT/"results/quad_sweeps_lean.json"
MODULES = (*layers.MODULES, *(MODULE[k] for k in TARGETS), "QuadWindow")
KEYS = ["Quaternary."+key for key in (
    "windowSharp", "windowLiteral", "windowBound", "windowGrows", "sevenByTwentyTwo",
    "sixByTwenty", "fiveByEighteen", "fourBySixteen", "thirdSharp",
    "threeByFourteen", "twoByEleven", "firstBound", "actual", "block", "sound")]


def partitions(text):
    """Read the adaptive prefix depths only. No assertion depends on their origin."""
    lines = iter(text.splitlines())

    def take():
        line = next(lines, "")
        check(bool(line), "missing partition row")
        return line.split()

    result = {}
    for n in TARGETS:
        key, size, count = map(int, take())
        check(key == n and size > 0 and count > DEADLINE[n], "partition dimensions")
        cells = [None]
        for i in range(1, size):
            row = tuple(map(int, take()))
            check(len(row) == 7 and all(0 <= j < i for j in row), "cell must refer to earlier cells")
            cells.append(row)
        roots = tuple(map(int, take()))
        check(len(roots) == count and all(0 <= j < size for j in roots), "partition roots")
        result[n] = cells, roots
    check(next(lines, None) is None, "trailing partition data")
    return result


def guard_at(n, i):
    if i > DEADLINE[n]:
        return 0
    return next(j for j in range(1, n+1) if i+DEADLINE[n-j] <= DEADLINE[n])


class Sweep(layers.Reference):
    def __init__(self, n):
        super().__init__()
        self.n = n
        while len(self.guards) < n:
            row = list(self.tree[self.guard])
            row[3] = self.guards[-1]
            self.guards.append(self.fork(row))

    def mask(self, i):
        j = guard_at(self.n, i)
        return self.guards[j-1] if j else 1

    def generate(self, cells, roots):
        tree = self.tree
        empty = self.fork([0]*7+[1, 0, 0, 0, 0])

        @cache
        def possible(g, src):
            if src < 2:
                return bool(src)
            if any(tree[src][d+8] and q.terminal(g, d) is not None for d in range(-1, 4)):
                return True
            return any(possible(h, child) for s, child in enumerate(tree[src][:7]) if child
                       for _, h in q.moves(g, s))

        @cache
        def union(a, b):
            if not a or not b or a == b:
                return a or b
            if a == 1 or b == 1:
                return 1
            return self.fork(union(i, j) for i, j in zip(tree[a], tree[b]))

        @cache
        def image(g, src, cell):
            if not src:
                return 0
            if not cell:
                return int(possible(g, src))
            row = [0]*12
            for d in range(-1, 4):
                if not tree[src][8+d]:
                    continue
                end = q.terminal(g, d)
                if end is None:
                    continue
                if d < 0:
                    row[8+end] = 1
                else:
                    row[end] = empty if cells[cell][end] else 1
            for s, child in enumerate(tree[src][:7]):
                if child:
                    for y, h in q.moves(g, s):
                        row[y] = union(row[y], image(h, child, cells[cell][y]))
            return self.fork(row)

        forward = [1]
        for i, cell in enumerate(roots[1:]):
            source = self.meet(forward[-1], self.mask(i))
            forward.append(image(q.G, source, cell))
            if not forward[-1]:
                break
        check(not forward[-1], "forward propagation did not close")

        @cache
        def separate(guard, reachable, needed):
            # Arbitrary below this cut if nothing is reachable. When
            # every continuation is reachable, none may be required.
            if not guard or not needed or reachable == 1:
                return 0
            if not reachable:
                return 1
            row = []
            for s in range(7):
                nxt = frozenset((h, tree[t][y]) for g, t in needed
                                for y, h in q.moves(g, s) if tree[t][y])
                row.append(separate(tree[guard][s], tree[reachable][s], nxt))
            for d in range(-1, 4):
                row.append(tree[guard][8+d] and any(self.end(g, t, d) for g, t in needed))
            return self.fork(row)

        out = []
        target = 1
        for i in range(len(forward)-2, -1, -1):
            guard = self.mask(i)
            src = separate(guard, forward[i], frozenset([(q.G, target)]))
            depth = self.depth(guard, target, src)
            out.append((i, depth, guard_at(self.n, i), target, src))
            target = src
        return out

    def depth(self, guard, target, src):
        """Least depth proving guard(x) and target(Gx) imply src(x).

        Every reachable empty or single-digit center is checked. A branch
        may be pruned only if an assumption fails or the conclusion is true.
        """
        tree = self.tree

        @cache
        def visit(g, a, b, c, fuel):
            if not a or not b or c == 1:
                return 0
            check(fuel > 0, "inclusion still open at the depth limit")
            for d in range(-1, 4):
                if tree[a][8+d] and not tree[c][8+d]:
                    check(not self.end(g, b, d), "uncovered terminal")
            values = [0]
            for s in range(7):
                if tree[a][s] and tree[c][s] != 1:
                    for y, h in q.moves(g, s):
                        values.append(visit(h, tree[a][s], tree[b][y], tree[c][s], fuel-1))
            return 1+max(values)

        return visit(q.G, guard, target, src, 64)

    def decode(self, text):
        """Read the final predicates back without the C++ search."""
        ids = [0, 1]
        rows = []
        for line in text.splitlines():
            node = re.fullmatch(r"def p(\d+) := node (\d+)((?: p\d+){7})", line)
            if node:
                index, mask = map(int, node.group(1, 2))
                children = [int(t[1:]) for t in node[3].split()]
                check(index == len(ids) and mask < 32 and max(children) < index, "invalid node")
                ids.append(self.fork([ids[j] for j in children]+[(mask >> d) & 1 for d in range(5)]))
            rule = re.fullmatch(r"theorem c(\d+) : check (\d+) G (?:\(guard (\d+)\)|p1) "
                                r"p(\d+) p(\d+)=true :=", line)
            if rule:
                i, k, j, d, s = map(int, rule.groups("0"))
                check(max(d, s) < len(ids), "invalid reference")
                rows.append((i, k, j, ids[d], ids[s]))
        return rows

    def verify(self, rows):
        check(len(rows) > DEADLINE[self.n], "missing implications")
        target = 1
        for index, (i, k, j, b, a) in enumerate(rows):
            check(i == len(rows)-index-1 and b == target, "broken chain")
            check(j == guard_at(self.n, i), "incorrect bound")
            check(k == self.depth(self.mask(i), b, a), "changed proof depth")
            target = a
        check(not target, "no contradiction")
        return self.render(self.n, rows, MODULE, NAMES, DEADLINE, "quad_sweeps", 80000000)


def report(texts, hints=None):
    steps = []
    for n in TARGETS:
        sweep = Sweep(n)
        rows = sweep.decode(texts[n])
        check(sweep.verify(rows) == texts[n], "unexpected Lean source")
        if hints is not None:
            other = Sweep(n)
            check(other.verify(other.generate(*hints[n])) == texts[n], "different regeneration")
        steps.append(dict(layer=n, deadline=DEADLINE[n], transitions=len(rows),
                          max_depth=max(r[1] for r in rows), trees=texts[n].count("def p")))
    return dict(base=4, schedule="001", deadlines=list(DEADLINE[1:]), certificates=steps)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true", help="regenerate from native partitions")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    hints = None
    if args.search:
        hints = partitions(subprocess.check_output([args.native/"quad_sweeps"], text=True))
    texts = {}
    for n in TARGETS:
        path = ROOT/"formal"/(MODULE[n]+".lean")
        if args.write and args.search:
            generator = Sweep(n)
            path.write_text(generator.verify(generator.generate(*hints[n])))
        texts[n] = path.read_text()
    data = report(texts, hints)
    store(REPORT, data, args.write and args.search)
    print("Verified deadlines", *data["deadlines"], flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
