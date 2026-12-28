"""A strict rate for matching the neutral decimal ends every twelve steps.

Generate the refined partition with decimal_rate. Check the supplied
labels for all starting phases by integer arithmetic on blocks. At the
cut four rounds from the end, use the earlier terminal bounds, complete
the finite middles, and try to trace every exception back one more round.
"""

from __future__ import annotations

import argparse
from array import array
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_terminal as te  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

dl, dn, track = te.dl, te.dn, te.dt
REPORT = ROOT/"results/decimal_rate.json"
GROWTH, CARRY, _ = dl.SYSTEMS[12]
ROUND, PAIR, MISSING = 167, 83, -100_000_000
MINIMUM = 19


def normalize(i, q):
    return tuple(18-x for x in q) if CARRY[i] == "1" else q


def mirror(i, q, z):
    """The full ordered sums through both halves. Further entries are 9."""
    return normalize(i, q+((2*int(z),) if z else ())+q[::-1])


class Tree:
    def __init__(self, path):
        self.child = {}
        self.size = 12
        self.depth = 1
        for phase in range(12):
            self.split(phase)
        with path.open() as source:
            for line in source:
                i, text = line.split()
                i = int(i)
                check(0 <= i < 12 and 1 <= len(text) < 30, "invalid prefix")
                self.depth = max(self.depth, len(text)+1)
                a = i
                for c in text:
                    v = dl.ALPHABET.index(c)
                    check(a >= 12 or v >= 10, "unstripped prefix")
                    a = self.child[a]+v
                    self.split(a)

    def split(self, a):
        if a not in self.child:
            # Store a base offset so the child's index is offset + sum.
            self.child[a] = self.size-(10 if a < 12 else 0)
            self.size += 9 if a < 12 else 19

    def locate(self, i, q):
        a = i
        for v in q:
            if a not in self.child:
                break
            a = self.child[a]+v
        return a

    def read(self, path):
        check(path.stat().st_size == self.size*12*4, "size of label table")
        self.labels = []
        with path.open("rb") as source:
            for s in range(12):
                row = array("i")
                check(row.itemsize == 4, "need 32-bit int")
                row.fromfile(source, self.size)
                if sys.byteorder != "little":
                    row.byteswap()
                check(row[s] >= 0, "negative initial score")
                check(all(x == MISSING or -1_000_000 <= x <= 1_000_000 for x in row),
                      "bad label or missing value")
                self.labels.append(row)

    def terminal(self, i, x):
        check(x and x[0] >= 10, "no next step")
        leaf = self.locate(i, x+(9,)*self.depth)
        check(leaf not in self.child, "missing terminal leaf")
        return self.labels[i][leaf]

    def inequality(self, a, b, cost):
        for labels in self.labels:
            v = labels[a]
            if v != MISSING and labels[b] < v+cost:
                raise ValueError(f"invalid bound at {a} -> {b}")

    def certify(self, diagonal):
        high = {}
        moves = leaves = 0
        for i in range(12):
            j = (i+1)%12
            grow, flip = int(GROWTH[i]), CARRY[i] != CARRY[j]
            pending = [(i, (), None)]
            while pending:
                a, q, parent = pending.pop()
                if parent is None and (i, q) in diagonal:
                    parent = i, q
                if a in self.child:
                    for v in range(0 if q else 10, 19):
                        child = self.child[a]+v
                        self.inequality(a, child, 0)
                        pending.append((child, q+(v,), parent))
                    continue
                leaves += 1
                check(parent is not None, "not a refinement")
                value = self.labels[i][a]
                check(value >= 0, "negative score from root")
                if parent not in high or value > high[parent]:
                    high[parent] = value
                arcs = {(self.locate(j, w), (loss+grow)//2)
                        for w, loss in dl.destinations(q, grow, flip)}
                for dest, peeled in arcs:
                    self.inequality(a, dest, (ROUND if i == 11 else 0)-PAIR*peeled)
                moves += len(arcs)
            print("phase", i, "checked", leaves, "leaves so far", flush=True)
        check(leaves+len(self.child) == self.size and high.keys() == diagonal.keys(),
              "incomplete coverage")
        return high, dict(vertices=self.size, leaves=leaves, transitions=moves, depth=self.depth)


def tables(folder, read):
    coarse, info = te.prepare(folder, 12, read)
    source = folder/"partition12.txt"
    old = folder/"incoming12.txt"
    if not read:
        dl.db.run("decimal_lifetime", 12, 0, "incoming", source=source, output=old)
    diagonal, _, count = te.incoming(old, 12, coarse, MINIMUM)
    check(count == info["transitions"], "different coarse graph")
    part = folder/"refined.txt"
    union = folder/"tree.txt"
    labels = folder/"labels.bin"
    if not read:
        dl.db.run("decimal_rate", "partition", source=source, output=part)
        union.write_bytes(part.read_bytes()+source.read_bytes())
        dl.db.run("decimal_rate", "incoming", source=union, output=labels)
    check(union.read_bytes() == part.read_bytes()+source.read_bytes(), "different partition")
    tree = Tree(union)
    tree.read(labels)
    high, graph = tree.certify(diagonal)
    graph["refinement"] = dl.db.digest(part)
    graph["labels"] = dl.db.digest(labels)
    ceiling = [max(v for (i, _), v in high.items() if i == s) for s in range(12)]
    graph["maxima"] = ceiling
    jobs = defaultdict(set)
    for (i, q), v in high.items():
        gain, rem = divmod(diagonal[i, q], 12)
        check(not rem and gain >= 0, "old charge")
        # Even equality must be ruled out here. At width 19 we have
        # the complete list already. Otherwise W <= 12*(m-19) is known.
        for m in range(MINIMUM+max(1, gain), MINIMUM+2*v//PAIR+1):
            if 48-12*m <= coarse[i][q][min(dl.CAP, m)]:
                jobs[m].add((i, normalize(i, q)))
    print(graph, {m: len(v) for m, v in sorted(jobs.items())}, flush=True)
    return tree, graph, jobs

def predecessors(i, x, peeled):
    """Undo one normalized addition. Restore pairs before inverting columns."""
    j = (i-1)%12
    e = int(GROWTH[j])
    center = tuple(18-v for v in x) if CARRY[i] != CARRY[j] else x
    out = (9,)*peeled+center+(9,)*peeled
    n = len(out)-e
    k, odd = divmod(n, 2)

    def recurse(a, b, q):
        if len(q) < k:
            for v, (high, low) in track.local_pre(track.MODES[j], (a, b), out[len(q)]):
                if q or v >= 10:
                    yield from recurse(high, low, q+(v,))
            return
        # The unpaired input gives zero or one digit. A growth step may
        # leave two output digits, of which only the sum was specified.
        for z in (range(10) if odd else (0,)):
            value = a*10**odd+b+2*z
            size = odd+e
            if not 0 <= value < 10**size:
                continue
            if size == 1 and out[k] != 2*value:
                continue
            if size == 2 and out[k] != value//10+value%10:
                continue
            yield q+((2*z,) if odd else ())+q[::-1]

    for profile in recurse(-1, 0, ()):
        s = dl.sample(profile[:k], str(profile[k]//2) if odd else "")
        image = dl.add(s, e, 0)
        check(image is not None and
              tuple(int(a)+int(b) for a, b in zip(image, image[::-1])) == out,
              "incorrect inverse")
        yield profile


def backwards(i, x, limit):
    """All nonempty walks end in at least twelve more individual steps.

    Their total number of peeled pairs over those steps is at most limit.
    The width difference determines the number already restored, so it
    suffices to store each intermediate profile once at each level.
    """
    frontier, visits, growth = {x}, 0, 0
    for step in range(12):
        current = (i-step)%12
        next_layer = set()
        for word in frontier:
            used, parity = divmod(len(word)-len(x)+growth, 2)
            check(not parity and 0 <= used <= limit, "bad inverse cost")
            for r in range(limit-used+1):
                for prev in predecessors(current, word, r):
                    visits += 1
                    if len(prev) >= MINIMUM:
                        next_layer.add(prev)
        if not next_layer:
            return step+1, visits
        growth += int(GROWTH[current-1])
        frontier = next_layer
    raise ValueError("terminal test inconclusive")


def cases(folder, jobs, read):
    data = json.loads(dn.REPORT.read_text())["minima"][-1]
    check((data["period"], data["rounds"], data["gap"]) == (12, 4, MINIMUM), "wrong minimum")
    initial = [(i, tuple(dl.ALPHABET.index(a) for a in w), z) for i, w, z, _ in data["cases"]]
    check(len(set(initial)) == len(initial) == data["profiles"], "minimum profiles")
    yield MINIMUM, initial
    for m, allowed in sorted(jobs.items()):
        prefix, out = folder/f"allowed{m}.txt", folder/f"final{m}.txt"
        text = "".join(f"{i} "+"".join(chr(97+v) for v in q)+"\n" for i, q in sorted(allowed))
        if not read:
            prefix.write_text(text)
            dl.db.run("decimal_neutral", 12, 4, m, "--prefixes", prefix, output=out)
        check(prefix.read_text() == text, "wrong prefix set")
        rows = dn.read_hits(out, 12, m)
        for i, q, _ in rows:
            check(any((i, q[:k]) in allowed for k in range(1, len(q)+1)), "unselected prefix")
        yield m, rows


def finish(tree, graph, jobs, batches):
    result = []
    for m, rows in batches:
        levels, budgets = Counter(), Counter()
        visits = 0
        for i, q, z in rows:
            check(len(q)*2+len(z) == m and dl.lifetime(12, i, dl.sample(q, z))[0] >= 48,
                  "false four-round hit")
            x = mirror(i, q, z)
            if 2*tree.terminal(i, x) < PAIR*(m-MINIMUM):
                continue
            limit = (graph["maxima"][i]+ROUND-(PAIR*(m-MINIMUM)+1)//2)//PAIR
            step, count = backwards(i, x, limit)
            budgets[limit] += 1
            levels[step] += 1
            visits += count
        record = dict(width=m, prefixes=len(jobs.get(m, ())), profiles=len(rows),
                      exceptions=sum(levels.values()), generated=visits,
                      removed_by_step={str(k):v for k, v in sorted(levels.items())},
                      budgets={str(k):v for k, v in sorted(budgets.items())})
        print(record, flush=True)
        result.append(record)
    check([r["width"] for r in result] == [MINIMUM, *sorted(jobs)], "incomplete final search")
    return dict(neutral=dl.db.digest(dn.REPORT), terminal=dl.db.digest(te.REPORT),
                charge=ROUND, pair=PAIR, graph=graph, final=result)


def verify(folder, read):
    folder.mkdir(parents=True, exist_ok=True)
    tree, graph, jobs = tables(folder, read)
    return finish(tree, graph, jobs, cases(folder, jobs, read))


def proof(write):
    modules = ["DecimalRate"]
    keys = ["normalized", "padding", "projection", "peel", "accumulate", "screened",
            "strict", "integer_rate", "equality", "both_types"]
    kernels = dn.batch.proof_replay
    with TemporaryDirectory() as tmp:
        info = kernels.verify(Path(tmp), modules, ["DecimalRate."+k for k in keys])
    info["sha256"] = kernels.replay.digest(ROOT/"formal/DecimalRate.lean")
    store(ROOT/"results/decimal_rate_lean.json", info, write)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--read", type=Path, help="verify saved scores and searches")
    group.add_argument("--keep", type=Path, help="keep the intermediate files")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        data = verify(args.read or args.keep or Path(tmp), bool(args.read))
    store(REPORT, data, args.write)
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
