"""Tighter quaternary layer bounds. Generate short interpolants for the Lean checker."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import quad_delay as q, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


# At time R[n] the first n opposite sums are all three.
R = (0, 9, 11, 14)
NAMES = ("noneYet", "firstBound", "twoByEleven", "threeByFourteen")
MODULE = {2: "QuadSecond", 3: "QuadThird"}
DEPTH = {2: [6, 8, 8]+[9]*7+[7, 5, 4, 3],
         3: [6]+[8]*14+[7, 6, 5, 4]}


class Interpolants(q.Hints):
    def __init__(self):
        super().__init__()
        self.images = {}
        self.picked = {}
        self.guards = [self.guard]
        for _ in range(1, len(R)-1):
            row = list(self.tree[self.guard])
            row[3] = self.guards[-1]
            self.guards.append(self.fork(row))

    def image(self, k, states, empty=False):
        """Overapproximate reachable outputs, only to depth k."""
        if not states and not empty:
            return 0
        if not k:
            return 1
        key = k, states, empty
        if key in self.images:
            return self.images[key]
        go = [set() for _ in range(7)]
        end = [int(empty), 0, 0, 0, 0]
        accept_empty = [False]*7
        for gate, p in states:
            row = self.tree[p]
            for d in range(-1, 4):
                if not row[8+d]:
                    continue
                out = q.terminal(gate, d)
                if out is None:
                    continue
                if d < 0:
                    end[out+1] = 1
                else:
                    accept_empty[out] = True
            for s, child in enumerate(row[:7]):
                if child:
                    for out, nxt in q.moves(gate, s):
                        go[out].add((nxt, child))
        links = [self.image(k-1, tuple(sorted(v)), a) for v, a in zip(go, accept_empty)]
        root = self.fork(links+end)
        self.images[key] = root
        return root

    def separate(self, need, avoid):
        """Admit every required word, reject all reachable words. Stop as early as possible."""
        if not avoid:
            return 1
        if not need:
            return 0
        check(min(need, avoid) >= 2, "overlapping languages")
        key = need, avoid
        if key not in self.picked:
            self.picked[key] = self.fork(self.separate(a, b) for a, b in
                                         zip(self.tree[need], self.tree[avoid]))
        return self.picked[key]

    def build(self, n):
        # If the nth layer is absent at R[n], then at round i a prefix
        # of length j is impossible whenever i+R[n-j] <= R[n].
        depths = DEPTH[n]
        guesses = [next(j for j in range(1, n+1) if i+R[n-j] <= R[n])
                   if i <= R[n] else 0 for i in range(len(depths))]
        conditions = [self.guards[j-1] if j else 1 for j in guesses]
        live = [1]
        for k, g in zip(depths, conditions):
            v = self.meet(live[-1], g)
            live.append(self.image(k, ((q.G, v),)))
        check(live[-1] == 0, "forward exclusion failed")
        target = 1
        rows = []
        for i in reversed(range(len(depths))):
            k, g = depths[i], conditions[i]
            need = self.pred(k, g, ((q.G, target),))
            out = self.separate(need, live[i])
            rows.append((i, k, guesses[i], target, out))
            target = out
        check(target == 0, "unexpected initial language")
        return rows

    def lean_bound(self, n):
        return self.render(n, self.build(n), MODULE, NAMES, R, "quad_layers", 20000000)

    def render(self, n, rows, modules, names, deadlines, script, budget):
        module = modules.get(n-1, "QuadPeel")
        folder = modules[n][4:]
        lines = ["import "+module, "",
                 "/-! Prefix implications. Rebuild with scripts/"+script+".py. -/",
                 "namespace Quaternary", "namespace "+folder, "set_option maxRecDepth 8192",
                 "set_option maxHeartbeats "+str(budget), "",
                 "def p0 : Tree := .no", "def p1 : Tree := .yes"]
        index = {0: "p0", 1: "p1"}

        def name(p):
            if p not in index:
                row = self.tree[p]
                mask = sum(v << i for i, v in enumerate(row[7:]))
                children = " ".join(name(v) for v in row[:7])
                index[p] = "p"+str(len(index))
                lines.append(f"def {index[p]} := node {mask} {children}")
            return index[p]

        checks = []
        proof = []
        for i, k, j, dest, src in rows:
            tree = f"(guard {j})" if j else "p1"
            check_def = f"theorem c{i} : check {k} G {tree} {name(dest)} {name(src)}=true :="
            checks.extend([check_def, "  by decide +kernel"])
            arg = f"(block {n-j} {j} {names[n-j]} h e {i} (by decide))" if j else "(always _)"
            rhs = f"r{i+1}" if dest != 1 else "(always _)"
            proof.append(f"  have r{i} := sound c{i} (h {i}) {arg} {rhs}")
        end = ["", "end "+folder, "open "+folder+" in",
               f"theorem {names[n]} : Bound {n} {deadlines[n]} := by", "  intro w h",
               "  apply Classical.byContradiction", "  intro e"]
        lines += [""]+checks+end+proof+["  exact never _ r0", "",
                                        "#print axioms "+names[n], "end Quaternary", ""]
        return "\n".join(lines)


LEAN = ROOT/"results/quad_layers_lean.json"
MODULES = (*q.MODULES[:-2], "QuadPeel", "QuadSecond", "QuadThird", "QuadArrival", "QuadFloor")
KEYS = ["Quaternary."+key for key in (
    "thirdSharp", "firstTime", "liftLayer", "pairTest", "literal", "repeated", "secondSharp", "secondExample", "dueBound", "grows",
    "twoByEleven", "threeByFourteen", "firstBound", "Bound.thenHas", "Bound.add",
    "noLayers", "actual", "enter", "divisible", "sound")]
LIMIT = {2: 38, 3: 48}
REPORT = ROOT/"results/quad_layers.json"
TRACES = ROOT/"results/quad_layers.txt"


def layer_count(word):
    middle = word[2:-2]
    r = 0
    while r < len(middle)//2 and middle[r] == "3" and middle[-1-r] == "0":
        r += 1
    return r


def orbit(w):
    """Only ordinary addition on unpadded positive integers."""
    n = int(w, 4)
    check(q.digits(n) == w and w.startswith("10") and w.endswith("00"), "framing")
    terms, arrivals, hits = [], [], []
    for t in range(91):
        s = q.digits(n)
        check(len(s) == len(w)+t//3, "wrong width schedule")
        check(s != s[::-1], "unexpected palindrome")
        if t % 3 == 0:
            check(s.startswith("10") and s.endswith("00"), "lost frame")
            arrivals.append(layer_count(s))
            if t >= 6 and n == 4*terms[t-6]+60*4**(len(s)-4):
                hits.append((t-6)//3)
        terms.append(n)
        n += int(s[::-1], 4)
    check(hits and hits == list(range(hits[0], 29)), "missing affine tail")
    return terms, [next(i for i, c in enumerate(arrivals) if c >= j) for j in range(1, 4)], hits[0]


def signatures(text):
    result = {k: [] for k in LIMIT}
    counts = {k: [] for k in LIMIT}
    for line in text.splitlines():
        tag, key, size, *data = line.split()
        k, d = int(key), int(size)
        check(k in LIMIT and 4 <= d <= LIMIT[k], "range")
        if tag == "D":
            tested, possible, hits = map(int, data)
            check(0 <= possible <= tested and hits >= 0, "candidate totals")
            check(d == len(counts[k])+4 and (hits > 0) == (d == LIMIT[k]), "minimum")
            counts[k].append((tested, possible, hits))
        else:
            check(tag == "H" and len(counts[k]) == d-3, "unexpected record")
            w, weight = data
            code, size = q.members(int(w, 4))
            check(len(w) == d == LIMIT[k] and int(weight) == size, "multiplicity")
            left = "".join(str(max(0, int(x)-3)) for x in code)
            right = "".join(str(min(3, int(x))) for x in code[::-1])
            check(w == "10"+left+right+"00", "non-minimal split")
            result[k].append((w, size))
    for k in LIMIT:
        check(len(counts[k]) == LIMIT[k]-3 and len(result[k]) == counts[k][-1][2], "missing rows")
        check(result[k] == sorted(set(result[k])), "duplicate or unsorted rows")
    return result, counts


def report(text):
    groups, counts = signatures(text)
    summary = []
    for k, group in groups.items():
        branches, waits, first = zip(*(orbit(w) for w, _ in group))
        check(len(set(map(tuple, waits))) == 1 and waits[0][k-1] == R[k], "wrong arrival")
        check(len(set(first)) == 1, "inconsistent entry")
        merge = next(i for i in range(len(branches[0])) if len({row[i] for row in branches}) == 1)
        summary.append(dict(layer=k, delay=R[k], width=LIMIT[k], classes=len(group),
                            inputs=sum(t for _, t in group), least=int(group[0][0], 4),
                            quaternary=group[0][0], first_three=waits[0], affine_round=first[0],
                            merge_step=merge, merge_value=branches[0][merge],
                            projected_signatures=sum(v[0] for v in counts[k])))
    return dict(base=4, schedule="001", through_layer_three=list(R[1:]), shortest=summary)


class Reference(Interpolants):
    """Check all widths together. The sweeps keep arbitrary extensions at their depth limits."""

    def __init__(self):
        self.meets = {}
        super().__init__()

    def meet(self, a, b):
        if a < 2 or b < 2 or a == b:
            return 0 if not a or not b else (b if a == 1 else a)
        if (a, b) not in self.meets:
            self.meets[a, b] = super().meet(a, b)
        return self.meets[a, b]

    def bounded(self, m):
        if m < 0:
            return 0
        return self.fork([self.bounded(m-2)]*7+[1]+[int(m > 0)]*4)

    def projection(self, k):
        # No kth layer at R[k]-1. Start by testing just eight sums.
        tau = R[k]
        cuts = [next(j for j in range(1, k+1) if i+R[k-j] < tau)
                for i in range(tau)]
        rows = self.chain([8]*tau+[7, 6, 5, 4, 3, 2], [self.guards[j-1] for j in cuts])
        safe = self.meet(self.other, self.inverse(self.prefix("36435")))
        live = [r[-1] for r in rows]+[safe]*(20-len(rows))
        width = self.bounded(LIMIT[k]-4)
        for depth in range(7, 18 if k == 2 else 22):
            live[0] = self.meet(width, live[0])
            caps = [min(depth, max(11, 23-i)) for i in range(len(live)-1)]
            for i, cap in enumerate(caps):
                reached = self.image(cap, ((q.G, live[i]),))
                live[i+1] = self.meet(live[i+1], reached)
            for i in reversed(range(len(caps))):
                live[i] = self.pred(caps[i], live[i], ((q.G, live[i+1]),))
            if len(self.images)+len(self.memo)+len(self.meets) > 700000:
                self.images.clear()
                self.memo.clear()
                self.meets.clear()
        return live[1]


def candidate(n, d, k):
    """n is a representative of the first sample. All later integers are literal."""
    scale = 4**d
    for j in range(2, 33):
        middle = q.add(q.add(n))
        if middle >= scale:
            return False
        n = q.add(middle)
        if n % 16 or (n << 4)//scale != 19:
            return False
        if j == R[k]-1 and n % 4**(k+2) == 0 and n*4**(k+1)//scale == 5*4**k-1:
            return False
        scale *= 4
    return True


def incoming(n):
    """Invert one step on a signature, including a possible unpaired middle digit."""
    word = q.digits(n)[2:-2]
    sums = [int(a)+int(b) for a, b in zip(word, word[::-1])]
    pairs = (len(word)-1)//2

    def visit(i, gate, left, right):
        if i == pairs:
            if len(word) % 2:
                if q.terminal(gate, -1) == int(word[i]):
                    yield left+right
            else:
                for digit in range(4):
                    if q.terminal(gate, digit) == sums[i]:
                        yield left+str(digit)+right
            return
        for s in range(7):
            for t, nxt in q.moves(gate, s):
                if t == sums[i]:
                    yield from visit(i+1, nxt, left+str(max(s-3, 0)), str(min(s, 3))+right)

    yield from visit(0, q.G, "10", "00")


def independent(k, expected):
    ref = Reference()
    root = ref.projection(k)
    ref.images.clear()
    ref.memo.clear()
    ref.meets.clear()
    found = []
    total = 0
    for m in range(1, LIMIT[k]-2):
        for n in q.continuations(ref.tree, root, m):
            total += 1
            if candidate(n, m+4, k):
                for w in incoming(n):
                    found.append((w, q.members(int(w, 4))[1]))
    check(sorted(found) == expected, "independent projection or ordinary-addition discrepancy")
    return total


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true", help="run both native projections")
    ap.add_argument("--independent", action="store_true", help="redo the census in Python")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.write and not (args.lean or args.search):
        ap.error("--write requires --lean or --search")
    for k, module in MODULE.items():
        path = ROOT/"formal"/(module+".lean")
        source = Interpolants().lean_bound(k)
        if args.lean and args.write:
            path.write_text(source)
        else:
            check(path.read_text() == source, "changed "+module)
    if args.search:
        cmd = [args.native/"quad_layers"]
        text = subprocess.check_output(cmd, text=True)
        audit = subprocess.check_output(cmd+["audit"], text=True)
        check(signatures(audit)[0] == signatures(text)[0], "native projections disagree")
    else:
        text = TRACES.read_text()
    data = report(text)
    if args.independent:
        for k, rows in signatures(text)[0].items():
            print("Layer", k, "checked", independent(k, rows), "signatures", flush=True)
    if args.search and args.write:
        TRACES.write_text(text)
    else:
        check(text == TRACES.read_text(), "changed layer counts")
    store(REPORT, data, args.search and args.write)
    print("Verified", [r["inputs"] for r in data["shortest"]], flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
