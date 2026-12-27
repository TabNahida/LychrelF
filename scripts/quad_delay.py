"""Quaternary minimum growth. Build the finite Lean hints and verify the shortest delay."""
from __future__ import annotations

import argparse
from functools import cache
from math import prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, slow_returns  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT/"results/quad_delay_lean.json"
MODULES = (*slow_returns.MODULES, "SlowRegime", "SlowRate", "QuadCore", "QuadGate", "QuadTree",
           "QuadTable", "QuadLayer", "QuadInside", "QuadTag", "QuadTrap", "QuadLink",
           "QuadFilter", "QuadSharp")
KEYS = ["Quaternary."+key for key in (
    "spread", "sharp", "tail", "nine", "layers", "stuck", "finiteJ", "track", "sound",
    "needed", "Table.start0", "Table.delay0", "Table.exit0", "Step.split", "Row.split", "waiting", "atTwenty")]
DATA = ROOT/"formal/QuadTable.lean"
REPORT = ROOT/"results/quad_delay.json"
TRACES = ROOT/"results/quad_delay.txt"
G = (1, 0, 1, 0, 0, 1, 3)
J = (0, 1, 1, 0, 1, 0, 0)
DEPTHS = (6,)*7+(5, 4, 3, 2)


@cache
def moves(gate, s):
    """Three rows of high outgoing and low incoming bits, then a buffered digit."""
    out = []

    def row(t, pair, bits):
        high, low = gate[2*t:2*t+2]
        carry, right = divmod(pair+low, 4)
        for bit in (0, 1):
            left = pair+bit-4*high
            if 0 <= left < 4:
                tail = bits+(bit, carry)
                if t == 2:
                    out.append((gate[6]+right, tail+(left,)))
                else:
                    row(t+1, left+right, tail)

    row(0, s, ())
    return tuple(out)


@cache
def terminal(gate, d):
    """Return the outgoing digit for empty input (-1), or sum for one digit."""
    for t in range(3):
        a, f = gate[2*t:2*t+2]
        if d < 0:
            if a != f:
                return None
        else:
            bit, d = divmod(2*d+f, 4)
            if a != bit:
                return None
    return gate[6]+max(d, 0)


class Hints:
    """Intern seven children followed by empty and four one-digit flags."""

    def __init__(self):
        self.tree = [(0,)*12, (1,)*12]
        self.ids = {v: i for i, v in enumerate(self.tree)}
        self.bad = self.prefix("6435")
        self.other = self.inverse(self.bad)
        self.guard = self.meet(self.other, self.inverse(self.prefix("3")))
        self.memo = {}

    def fork(self, digits):
        key = tuple(map(int, digits))
        if key not in self.ids:
            self.ids[key] = len(self.tree)
            self.tree.append(key)
        return self.ids[key]

    def prefix(self, s):
        if not s:
            return 1
        tail = self.prefix(s[1:])
        return self.fork(tail if i == int(s[0]) else 0 for i in range(12))

    def inverse(self, i):
        if i < 2:
            return 1-i
        return self.fork(self.inverse(j) for j in self.tree[i])

    def meet(self, i, j):
        if i < 2:
            return j if i else 0
        if j < 2:
            return i if j else 0
        return self.fork(self.meet(a, b) for a, b in zip(self.tree[i], self.tree[j]))

    def end(self, gate, dest, d):
        r = terminal(gate, d)
        if r is None:
            return False
        if d < 0:
            return self.tree[dest][8+r]
        return self.tree[self.tree[dest][r]][7]

    def pred(self, k, source, targets):
        """Overapproximate predecessors. At the depth limit allow every continuation."""
        if not source or not targets:
            return 0
        if not k:
            return 1
        key = k, source, targets
        if key not in self.memo:
            row = self.tree[source]
            result = []
            for s in range(7):
                nxt = {(q, self.tree[b][t]) for p, b in targets
                       for t, q in moves(p, s) if self.tree[b][t]}
                result.append(self.pred(k-1, row[s], tuple(sorted(nxt))))
            for d in range(-1, 4):
                result.append(row[8+d] and any(self.end(p, b, d) for p, b in targets))
            self.memo[key] = self.fork(result)
        return self.memo[key]

    def chain(self, depths, guards):
        target = 1
        rows = []
        for i in reversed(range(len(depths))):
            k = depths[i]
            a = guards[i] if i < len(guards) else 1
            r = self.pred(k, a, ((G, target),))
            rows.append((k, a, target, r))
            target = r
        return rows[::-1]

    def lean(self):
        delay = self.chain(DEPTHS, [self.guard]*10)
        leave = self.chain([4]*6, [self.bad, self.other])
        start = self.chain(DEPTHS, [self.guard]*9)
        check(delay[0][-1] == leave[0][-1] == 0, "incomplete exclusions")
        check(start[0][-1] == self.fork_origin(), "unexpected initial filter")
        lines = ["import QuadTree", "",
                 "/-! Finite prefix tests. Regenerate with scripts/quad_delay.py. -/",
                 "namespace Quaternary.Table", "set_option maxRecDepth 8192",
                 "set_option maxHeartbeats 10000000", "",
                 "def p0 : Tree := .no", "def p1 : Tree := .yes"]
        for i, row in enumerate(self.tree[2:], 2):
            mask = sum(v << j for j, v in enumerate(row[7:]))
            args = " ".join(f"p{j}" for j in row[:7])
            lines.append(f"def p{i} := node {mask} {args}")
        for name, chain in (("delay", delay), ("exit", leave), ("start", start)):
            lines.append("")
            for i, (k, a, b, c) in enumerate(chain):
                lines.append(f"theorem {name}{i} : check {k} G p{a} p{b} p{c}=true := by decide +kernel")
        return "\n".join(lines+["", "end Quaternary.Table", ""])

    def fork_origin(self):
        r = self.fork([0]*5+[1, 1]+[0]*5)
        for s in (4, 2, 4, 3, 6):
            r = self.fork(r if i == s else 0 for i in range(12))
        return r

    def refine(self, depth):
        """A deeper, independent filter for checking the native scan in Python."""
        guards = [self.guard]*9+[self.other]*depth
        for k in range(5, depth+1):
            for i in reversed(range(len(guards))):
                target = guards[i+1] if i+1 < len(guards) else 1
                width = min(k, len(guards)-i+1)
                guards[i] = self.pred(width, guards[i], ((G, target),))
        return guards[0]


def digits(n):
    return "" if n == 0 else digits(n >> 2) + str(n % 4)


FLIP = bytes(int(digits(x).zfill(4)[::-1], 4) for x in range(256))


def add(n):
    """Unpadded base-4 reversal, four digits per byte."""
    width = (n.bit_length()+1)//2
    length = (width+3)//4
    z = n.to_bytes(length, "little").translate(FLIP)
    return n+(int.from_bytes(z, "big") >> (2*(4*length-width)))


def survives(n, width, require_frame=True):
    """Use ordinary integer addition, without any of the C++ fixed-width rows."""
    for i in range(22):
        limit = 1 << (2*(width+i))
        n = add(add(n))
        if n >= limit:
            return False
        n = add(n)
        if n < limit or n >= 4*limit or (i < 8 and n % 64 == 0):
            return False
        if require_frame and (n % 16 or (n >> (2*(width+i-2))) != 19):
            return False
    return True


def trace(n):
    x = n
    d = (x.bit_length()+1)//2
    terms = [n]
    for t in range(66):
        x += int(digits(x)[::-1], 4)
        terms.append(x)
        check(len(digits(x)) == d+(t+1)//3 and digits(x) != digits(x)[::-1], "schedule")
    samples = terms[::3]
    check(all(y % 64 for y in samples[:9]) and samples[9] % 64 == 0, "arrival")
    hits = [i for i in range(21)
            if samples[i+2] == 4*samples[i]+60*4**(d+i-2)]
    check(hits == [20], "affine test")
    return terms


def members(s):
    w = digits(s)
    check(w.startswith("10") and w.endswith("00"), "framing")
    c = w[2:-2]
    sums = [int(x)+int(y) for x, y in zip(c[:len(c)//2], c[::-1])]
    return "".join(map(str, sums)), prod(min(t+1, 7-t) for t in sums)


def continuations(tree, start, m, hi=4, lo=0, depth=0):
    # Expand the backwards filter using place values. The high part
    # starts with the two fixed digits 10. Leading center zeros count.
    if start == 0:
        return
    row = tree[start]
    if 2*depth == m:
        if row[7]:
            yield ((hi << (2*depth)) + lo) << 4
        return
    if 2*depth+1 == m:
        for digit in range(4):
            if row[8+digit]:
                yield (((4*hi + digit) << (2*depth)) + lo) << 4
        return
    for s, child in enumerate(row[:7]):
        if child:
            yield from continuations(tree, child, m, hi*4+max(s-3, 0),
                                     lo+(min(s, 3) << (2*depth)), depth+1)


def independent(hits, full):
    hints = Hints()
    r = hints.fork_origin() if full else hints.refine(9)
    found = []
    count = 0
    for m in range(29):
        for n in continuations(hints.tree, r, m):
            count += 1
            if survives(n, m+4):
                found.append(n)
    check(sorted(found) == sorted(hits), "ordinary-iteration cross-check")
    return count


def report(text):
    table = []
    classes = []
    for line in text.splitlines():
        tag, *s = line.split()
        if tag == "D":
            d, count, weight, early, survivors = map(int, s)
            m = d-4
            check(d == 16+len(table) and d <= 32, "width sequence")
            check(count == 2*7**(m//2-6)*4**(m%2), "class total")
            check(weight == 324*4**(m-12), "input total")
            check(0 <= survivors <= early <= count, "inconsistent survivor counts")
            check(survivors == sum(q["width"] == d for q in classes), "missing survivor")
            table.append(dict(width=d, classes=count, inputs=weight, through_eight=early,
                              survivors=survivors))
        else:
            check(tag == "H", "unknown line")
            d, n, weight = map(int, s)
            code, size = members(n)
            check(len(digits(n)) == d == 32 and size == weight, "witness size")
            check(code.startswith(("634245", "634246")), "wrong six sums")
            left = "".join(str(max(0, int(z)-3)) for z in code)
            right = "".join(str(min(3, int(z))) for z in code[::-1])
            check(digits(n) == "10"+left+right+"00", "non-minimal representative")
            check(survives(n, d), "missing round")
            classes.append(dict(width=d, sums=code, least=n, quaternary=digits(n), inputs=size))
    check(len(table) == 17 and len(classes) == 2, "incomplete census")
    classes.sort(key=lambda item: item["least"])
    x, y = [trace(q["least"]) for q in classes]
    check(x[1] != y[1] and x[2:] == y[2:], "merger")
    return dict(base=4, quaternary_round_steps=3, sharp_delay=9, first_affine_round=20,
                prefix_trees=406, search_rounds=22,
                classes_checked=sum(row["classes"] for row in table),
                inputs_covered=sum(row["inputs"] for row in table),
                minimum_width=32, delayed_inputs_at_minimum=sum(q["inputs"] for q in classes),
                merge_after_two=x[2], witnesses=classes, census=table)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--verify", choices=("refined", "all"),
                    help="recheck by ordinary addition, with nine or six pairs as the initial filter")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.write and not (args.lean or args.search):
        ap.error("--write requires --lean or --search")
    hints = Hints()
    source = hints.lean()
    if args.write and args.lean:
        DATA.write_text(source)
    else:
        check(DATA.read_text() == source, "changed Lean hints")
    if args.search:
        text = subprocess.check_output([args.native/"quad_delay"], text=True)
    else:
        text = TRACES.read_text()
    data = report(text)
    check(len(hints.tree) == data["prefix_trees"], "unexpected tree count")
    if args.verify:
        count = independent([q["least"] for q in data["witnesses"]], args.verify == "all")
        print("Independently checked", count, "classes", flush=True)
    if args.search and args.write:
        TRACES.write_text(text)
    else:
        check(text == TRACES.read_text(), "changed census")
    store(REPORT, data, args.search and args.write)
    print("Verified", data["classes_checked"], "classes,", data["delayed_inputs_at_minimum"],
          "inputs at the minimum width", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
