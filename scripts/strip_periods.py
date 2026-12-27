"""Verify the paired-period theorem, ternary partition and literal integer examples."""
from __future__ import annotations

import argparse
from functools import cache
from itertools import product
from math import gcd, lcm
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = ("CodedLychrel", "Overlap", "RibbonCore", "RibbonLarge", "RibbonTriples",
           "RibbonMasks", "RibbonAlternating", "RibbonTable", "RibbonPulse",
           "RibbonObstruction", "RibbonBuild", "RibbonWindow", "RibbonFinite", "RibbonEmbed")
KEYS = ["Ribbon."+name for name in (
    "Window.finite", "Embed.realize", "Embed.actual", "Window.bound", "Window.common",
    "characterize", "Build.make", "sharedFactor", "obstruction", "large", "catalogue",
    "simpleCases", "sameEight", "noPulse", "sameGap")]
LEAN = ROOT/"results/strip_periods_lean.json"
REPORT = ROOT/"results/strip_periods.json"
TABLE = ROOT/"formal/RibbonTable.lean"

TRIPLES = frozenset(range(27))


def digits(i):
    return i//9, i//3 % 3, i % 3


def compatible(x, y):
    """Try all four combinations of actual low incoming and high outgoing carries."""
    for a, d in product(range(2), repeat=2):
        for h, comp in zip(digits(x), digits(y)):
            low = 2-comp
            c, e = divmod(h-low+3*d+a, 3)
            q = low+3*c-a
            if not (0 <= c <= 1 and e <= 1 and 0 <= q <= 4):
                break
            a, d = c, e
        else:
            return True
    return False


RIGHT = [frozenset(y for y in TRIPLES if compatible(x, y)) for x in range(27)]
LEFT = [frozenset(x for x in TRIPLES if y in RIGHT[x]) for y in range(27)]


def mask(s):
    return sum(1 << x for x in s)


def triples(text):
    return frozenset(int(item, 3) for item in text.split())


PULSE = triples("012 101 110 111 121 211")
REVERSE = triples("011 101 111 112 121 210")
ALT = triples("010 101")
ROT = triples("012 101 121 210")


def finish(left, right):
    if not left:
        return "exact l.impossible.elim"
    if not right:
        return "exact r.impossible.elim"
    if left <= ALT:
        return "exact .inl (Within.widen p.dx l (by decide +kernel))"
    if right <= ALT:
        return "exact .inr (.inl (Within.widen p.dy r (by decide +kernel)))"
    pair = "⟨Within.widen p.dx l (by decide +kernel), Within.widen p.dy r (by decide +kernel)⟩"
    for words, start, end in ((ROT, ".inl ", ""), (PULSE, ".inr (.inl ", ")"),
                              (REVERSE, ".inr (.inr ", ")")):
        if left <= words and right <= words:
            return "exact .inr (.inr ("+start+pair+end+"))"
    return None


@cache
def component(allowed, start):
    def reach(forward):
        seen = {start}
        todo = [start]
        while todo:
            x = todo.pop()
            for d in range(3):
                y = x % 9*3+d if forward else x//3+9*d
                if y in allowed and y not in seen:
                    seen.add(y)
                    todo.append(y)
        return frozenset(seen)

    if start not in allowed:
        return frozenset([start]), frozenset()
    forward = reach(True)
    both = forward & reach(False)
    # An anchor starts with a zero followed by a nonzero, so it has no self-loop.
    return forward, both if len(both) > 1 else frozenset()


def proof(a, b):
    """Each branch removes one of two triples that cannot coexist."""
    name = f"proof{a}{b}"
    out = [f"theorem {name} (p : Panel X Y u v {a} {b}) : Patterns X Y := by"]
    if b not in RIGHT[a]:
        out.extend([f"  have d : possible {a} {b}=false := by decide +kernel",
                    "  have g := p.fit.possible p.dx p.dy p.hx p.hy",
                    "  simp [d] at g"])
        return out

    @cache
    def best(left, right):
        if finish(left, right):
            return 1, None
        options = {}
        for x in sorted(left):
            for y in sorted(right-RIGHT[x]):
                _, l = component(left-{x}, a)
                _, r = component(right-{y}, b)
                options.setdefault((l, r), (x, y))

        def rank(pair):
            l, r = pair
            solved = int(bool(finish(l, right)))+int(bool(finish(left, r)))
            return -solved, len(l)*len(r)

        candidates = [(1+best(l, right)[0]+best(left, r)[0], options[l, r])
                      for l, r in sorted(options, key=rank)[:3]]
        return min(candidates)

    def emit(left, right, indent):
        final = finish(left, right)
        if final:
            out.append(indent+final)
            return
        x, y = best(left, right)[1]
        f, l = component(left-{x}, a)
        g, r = component(right-{y}, b)
        out.extend([indent+f"apply p.branch l r {x} {y} {mask(f)} {mask(l)} {mask(g)} {mask(r)}",
                    indent+"  (by decide +kernel) (by decide +kernel) (by decide +kernel)",
                    indent+"· intro l"])
        emit(l, right, indent+"  ")
        out.append(indent+"· intro r")
        emit(left, r, indent+"  ")

    left0 = LEFT[b]
    right0 = RIGHT[a]
    f, l = component(left0, a)
    g, r = component(right0, b)
    if l or not r:
        out.append(f"  have r := p.right {mask(right0)} {mask(g)} {mask(r)} (by decide +kernel) (by decide +kernel)")
    if r or not l:
        out.append(f"  have l := p.left {mask(left0)} {mask(f)} {mask(l)} (by decide +kernel) (by decide +kernel)")
    emit(l, r, "  ")
    return out


def table():
    out = ["import RibbonMasks", "",
           "/-! Regenerate the finite support cases with scripts/strip_periods.py. -/",
           "namespace Ribbon", "open Overlap", "set_option maxRecDepth 8192",
           "set_option maxHeartbeats 20000000", "variable {X Y : Word} {u v : Nat}", ""]
    for a, b in product(range(3, 9), repeat=2):
        out.extend(proof(a, b)+[""])
    out.extend([
        "theorem catalogue (hu : 0<u) (hv : 0<v) (px : Period X u) (py : Period Y v)",
        "    (dx : Digits 3 X) (dy : Digits 3 Y) (nx : ¬FlatWord X) (ny : ¬FlatWord Y)",
        "    (xx : ∃ i,X i=0) (yy : ∃ i,Y i=0) (h : Windows X Y 3) : Patterns X Y := by",
        "  obtain ⟨a,ha,ea⟩ := anchor hu px nx dx xx",
        "  obtain ⟨b,hb,eb⟩ := anchor hv py ny dy yy",
        "  have p : Panel X Y u v a b := ⟨hu,hv,px,py,dx,dy,ha,hb,h⟩",
        "  rcases ea with rfl|rfl|rfl|rfl|rfl|rfl <;>",
        "    rcases eb with rfl|rfl|rfl|rfl|rfl|rfl"])
    out.extend(f"  · exact proof{a}{b} p" for a, b in product(range(3, 9), repeat=2))
    out.extend(["", "#print axioms catalogue", "end Ribbon", ""])
    return "\n".join(out)


def threshold(u, v):
    return u*v + 2*(u//gcd(u, 2) + v//gcd(v, 2) - 1)


def primitive(word):
    return len(word) > 1 and all(word[i:]+word[:i] != word for i in range(1, len(word)))


def build(u, v):
    """One low period, one high period and the two entering boundary carries."""
    check(min(u, v) >= 2 and gcd(u, v) > 1, "need a common factor")

    def p(i):
        return int(u > 2 and i % u == 0)

    def q(i):
        return int(v > 2 and (i+1) % v == 0)

    def z(i):
        return i % 2 if u == 2 else 1-i % 2 if v == 2 else 1

    low = tuple(z(i)+p(i)-p(i+2) for i in range(u))
    high = tuple(z(i)+q(i+2)-q(i) for i in range(v))
    return low, high, (p(0)+q(0), p(1)+q(1))


def trace(b, low, high, start, m):
    """Solve the two column equations. A state has at most one successor."""
    a, d = start
    sums = []
    for i in range(m):
        x, y = low[i % len(low)], high[i % len(high)]
        c, e = divmod(y+b*d+a-x, b)
        s = x+b*c-a
        if not (0 <= c <= 1 and e <= 1 and 0 <= s <= 2*b-2):
            return None
        sums.append(s)
        a, d = c, e
    return tuple(sums), (a, d)


def value(b, word):
    n = 0
    for digit in word:
        check(0 <= digit < b, "bad digit")
        n = b*n+digit
    return n


def digits(b, n):
    out = []
    while n:
        n, d = divmod(n, b)
        out.append(d)
    return tuple(reversed(out))


def integer(b, low, high, start, m, *, cycle=True):
    """Split each sum, add two outer guards and a middle pair, then use integers."""
    check(b >= 2 and m > 0 and 1+start[0] < b, "guard overflow")
    check(primitive(low) and primitive(high), "nonprimitive output")
    check(all(0 <= d < b for d in low+high), "outside base")
    if cycle:
        period = trace(b, low, high, start, lcm(len(low), len(high)))
        check(period and period[1] == start, "carry path does not close")
    walk = trace(b, low, high, start, m)
    check(walk, "no admissible carry path")
    sums, (c, d) = walk
    a, f = start
    totals = (1, b*a)+sums+(b*d,)
    left = tuple(min(s, b-1) for s in totals)
    right = tuple(s-x for s, x in zip(totals, left))
    word = left+right[::-1]
    n = value(b, word)
    check(digits(b, n) == word, "input normalization")
    out = digits(b, n+value(b, word[::-1]))
    x = tuple(low[i % len(low)] for i in range(m))
    y = tuple(high[i % len(high)] for i in range(m))
    check(out == (1+a, f)+y+(d, c)+x[::-1]+(0, 1), "literal output")
    return word, out


def example(b, low, high, start, m, *, cycle=True):
    def show(word):
        return "".join(str(d) for d in word)

    check(b <= 10, "one character per digit")
    word, out = integer(b, low, high, start, m, cycle=cycle)
    return dict(base=b, low=show(low), high=show(high), pairs=m,
                carry_cycle=cycle, input=show(word), output=show(out))


def report(text):
    check(text == table(), "ternary partition differs")
    examples = [example(10, *build(6, 10), 32),
                example(3, *build(2, 8), 16),
                example(2, (0, 0, 1), (0, 1), (0, 1), 12),
                example(4, (2, 1, 1), (1, 1, 1, 2, 2), (1, 0),
                        threshold(3, 5)-1, cycle=False)]
    return dict(ternary=dict(anchors=36, branches=text.count("apply p.branch"),
                             compatible_pairs=sum(map(len, RIGHT))),
                examples=examples)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--lean", action="store_true")
    args = ap.parse_args()
    if args.write:
        TABLE.write_text(table())
    data = report(TABLE.read_text())
    store(REPORT, data, args.write)
    print("Verified ternary cases and", len(data["examples"]), "integer examples", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
