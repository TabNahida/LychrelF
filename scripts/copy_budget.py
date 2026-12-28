"""Decimal copying with arbitrary middle data. See docs/copy-budget.md.

The two input tables are certificates. Python checks every projected edge,
reconstructs all witnesses and compares the packed Lean constants. C++ can
independently solve the uncompressed product and rediscover the two cycles.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/copy_budget.json"
LEAN = ROOT / "results/copy_budget_lean.json"
MODULES = tuple((
    "CodedLychrel EndpointGrowth DyadicGrowth Ordinary MiddleDigits MiddleFlat "
    "MiddleGrowth MiddleDefect MiddleBound MaximumWord MaximumFactor MaximumTime "
    "MaximumSplit MaximumCross GuardColumns GuardStep GuardReference GuardTime "
    "GuardFirst GuardCopy HexLiteral CopyPrice CopyColumns CopyStep CopyBudget "
    "CopyPattern CopyRows CopyBuild CopyRepeat CopySharp"
).split())
KEYS = ["Guard.Budget."+k for k in (
    "allowed", "copies", "avoids", "copies196", "Pattern.Ready.travel",
    "Pattern.Ready.collision", "arbitrarilyLong", "exactRate")]
CLASSES = ROOT / "results/copy_classes.txt"
CYCLES = ROOT / "results/copy_cycles.txt"
ALPHABET = "abcdefghijklmnopqrstuvwxyzAB"
N, M = 25, 28


def read_groups(path, shapes):
    out = []
    for rows, (n, m) in zip(path.read_text().strip().split("\n\n"), shapes, strict=True):
        group = rows.split()
        check(len(group) == n and all(len(line) == m for line in group), "shape of "+path.name)
        out.append([[ALPHABET.index(c) for c in word] for word in group])
    return out


def literal(name):
    source = (ROOT / "formal" / name).with_suffix(".lean").read_text()
    return {a: int(b, 16) for a, b in re.findall(r'def (\w+) : Nat := bigHex% "([a-f0-9]+)"', source)}


def packed(values, width):
    return sum(x << (i*width) for i, x in enumerate(values))


def image(q, bit, gain=None):
    """Use ordinary decimal expansions. Force the indicated high shift in
    the center when the exterior grows. Otherwise an overflow pads both ends.
    """
    n = len(q)
    high = bit + sum(v*10**(n-1-j) for j, v in enumerate(q))
    low = sum(v*10**j for j, v in enumerate(q))
    cost = int(bool(gain) or high >= 10**n)
    hi = str(high).zfill(n+cost)[:n]
    lo = str(low).zfill(n)[::-1]
    if gain == 0 and cost:
        lo = "0"+lo
    return tuple(int(a)+int(b) for a, b in zip(hi, lo)), cost


def index(q, reference):
    return q[0]-int(reference)+(19-int(reference))*sum(a*19**i for i, a in enumerate(q[1:]))


def partitions():
    reference, middle = read_groups(CLASSES, ((19, 18), (19, 361)))
    r, v = sum(reference, []), sum(middle, [])
    check(set(r) == set(range(N)) and set(v) == set(range(M)), "class indices")
    left, right = [set(), set()], [set(), set()]
    for j, x in enumerate(r):
        for bit in (0, 1):
            w, e = image((j % 18+1, j // 18), bit)
            check(0 < w[0] <= 18, "leading sum")
            left[e].add((x, r[index(w, True)]))
    for j, y in enumerate(v):
        for e in (0, 1):
            for bit in (0, 1):
                w, d = image((j % 19, j // 19 % 19, j // 361), bit, e)
                right[e].add((y, v[index(w, False)], d))
    return r, v, left, right


def prices(left, right):
    edges = [(M*x+y, M*u+z, d) for e in (0, 1) for x, u in left[e] for y, z, d in right[e]]
    p = [0]*(N*M)
    for _ in range(11*len(p)+1):
        old = p.copy()
        for a, b, d in edges:
            p[a] = max(p[a], p[b]+5*d-3)
        check(max(p) <= 10, "price above ten")
        if p == old:
            break
    check(all(5*d+p[b] <= 3+p[a] for a, b, d in edges), "invalid price")
    return p, len(edges)


def upper():
    r, v, left, right = partitions()
    p, total = prices(left, right)
    data = dict(outer=packed(r, 5), middle=packed(v, 5), rank=packed(p, 4),
                outerSteps=sum(1 << (u+N*(x+N*e)) for e in (0, 1) for x, u in left[e]),
                middleSteps=sum(1 << (z+M*(y+M*(e+2*d))) for e in (0, 1) for y, z, d in right[e]))
    check(data == literal("CopyPrice"), "price certificate differs from Lean")
    key = M*r[index((7, 18), True)]
    return dict(raw_states=len(r)*len(v), raw_edges=4*len(r)*len(v), classes=[N, M],
                outer_edges=sum(map(len, left)), middle_edges=sum(map(len, right)),
                inequalities=total, maximum=max(p), maximum_196=max(p[key:key+M]))


def check_cycle(rows, start, period, middle):
    """Recover both carry fields from the sums alone. Inspect two laps
    including the seam, without assuming that a carry is periodic.
    """
    size = start+period
    check(all(len(w) == size and max(w) <= 18 for w in rows), "cycle digits")
    bits = []
    for i, word in enumerate(rows):
        check(word[0] > 0, "lost leading pair")
        q = word+word[start:]*3
        check(not any(q[j:j+3] == [9]*3 for j in range(size)), "ambiguous high carry")
        high, low = [0]*(len(q)+1), [0]*(len(q)+1)
        for j in reversed(range(len(q))):
            high[j] = (q[j]+high[j+1])//10
        for j, a in enumerate(q):
            low[j+1] = (a+low[j])//10
        for field in (low, high):
            check(field[start:size] == field[size:size+period], "nonperiodic carry")
        bits.extend(q[j]+(low[j] << 5)+(high[j] << 6) for j in range(size))
        gain, extra = i % 2, int(middle and i == 0)
        check((max(gain, high[0]) == gain+extra if middle else high[0] == gain), "shift")
        left = [(a+high[j+1]) % 10 for j, a in enumerate(q)]
        right = [(a+low[j]) % 10 for j, a in enumerate(q)]
        if gain+extra:
            left.insert(0, high[0])
        if extra:
            right.insert(0, 0)
        nxt = rows[(i+1) % len(rows)]
        check([a+b for a, b in zip(left, right)][:size+period] == nxt+nxt[start:], "next row")
    return packed(bits, 7)


def templates():
    x, v = read_groups(CYCLES, ((8, 59), (10, 43)))
    check(literal("CopyPattern") == dict(refTable=check_cycle(x, 39, 20, False),
                                         midTable=check_cycle(v, 25, 18, True)), "cycle certificate")
    return x, v


def spell(row, start, width):
    loop = row[start:]
    pairs = (row+loop*((width+len(loop)-1)//len(loop)))[:width]
    return ("".join(str(min(9, a)) for a in pairs)
            + "".join(str(max(0, a-9)) for a in reversed(pairs)))


def collision(a, b, k, steps):
    word = a+"0"*k+b+"0"*k+a
    check(len(word) <= 3600, "choose a smaller literal check")
    for i in range(steps+1):
        if not (word.startswith(a) and word.endswith(a)):
            return i
        a = str(int(a)+int(a[::-1]))
        word = str(int(word)+int(word[::-1]))
    return None


def lower():
    x, v = templates()
    check(collision("9", "99", 4, 5) == 5 and collision("9", "99", 5, 5) is None,
          "wrong additive example")
    examples = []
    for m in (1, 2, 3, 4, 10, 16):
        a, b = spell(x[0], 39, 30*m), spell(v[0], 25, 30*m)
        check(collision(a, b, 6*m-1, 10*m) == 10*m, "missed collision")
        check(collision(a, b, 6*m, 10*m) is None, "early collision")
        examples.append(dict(steps=10*m, outer_digits=len(a), middle_digits=len(b),
                             last_insufficient_padding=6*m-1, digits=192*m-2))
    return dict(reference=[8, 39, 20], center=[10, 25, 18], examples=examples)


def native():
    def run(*args):
        return subprocess.check_output([ROOT/"build/native/copy_budget", *args], text=True)
    check(run("price").split() == ["2345778", "9383112", "48", "10"], "uncompressed upper")
    for body, (kind, word, prefix) in zip(CYCLES.read_text().strip().split("\n\n"), (
        ("outer", "01010101", "39 20"), ("middle", "2101010101", "25 18"),
    ), strict=True):
        check(run(kind, word).strip() == prefix+"\n"+body, "cycle search")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--search", action="store_true")
    p.add_argument("--lean", action="store_true")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    if args.search:
        native()
    store(REPORT, dict(upper=upper(), lower=lower()), args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        inputs = [Path("formal")/(name+".lean") for name in MODULES]
        proof["inputs"] = {str(p): proof_replay.replay.digest(ROOT/p) for p in inputs}
        store(LEAN, proof, args.write)
    print("Checked the sharp coefficient 3/5 and sharp additive constant 2.")


if __name__ == "__main__":
    main()
