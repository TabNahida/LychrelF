"""Check finite neutral windows and the change of language at 13 columns.

The Python calculation reads the two ordinary carries from opposite
directions. For upper bounds it extends a layered graph in space, with
the C++ search intervals treated as suggestions only.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_collision as code, decimal_laps as laps  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


LEAN = ROOT/"results/decimal_forcing_lean.json"
MODULES = code.MODULES[:-1]+("CodeChoice", "CodeSharp")
KEYS = tuple("DecimalCoding."+name for name in (
    "arbitrary", "falling", "switch", "separation", "full00", "full01", "full10", "full11",
    "stay0", "stay1", "enter", "leave", "lowSeven", "highSeven", "lowThirteen",
    "highThirteen", "mixedFourteen", "inspect_ok", "make_ok", "one",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS), axioms=["propext", "Quot.sound"])
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)



ENGINE = ROOT/"build/native/decimal_forcing"
WINDOWS = ROOT/"results/decimal_forcing.txt"
REPORT = ROOT/"results/decimal_forcing.json"
FIRST, SECOND = 5305885243292182, 5248738525533459
LOW = (5935502848611793, 5935502848611665)
HIGH = (1026665257, 1026665929)
D = code.signal.D
# Number of additions, columns. An unrestricted low reading starts
# with any active sum. A high test also fixes the first sum.
LIMITS = {"low7": (54, 7), "high7": (52, 7), "low13": (200, 13), "high13": (199, 13),
          "mixed": (264, 14), "rise": (371, 13)}
# Starting sums and the innermost input word for one fewer addition.
WITNESSES = {
    "low7": ((8, 3, 3, 2, 0, 4, 1), 634848970035467),
    "high7": ((8, 4, 9, 5, 1, 4, 5), 704937974693920),
    "low13": ((7, 5, 3, 0, 1, 8, 7, 3, 7, 7, 2, 6, 5),
              2075251655612377301190593357641389786098170610019232382976),
    "high13": ((7, 5, 3, 0, 1, 8, 7, 3, 7, 7, 2, 6, 5),
               1037625827806188650595296678820695873955002786369352237056),
    "mixed": ((2, 0, 6, 3, 0, 6, 1, 9, 9, 9, 2, 5, 4, 5),
              4987540179486074229161165126219073223326978390323283205045763798210784899629056),
}
TWELVE = (
    (2, 0, 6, 12, 9, 18, 10, 13, 11, 6, 9, 4),
    (2, 0, 6, 12, 9, 18, 10, 13, 14, 11, 3, 8),
)
THIRTEEN = (
    (2, 0, 6, 12, 9, 18, 1, 0, 1, 9, 4, 17, 0),
    (2, 0, 6, 12, 9, 18, 1, 0, 8, 0, 9, 17, 6),
    (2, 0, 6, 12, 9, 18, 1, 0, 6, 4, 0, 3, 1),
)
LINKS = (
    (TWELVE, 0, 0, 2956054389502025), (TWELVE, 0, 1, 2956054895882401),
    (TWELVE, 1, 0, 2252946197733769), (TWELVE, 1, 1, 2252946192994609),
    (THIRTEEN, 0, 0, 2766939298484491), (THIRTEEN, 1, 1, 4210197023691008),
    (THIRTEEN, 1, 2, 4210196500733964), (THIRTEEN, 2, 0, 3945120109973771),
)


def digits(value, width=53):
    check(0 <= value < 1 << width, "word out of range")
    return format(value, "0"+str(width)+"b")


def play(q, innermost, n):
    """Ordinary decimal carries, including the final sum test."""
    inputs = digits(innermost, n)
    low, high = "", ""
    check(q and all(0 <= z <= 18 for z in q), "starting sums")
    for i, bit in enumerate(inputs):
        check(q[0] != 9, "inactive first column")
        carry = c = int(q[0] < 9)
        low += str(c)
        a, b = [], []
        for v in q:
            carry, z = divmod(v+carry, 10)
            a.append(z)
        carry = int(bit)
        for j, v in enumerate(reversed(q)):
            if j+1 == len(q) and D[i % 53] == 1:
                high += str(carry)
            carry, z = divmod(v+carry, 10)
            b.append(z)
        check(carry == 1-c, "non-neutral output")
        b.reverse()
        if D[i % 53] == 10:
            b = [9*c]+b[:-1]
        q = tuple(x+y for x, y in zip(a, b, strict=True))
    check(q[0] != 9, "inactive final sum")
    return q, low, high


def check_links():
    check(LOW[0] ^ LOW[1] == 128 and HIGH[1]-HIGH[0] == 32*21, "letter difference")
    seen = []
    for rows, src, dst, mask in LINKS:
        y, low, high = play(rows[src], mask, 53)
        letter = int(src == 1)
        check(y == rows[dst] and (int(low, 2), int(high, 2)) == (LOW[letter], HIGH[letter]),
              "link endpoints or labels")
        seen.append([len(y), src, dst, letter, mask])
    return seen


def readings(which, t):
    """Possible low carries at step t. Each mixed block has a single free bit."""
    r, i = divmod(t, 53)
    if which in ("mixed", "rise"):
        choices = (r-2,) if which == "rise" and r in (2, 3) else (0, 1)
        return sorted({int(digits(LOW[b])[i]) for b in choices})
    return [int(digits(SECOND if which.endswith("7") else FIRST)[i])]


def lower(which):
    q, mask = WITNESSES[which]
    m, width = LIMITS[which]
    n = m-1
    check(len(q) == width, "witness width")
    out, low, high = play(q, mask, n)
    if which.startswith("high"):
        check(q[0] == (7 if width == 13 else 8) and
              (digits(code.REPEAT, 32)*4).startswith(high), "high witness")
    else:
        check(all(int(c) in readings(which, i) for i, c in enumerate(low)), "low witness")
    return dict(start=list(q), end=list(out), input=mask, low=low, high=high)


def possible_high(q, n):
    """All flat bits prescribed. The successor is unique until rejection."""
    graph = []
    bits = code.letters(code.REPEAT)
    for t in range(n):
        i = t % 53
        extension = code.heads(q, D[i]).get(bits[i])
        if extension is None:
            break
        y, gate = extension
        graph.append([(q, y, code.signed(gate))])
        q = y
    return graph


def first_layer(which, n):
    if which.startswith("high"):
        graph = possible_high(8 if which == "high7" else 7, n)
        check(len(graph) == n, "lost prescribed first column")
        return graph
    valid = set(range(19))-{9}
    rows = []
    for t in range(n):
        row = []
        d = D[t % 53]
        for c in readings(which, t):
            table = laps.choices((d, d*c-1, c))
            row.extend((q, y, h) for q in valid for y, h in table[q] if y != 9)
        check(row, "empty first layer")
        rows.append(row)
        valid = {y for q, y, h in row}
    for t in reversed(range(n)):
        rows[t] = [arc for arc in rows[t] if arc[1] in valid]
        valid = {q for q, y, h in rows[t]}
    return rows


def upper(which, windows):
    """At each lift the verifier drops constraints only after its reachability passes."""
    n, columns, *boundaries = windows
    check((n, columns) == LIMITS[which] and len(boundaries) == 2*columns-2, "wrong dimensions")
    graph = first_layer(which, n)
    lo, hi = boundaries[:2]
    check(0 <= lo < hi <= n, "first window")
    graph = graph[lo:hi]
    edges = [sum(map(len, graph))]
    for j in range(2, len(boundaries), 2):
        a, b = boundaries[j:j+2]
        check(lo <= a < b <= hi, "window outside parent")
        graph = laps.lift(graph, a-lo, b-lo)
        check(graph is not None, "unexpected earlier exclusion")
        edges.append(sum(map(len, graph)))
        lo, hi = a, b
    check(laps.lift(graph, 0, len(graph)) is None, "nonempty final strip")
    return dict(steps=n, width=columns, edges=edges)


def verify(native=False):
    raw = WINDOWS.read_text()
    if native:
        check(raw == subprocess.check_output([str(ENGINE)], text=True), "native windows")
    layers = {}
    for line in raw.splitlines():
        name, *values = line.split()
        check(name in LIMITS and name not in layers, "unknown or duplicate test")
        layers[name] = upper(name, list(map(int, values)))
    check(layers.keys() == LIMITS.keys(), "missing test")
    survive = {q: len(possible_high(q, 199)) for q in range(19) if q != 9}
    check({q for q, t in survive.items() if t > 112} == {7, 8}, "first-sum filter")
    return dict(growth=code.GROWTH, periodic=[FIRST, SECOND], high=code.REPEAT,
                switches=[list(LOW), list(HIGH)], transitions=check_links(),
                upper=layers, lower={w: lower(w) for w in WITNESSES},
                lengths=[[q, t] for q, t in survive.items()])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--native", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    store(REPORT, verify(args.native), args.write)
    print("Verified the five finite thresholds and the 12, 13, 14-column classification.",
          flush=True)
    if args.lean:
        with TemporaryDirectory() as work:
            replay(args.write, Path(work))


if __name__ == "__main__":
    main()
