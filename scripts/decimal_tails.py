"""Eight-step decimal exteriors with four uncertain pairs.

Build the unquotiented time circuits in Python, solve the product in
C++, then replay minimizing examples by whole decimal additions.
"""
from __future__ import annotations

import argparse
from functools import cache
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_streams as s, decimal_bounds as db  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_tails.json"
PARAMS = {"extendible": (50, 5, 22), "finite": (77, 5, 22), "large_component": (180, 61, 312)}


def exterior(mode):
    g = s.radial(s.EIGHT) if mode == "finite" else s.live_graph(s.EIGHT)[0]
    if mode == "large_component":
        small = set().union(*(a for a in s.components(g) if len(a) == 20))
        g, _ = s.trim({u: [v for v in vs if v not in small]
                       for u, vs in g.items() if u not in small})
        check([len(a) for a in s.components(g)] == [1056], "wrong recurrent component")
    check(next(iter(g)) == (), "exterior origin")
    rows = {(u, v): s.labels(u, v) for u in g for v in g[u]}
    check([rows[(), u] for u in g[()] if g[u]] == [((1, 7), (9, 8))*4],
          "first pair for time-positive mismatches")
    odd = []
    for i in range(8):
        frontier = {()}
        for j in range(1, 13):
            frontier = {v for u in frontier for v in g[u] if sum(rows[u, v][i])%2 == 0}
            if not frontier:
                odd.append(j)
                break
    check(len(odd) == 8, "unprotected initial term")
    return g, rows, odd


def encode(g, rows, params):
    codes = {v: j for j, v in enumerate(g)}
    result = [" ".join(map(str, params)), f"{len(g)} {len(rows)}"]
    for (u, v), digits in rows.items():
        pairs = [z for i, pair in enumerate(digits)
                 for z in (sum(pair), u[i][1] if u else 0)]
        result.append(" ".join(map(str, [codes[u], codes[v], *pairs])))
    return "\n".join(result)+"\n"


@cache
def integers(q):
    # q holds sums, possibly greater than nine. The low stream
    # starts with the units digit and the high stream with the first.
    a = b = 0
    for x, y in zip(q, reversed(q)):
        a, b = 10*a+x, 10*b+y
    return a, b


def replay(streams, phase):
    """Process whole time steps rather than one spatial edge at a time.
    Compare full predicted digits, allowing both unknown high carries.
    """
    d = len(streams[0])
    check(len(streams) == 8 and 0 <= phase < 8 and all(len(w) == d for w in streams),
          "eight phases of equal depth required")
    m, tails = d, {()}
    work = 0
    for time in range(30*d+1):
        i = (phase+time)%8
        e = i%2
        q = tuple(map(sum, streams[i][:m]))
        actual = len(next(iter(tails)))
        length = 10**actual
        raw = [integers(z) for z in tails]
        high = {int(a+h >= length) for a, _ in raw for h in (0, 1)}
        pos = m
        if len(high) == 2:
            while pos and q[pos-1] == 9:
                pos -= 1
            check(pos > 0, "no reset")
            pos = min(m, pos-1+e)
        if not pos:
            return time, work
        # Directly add both sides as integers. Retain all sums
        # through the new cut and at most four beyond it.
        a, b = integers(q)
        a *= length
        w = m+actual
        new = min(w, pos+4)
        width = 10**m
        pairs = streams[(i+1)%8][:pos]
        l0 = int("".join(str(z[0]) for z in pairs))
        r0 = int("".join(str(z[1]) for z in reversed(pairs)))
        check(pairs[0][0] != pairs[0][1], "palindromic ends")
        high_scale = 10**(w+e-new)
        leading = 10**(new-pos)
        low_scale = 10**pos
        targets = set()
        for u, v in raw:
            small, last = divmod(b+v*width, low_scale)
            check(last == r0, "low digits not forced")
            low = str(small%leading).zfill(new-pos)[::-1] if new > pos else ""
            for h in (0, 1):
                first, tail = divmod((a+u+h)//high_scale, leading)
                check(first == l0, "high digits not forced")
                upper = str(tail).zfill(new-pos)
                targets.add(tuple(int(x)+int(y) for x, y in zip(upper, low)))
        work += len(tails)
        tails, m = targets, pos
    raise ValueError("no terminal found")


def mass(g, rows, phase, depth=200):
    """Determinize just the sum labels at the first phase to avoid duplicate words."""
    current = {frozenset({()}): (1, 1)}
    for j in range(depth):
        after = {}
        for group, (count, weight) in current.items():
            by_sum = {}
            for u in group:
                for v in g[u]:
                    q = sum(rows[u, v][phase])
                    by_sum.setdefault(q, set()).add(v)
            for q, vs in by_sum.items():
                factor = min(q+1-int(j == 0), 19-q)
                part = frozenset(vs)
                a, b = after.get(part, (0, 0))
                after[part] = a+count, b+factor*weight
        current = after
    return dict(phase=phase, depth=depth, sums=sum(c for c, _ in current.values()),
                inputs=sum(w for _, w in current.values()))


def parse(mode, data, g, rows, odd, source):
    names = ("graph", "path", "prefix", "profile", "induction", "cycle")
    fields = {}
    for label, line in zip(names, data.splitlines(), strict=True):
        what, *values = line.split()
        check(what == label, "bad line")
        fields[label] = list(map(int, values))
    start, p, inc, *offsets = fields["profile"]
    check((start, p, inc) == PARAMS[mode] and len(offsets) == p, "wrong profile")
    check(len(fields["prefix"]) == start-1 and len(fields["graph"]) == 9, "incomplete data")
    score, *cuts, phase = fields["path"]
    check(len(cuts) == 200 and 0 <= phase < 8 and all(0 < n < len(g) for n in cuts),
          "path shape")
    keys = list(g)
    path = [()]+[keys[j] for j in cuts]
    streams = list(zip(*(rows[u, v] for u, v in zip(path, path[1:]))))
    steps, work = replay(streams, phase)
    check(score == steps == inc*(200//p)+offsets[200%p], "witness cost")
    sums = [sum(a) for a in streams[phase]]
    check(any(q%2 for q in sums), "initial parity")
    a, b, _ = s.least_and_count(sums, True)
    x = a+b
    for j in range(steps+1):
        check(x != x[::-1], "unexpected palindrome")
        x = s.add(x)
    counts = dict(zip(("vertices", "edges", "origins", "terminals", "sets",
                       "elements", "cached_steps", "largest_set", "tails_checked"),
                      fields["graph"], strict=True))
    check(counts["origins"] == 8*(len(g)-1), "incomplete origin set")
    d, size, inequalities = fields["induction"]
    t, length, front = fields["cycle"]
    check(d >= start+p and t >= start and length > 0 and length%p == 0 and front > 0,
          "cycle of tight sets")
    return dict(mode=mode, cuts=len(g), rows=len(rows), input_sha256=sha256(source.encode()).hexdigest(),
                first_odd=odd, product=counts, start=start, period=p, gain=inc,
                offsets=offsets, prefix=fields["prefix"],
                induction=dict(depth=d, finite_cells=size, inequalities=inequalities),
                tight=dict(start=t, period=length, size=front),
                witness=dict(depth=200, phase=phase, through=steps, replayed=work,
                             word=a+b, path=cuts))


def verify(folder):
    other = [r for r in s.primitive_graphs() if len(r["schedule"]) == 8 and not r["live"]]
    check(len(other) == 4 and max(r["longest"] for r in other) <= 13,
          "competing schedules")
    out = []
    for mode, params in PARAMS.items():
        g, rows, odd = exterior(mode)
        source = encode(g, rows, params)
        path = folder/(mode+".txt")
        path.write_text(source)
        data = db.run("decimal_tails", source=path)
        rec = parse(mode, data, g, rows, odd, source)
        if mode != "finite":
            rec["counts"] = [mass(g, rows, i) for i in (0, 1)]
        out.append(rec)
        print(mode, rec["product"]["vertices"], rec["witness"]["through"], flush=True)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    with TemporaryDirectory() as folder:
        store(REPORT, verify(Path(folder)), args.write)


if __name__ == "__main__":
    main()
