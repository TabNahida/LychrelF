"""Cyclic decimal schedules through 47. See docs/decimal-circuits.md."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import cache
import json
from math import lcm
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay  # noqa: E402
from lychrelf import paired  # noqa: E402
from scripts.decimal_depth import REPORT as DEPTH, LIMIT, periods, unpack  # noqa: E402
from scripts.decimal_palindrome import encode, rotate  # noqa: E402
from scripts.decimal_streams import (EIGHT, ELEVEN, TWELVE, canonical,  # noqa: E402
                                     complement, components, live_graph)
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

REPORT = ROOT/"results/decimal_circuits.json"
LEAN = ROOT/"results/decimal_circuits_lean.json"
KEYS = ["CutTime.expand", "CutTime.unique", "CutTime.shorter"]
FIELDS = ("starts","bound","visits","height","back","heads","live","longest","checks","raw")
CARRIES = {ELEVEN: "00111010011", TWELVE: "001010110101"}


def bound(g):
    return max([g]+[lcm(i,j) for i in range(1,g) for j in range(1,g+1-i)])


def short(bits):
    roots = [s for s in (EIGHT, ELEVEN, TWELVE) if s*(len(bits)//len(s)) == bits]
    check(len(roots) == 1, "unknown primitive schedule")
    return roots[0]


def basic(w):
    return next(w[:n] for n in range(1,len(w)+1)
                if len(w)%n == 0 and w[:n]*(len(w)//n) == w)


def variants(s, words, reflect):
    for i in paired.rotations(s):
        turn = tuple(rotate(w,i) for w in words)
        yield turn
        if reflect:
            yield tuple(complement(s,w) for w in turn)


def normalize(s, cycle):
    """Rotations of time and radius, plus simultaneous complementation."""
    return min(rotate(row,i) for row in variants(s,cycle,True) for i in range(len(row)))


@cache
def support(s, reflect):
    """All infinite paths in the smaller graph, closed under the inner symmetries."""
    g = live_graph(s)[0]
    rows = {}
    for u, vs in g.items():
        if not u:
            continue
        for v, *targets in variants(s,[encode(s,x) for x in [u]+vs],reflect):
            row = sorted(targets)
            check(rows.setdefault(v,row) == row, "edge action")
    return rows


@cache
def walks(s, limit):
    """All raw primitive closed walks. Repeated visits within a walk are allowed."""
    g = live_graph(s)[0]
    cycles = set()
    for block in components(g):
        codes = {u:encode(s,u) for u in block}
        inside = {u:[v for v in g[u] if v in block] for u in block}
        path = []
        def visit(u):
            path.append(codes[u])
            for v in inside[u]:
                if v == root and len(basic(tuple(path))) == len(path):
                    cycles.add(normalize(s, tuple(path)))
                if v >= root and len(path) < limit:
                    visit(v)
            path.pop()
        for root in block:
            visit(root)
    return tuple(sorted(cycles, key=lambda t:(len(t),t)))


def inspect(s, g, cycle):
    modes = paired.modes(s)
    nodes = [unpack(s, w) for w in cycle]
    pairs = [paired.labels(10,modes,a,b) for a,b in zip(nodes,rotate(nodes,1))]
    possible = []
    widths = set()
    for i, phase in enumerate(zip(*pairs,strict=True)):
        h,l = (basic("".join(map(str, seq))) for seq in zip(*phase,strict=True))
        widths.add((len(h), len(l)))
        single = len(h) == len(l) and g%len(h) == 0 and l[::-1] in h+h
        if single or len(h)+len(l) <= g:
            possible.append(i)
    if possible:
        check(len(nodes) == 1 and s in CARRIES and len(possible) == len(s), "new strip")
        v = paired.neutral(10,modes,CARRIES[s])
        check(normalize(s, (encode(s,v),)) == cycle, "neutral coefficients")
    return dict(period=len(cycle), cut=list(cycle), widths=sorted(map(list,widths)),
                neutral=bool(possible))


def parse(data, bits, reflect):
    *lines, final = data.splitlines()
    tag, schedule, *fields = final.split()
    check(tag == "R" and schedule == bits, "circuit job")
    stats = dict(zip(FIELDS,map(int,fields),strict=True))
    s = short(bits)
    h = len(bits)//len(s)
    expected = support(s,reflect)
    keys = {canonical(s,w,reflect) for w in expected}
    seen = set()
    circuits = set()
    n = 0
    def reduce(w):
        v = w[:len(s)]
        check(w == v*h, "new unsynchronized vertex")
        return v
    for line in lines:
        kind, *letters = line.split()
        record = tuple(map(reduce,letters))
        if kind == "V":
            v, *children = record
            key = canonical(s,v,reflect)
            check(key in keys-seen and sorted(children) == expected[v], "projected edges")
            seen.add(key)
        else:
            check(kind == "C" and basic(record) == record and
                  1 <= len(record) <= stats["bound"], "raw circuit")
            n += 1
            circuits.add(normalize(s,record))
    check(seen == keys and n == stats["raw"] and stats["live"] == len(keys), "coverage")
    check(circuits == set(walks(s,stats["bound"])), "different closed walks")
    return stats


def jobs():
    depth = json.loads(DEPTH.read_text())
    bits = sorted(periods(LIMIT).values(),key=lambda s:(len(s),s))
    check(depth["through"] == 47 and depth["cycles"] == bits and len(bits) == 12,
          "schedule coverage")
    return bits


def scan(folder, cache_dir, workers):
    bits = jobs()
    # Separate the two largest searches. Warm the small read-only graphs first.
    todo = [(b,p) for b in sorted(bits,key=lambda s:-s.count("1")) for p in ("","audit_")]
    for s in (EIGHT,ELEVEN,TWELVE):
        live_graph(s)
    def search(item):
        s,p = item
        exe = "decimal_narrow" if s == "01"*16 else "decimal_circuits"
        data = native(folder/(p+exe), (), s+"\n", cache_dir)
        return parse(data,s,not p)
    with ThreadPoolExecutor(workers) as pool:
        results = dict(zip(todo,pool.map(search,todo),strict=True))
    return [dict(schedule=s,direct=results[s,""],inverse=results[s,"audit_"]) for s in bits]


def check_rows(rows):
    proofs = {}
    for bits,row in zip(jobs(),rows,strict=True):
        check(row["schedule"] == bits, "schedule order")
        s = short(bits)
        g = bits.count("1")
        cap = bound(g)
        cs = walks(s,cap)
        for key, reflect in (("direct",True),("inverse",False)):
            d = row[key]
            q = {canonical(s,w,reflect) for w in support(s,reflect)}
            visit_limit = (80 if bits == "01"*16 else 8)*10**9
            check(set(d) == set(FIELDS) and d["bound"] == cap and
                  d["live"] == len(q) and d["starts"] == (2 if s == EIGHT else 1) and
                  0 < d["heads"] <= d["back"] <= d["visits"] <= visit_limit and
                  0 < d["height"] <= 200000 and 0 < d["longest"] <= d["visits"] and
                  len(cs) <= d["raw"] <= d["checks"] <= 3*10**9, "circuit summary")
        # One last, unfiltered layer can be lost. Discard that as well.
        tail = min(row[k]["longest"] for k in ("direct","inverse"))+1
        checks = [inspect(s,g,v) for v in cs]
        check(sum(r["neutral"] for r in checks) == int(s in CARRIES), "surviving class")
        proofs[bits] = dict(primitive=s, discard=tail, periods=[r["period"] for r in checks])
    catalogue = {}
    for s in (EIGHT,ELEVEN,TWELVE):
        g = max(b.count("1") for b in jobs() if short(b) == s)
        catalogue[s] = [inspect(s,g,t) for t in walks(s,bound(g))]
    return dict(projections=proofs, walks=catalogue)


def openings():
    for s, n in ((TWELVE,3),(ELEVEN,4)):
        bits = s*n
        for j in range(1, (bits.count("1")+1)//2):
            yield paired.modes(bits).replace("H","L",j), CARRIES[s]*n


def seam(pattern, carry):
    root = paired.neutral(10,pattern,carry)
    levels = [1]
    stack = [iter(paired.exterior_steps(10,pattern,root))]
    loops = 0
    while stack:
        v = next(stack[-1],None)
        if v is None:
            stack.pop()
            continue
        if v == root and len(stack) == 1:
            loops += 1
            continue
        if len(levels) == len(stack):
            levels.append(0)
        levels[len(stack)] += 1
        check(len(levels) <= 10 and levels[len(stack)] <= 2000000, "departure budget")
        stack.append(iter(paired.exterior_steps(10,pattern,v)))
    check(loops == 1, "neutral loop")
    return levels


def seams(folder=None):
    rows = [dict(pattern=p, carries=c, levels=seam(p,c)) for p,c in openings()]
    check(len(rows) == 11, "seam coverage")
    if folder:
        req = "".join(p+" "+c+"\n" for p,c in openings())
        lines = native(folder/"decimal_seams", (), req, None).splitlines()
        for line,row in zip(lines,rows,strict=True):
            p,c,*vs = line.split()
            check(row == dict(pattern=p,carries=c,levels=list(map(int,vs))), "seam counts")
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    if a.workers < 1 or a.write and not a.search:
        ap.error("positive workers required, --write needs --search")
    rows = (scan(a.bin_dir,a.cache,a.workers) if a.search else
            json.loads(REPORT.read_text())["scan"])
    result = dict(through=LIMIT, scan=rows, **check_rows(rows),
                  seams=seams(a.bin_dir if a.search else None))
    store(REPORT,result,a.write)
    if a.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), ["CutTime"], KEYS), a.write)
    print("Verified projections, primitive walks and neutral separators through", LIMIT)


if __name__ == "__main__":
    main()
