"""Two independent checks for decimal markers.

The native generator searches for an integer vector. With --full, this
checker derives transitions again from the two column equations. It
needs only a lower bound, so it never assumes the generator found all
vertices. The default check covers all growth prefixes and their collars.
"""
from __future__ import annotations

import argparse
from functools import cache, lru_cache
import json
import mmap
import re
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_typical.json"
ENGINE = ROOT/"build/native/decimal_typical"
FRAMES = 18*19**2
MASK = (1 << 48)-1
FIELDS = ("vertices", "edges", "iterations", "return_bound", "value", "maximum")


def leading(q):
    if q <= 9:
        yield "0", 2*q
    if q <= 8:
        yield "0", 2*q+1
    if q >= 9:
        yield "1", 1+q%10


def cover(patterns):
    """Generate a superset from the two outer digits alone."""
    pending = {(q, "") for q in range(1, 19)}
    reached = set()
    t = max(map(len, patterns))
    for _ in range(t):
        pending = {(v, s+bit) for q,s in pending for bit,v in leading(q)}
        reached.update(s for _,s in pending if s in patterns)
    check({s for s in reached} == set(patterns), "unreachable prefix")
    words = sorted({s for q,s in pending})
    for s in words:
        check(sum(s.startswith(u) for u in patterns) == 1, "growth cover")
    return len(words), t


def letter(t):
    check(0 <= t < 26, "tag")
    if t < 4:
        return "O", -(t//2), t%2
    return "H", (t-4)//2-1, t%2


def number(q):
    return sum(x*10**j for j,x in enumerate(q))


def whole(g, start, end, q):
    """Fixed end cuts determine the whole output, including leading zeros."""
    n = 10**len(q)
    for e,u,v in zip(g,start,end,strict=True):
        m,a,c = letter(ord(u)-65)
        k,b,d = letter(ord(v)-65)
        check(k == m == ("H" if e == "1" else "O"), "time bit")
        h,r = divmod(number(q[::-1])+n*a-b, 10**int(e))
        z,l = divmod(number(q)+c, n)
        check(not r and 0 <= h < n and z == d, "collar carries")
        q = [l//10**j%10+h//10**(len(q)-j-1)%10 for j in range(len(q))]
    return q


def collars(g, anchor, left, right):
    check(0 < len(g) <= 12 and not set(g)-set("01"), "invalid growth prefix")
    check(left and right and not set(left+right)-set("0123456789ABCDEFGHI"), "collars")
    idle = "".join("AG"[int(e)] for e in g)
    a = whole(g, idle, anchor, [int(c,19) for c in left])
    b = whole(g, anchor, idle, [int(c,19) for c in right])
    check(a[-1] < 9 and b[0] < 9, "unprotected neutral band")
    return [a[-1],b[0]]


@cache
def incoming(t):
    # Invert the exact integer coefficients in paired.local, independently
    # of the carry-bit branching and component construction in the engine.
    m,a,c = letter(t)
    moves = [[] for _ in range(19)]
    for q,arcs in paired.local(10,m,(a,c)).items():
        for r,(b,d),_,_ in arcs:
            u = (4+2*(b+1) if m == "H" else -2*b)+d
            moves[r].append((q,u))
    for v in moves:
        check(len(v) == len(set(v)), "duplicate local move")
    return moves


@lru_cache(maxsize=260_000)
def block(length, tags, r):
    if not length:
        return ((r,0),)
    return tuple((q,v*32+u) for y,v in block(length-1,tags>>5,r)
                 for q,u in incoming(tags&31)[y])


def children(t, code):
    if t <= 5:
        yield from block(t,code,9)
    else:
        n = min(5,t-5)
        low = code & ((1 << (5*n))-1)
        for y,v in children(t-n,code >> (5*n)):
            for q,u in block(n,low,y):
                yield q, (v << (5*n)) + u


def pack(anchor):
    return sum((ord(u)-65) << (5*i) for i,u in enumerate(anchor))


@lru_cache(maxsize=50000)
def allowed(bits, key):
    for e in bits:
        tag = key & 31
        if tag >= 26 or (tag >= 4) != (e == "1"):
            return False
        key >>= 5
    return key == 0


def vector(path, g, w, info):
    """Check a positive vector and a decreasing path to the one anchor."""
    t = len(g)
    root = pack(w)
    table = dict(struct.iter_unpack("<QQ", path.read_bytes()))
    check(path.stat().st_size == 16*len(table) == 16*info["vertices"], "vertex count")
    check(root in table and table[root] == info["value"], "root and distance")
    edges = top = radius = 0
    end = min(5,t)
    mask = (1 << (5*end))-1
    for i,v in table.items():
        check(allowed(g[:end], i&mask) and allowed(g[end:], i >> (5*end)), "cut type")
        value, dist = v & MASK, v >> 48
        top = max(top,value)
        radius = max(radius,dist)
        check(value > 0 and (dist == 0) == (i == root), "positive vector or return")
        total, back = 0, i == root
        for q,u in children(t,i):
            z = table.get(u)
            if z is not None:
                edges += 1
                total += (10-abs(q-9))*(z & MASK)
                back |= (z >> 48) < dist
        check(back and 4*total >= 73*value, "return edge or weighted bound")
    check((edges,top,radius) == (info["edges"],info["maximum"],info["return_bound"]),
          "graph summary")
    block.cache_clear()
    allowed.cache_clear()


def frame(i, bit, outer):
    """A literal five-column sum at the left end, or reflected at the right."""
    q = [i//342,i//18%19,i%18,18,18]
    low = number(q)+outer
    high = number(q[::-1])+1

    def pair(j):
        return low//10**j%10+high//10**(4-j+bit)%10

    start = 3 if pair(3) == 18 else 4
    check(pair(start) == 18 and pair(start-1) < 18, "end of band")
    check(not bit or start == 4, "shifted end")
    k = pair(start-1)+18*(pair(start-2)+19*pair(start-3))
    return k, 2*(start-3)-bit


def lean_values():
    """Read the exact bytes used by the kernel, independent of the generator."""
    src = (ROOT/"formal/DecimalPrices.lean").read_text()
    pages = {int(j):int(value,16).to_bytes(FRAMES,"little") for j,value in
             re.findall(r"^def row(\d+) : Nat := 0x([0-9a-f]+)$",src,re.M)}
    rows = {int(k):pages[int(j)] for k,j in
            re.findall(r"^    \| (\d+) => row(\d+)$",src,re.M)}
    return b"".join(rows[i] for i in range(1,19))


def fronts(text):
    header,line = text.splitlines()
    n,edges,rounds,top = map(int,header.split())
    v = list(map(int,line.split()))
    check(len(v) == n == 18*FRAMES and min(v) == 0 and max(v) == top == 149, "potential")
    check(bytes(v) == lean_values(), "different front in formal certificate")
    count = 0
    for i in range(FRAMES):
        moves = [[frame(i,bit,c) for c in (0,1)] for bit in (0,1)]
        for a in range(1,19):
            x = v[(a-1)*FRAMES+i]
            for e,b in leading(a):
                for k,cost in moves[int(e)]:
                    y = v[(b-1)*FRAMES+k]
                    check(61*cost <= 45+y-x, "front rate")
                    count += 1
    check(count == edges, "front coverage")
    return dict(vertices=n, edges=edges, iterations=rounds, span=top)


def native(lines, *args):
    return subprocess.run([ENGINE,*args], input=lines, text=True,
                          stdout=subprocess.PIPE,check=True).stdout


def row(line, g, anchor):
    s,w,*numbers = line.split()
    check((g,anchor) == (s,w), "wrong graph")
    return dict(zip(FIELDS,map(int,numbers),strict=True))


def verify_one(g, a, dump):
    anchor = a["anchor"]
    info = row(native(f"{g} {anchor}\n", "--emit", dump),g,anchor)
    check(info == a["graph"], "changed graph")
    check(excursion(dump,g,anchor) == a["excursion"], "changed example")
    vector(dump,g,anchor,info)


def excursion(path, g, w):
    """One short example for quick checks without building any graph."""
    with path.open("rb") as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as data:
        def distance(code):
            lo,hi = 0, len(data)//16
            while lo < hi:
                i = (lo+hi)//2
                z,v = struct.unpack_from("<QQ",data,16*i)
                if z == code:
                    return v >> 48
                if z < code:
                    lo = i+1
                else:
                    hi = i
            return 1 << 17

        root = u = pack(w)
        digits = []
        while True:
            d,q,t = min((distance(v),p,v) for p,v in children(len(g),u))
            check(d < (distance(u) if digits else 65536), "missing path back")
            digits.append("0123456789ABCDEFGHI"[q])
            if t == root:
                return "".join(digits)
            u = t


def whole_example(g,a):
    """Read the two collars and a repeated excursion as one decimal block."""
    w = a["anchor"]
    trip = [int(c,19) for c in a["excursion"]]
    check(trip and whole(g,w,w,trip) == [9]*len(trip), "neutral excursion")
    idle = "".join("AG"[int(e)] for e in g)
    q = [int(c,19) for c in a["left"]+3*a["excursion"]+a["right"]]
    y = whole(g,idle,idle,q)
    i = len(a["left"])
    check(y[i-1:i+3*len(trip)+1] == a["guard_sums"][:1]+[9]*(3*len(trip))
          +a["guard_sums"][1:], "concatenated example")


def basic(patterns):
    words,t = cover(patterns)
    rows = {}
    for g,a in patterns.items():
        guard = collars(g,a["anchor"],a["left"],a["right"])
        check(guard == a["guard_sums"], "guard sums")
        whole_example(g,a)
        graph = a["graph"]
        check(0 < graph["value"] <= graph["maximum"] <= 2**40, "vector bounds")
        check(graph["return_bound"] <= 40 and len(a["left"]+a["right"]) <= 14,
              "marker length bounds")
        rows[g] = graph
    check(t == 11 and len(patterns) == 41, "expected cover")
    source = (ROOT/"formal/DecimalSchedules.lean").read_text()
    cover_words = ["".join(s.split(",")) for s in
                   re.findall(r"^    \[([01,]+)\]",source,re.M)]
    check(sorted(patterns) == cover_words, "different growth cover in Lean")
    # (400/73)^(165/122) < 10, with 165/122 = (45/61)(11/6).
    check(400**165 < 10**122 * 73**165, "probability exponent")
    return dict(prefixes=len(rows), horizon=t, growth_words=words,
                vertices=sum(a["vertices"] for a in rows.values()),
                edges=sum(a["edges"] for a in rows.values()),
                return_bound=max(a["return_bound"] for a in rows.values()),
                collar_bound=max(len(a["left"]+a["right"]) for a in patterns.values()))


def generate(lines):
    patterns = {}
    with TemporaryDirectory() as tmp:
        dump = Path(tmp)/"vector"
        for s in lines.splitlines():
            g,w,a,b = s.split()
            check(g not in patterns, "duplicate pattern")
            line = native(f"{g} {w}\n","--emit",dump)
            patterns[g] = dict(anchor=w,left=a,right=b,guard_sums=collars(g,w,a,b),
                               excursion=excursion(dump,g,w),graph=row(line,g,w))
    return dict(summary=basic(patterns), front=fronts(native("", "--front")), patterns=patterns)


def proof_fence(write):
    from scripts import proof_replay as pr
    modules = ("MarkerCount", "MarkerBound", "DecimalFence")
    keys = ["DecimalTypical.all_positions", "DecimalTypical.disjoint"]
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), modules, keys, axioms=["propext","Quot.sound"])
    report["inputs"] = {"formal/"+m+".lean":pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in modules}
    store(ROOT/"results/decimal_fence_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def proof(write):
    proof_fence(write)
    from scripts import proof_replay as pr
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
               "MiddleDigits", "MiddleFlat", "MiddleGrowth", "MiddleDefect",
               "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
               "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep",
               "GuardReference", "GuardTime", "GuardFirst",
               "MarkerHit", "MarkerBand", "MarkerBudget", "MarkerRun",
               "DecimalMass", "DecimalFront", "DecimalSweep", "DecimalBands",
               "DecimalSchedules", "DecimalPrices", "DecimalTypical")
    keys = ["DecimalTypical."+k for k in ("guaranteed", "guarded", "band",
            "certificate", "coverage", "actual_frame", "zone_start",
            "abundance", "grid_unique", "exponent")]
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), modules, keys)
    report["inputs"] = {"formal/"+m+".lean":pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in modules}
    store(ROOT/"results/decimal_typical_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true", help="rebuild all integer vectors")
    parser.add_argument("--full", action="store_true", help="independent check of every entry")
    parser.add_argument("--one", metavar="BITS", help="check one component independently")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = json.loads(REPORT.read_text())
    patterns = data["patterns"]
    check(basic(patterns) == data["summary"], "summary")
    if args.native:
        source = "".join(f"{g} {a['anchor']} {a['left']} {a['right']}\n"
                         for g,a in patterns.items())
        check(generate(source) == data, "integer certificates")
    if args.full or args.one:
        check(fronts(native("", "--front")) == data["front"], "front bounds")
        if args.one:
            check(not args.full and args.one in patterns, "choose one growth prefix")
        with TemporaryDirectory() as tmp:
            for g in ([args.one] if args.one else patterns):
                verify_one(g,patterns[g],Path(tmp)/"vector")
                print("Checked",g,patterns[g]["graph"]["vertices"],flush=True)
    if args.lean:
        proof(False)
    print("Growth cover and collars checked",data["summary"])


if __name__ == "__main__":
    main()
