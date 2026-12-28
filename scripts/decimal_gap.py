"""An unbounded error for decimal predictions made from the ends.

Lean proves the repeated ten-pair construction for every depth and
every number of copies. Independently count a larger family by joining
columns backwards in time. The native code searches forwards and supplies
integer vectors whose componentwise bounds are checked here.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_delay as d  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_gap.json"
BLOCK = "F7E10A4201"
END = "F70I0I0"
EVEN = bytes((2, 2, 2, 21, 2, 7, 0))
ODD = bytes((1, 1, 1, 26, 2, 7, 0))
START = bytes((2, 2, 0, 21, 0, 11))
SCALE = 10**10


def word(m, depth=0):
    check(m >= 1 and depth >= 0, "positive copies and nonnegative extra depth")
    return "1"+BLOCK*m+END+"I0"*(depth//2)+"I"*(depth%2)


def edge(q, bit):
    """Add whole blocks, retaining the digit exposed by growth."""
    place = 10**len(q)
    c, low = divmod(sum(x*10**i for i,x in enumerate(q)), place)
    high = sum(x*10**i for i,x in enumerate(reversed(q)))+bit
    tag = 2*bit+c
    if high >= place:
        high, digit = divmod(high, 10)
        tag += 4+4*digit
    hi = str(high)
    lo = str(low).zfill(len(q))[::-1]
    dest = bytes(int(x)+int(y) for x,y in zip(hi,lo,strict=True))
    return tag, dest, hi == lo


def trace(q, tags):
    """Compare to the locked predictor with exactly this trial history."""
    lock = 2
    for i,u in enumerate(tags):
        b = u//2%2
        check(lock in (2,b), "violated carry lock")
        a, z, same = edge(q, b)
        pal, nxt, lock = d.edges(q)[b]
        check((a, z, same) == (u, nxt, pal) and pal == (i == 6), "bad forecast")
        q = nxt
    return q


def center(x, tags, hit):
    mids = [x]
    for u in tags:
        b,t = divmod(int(x)+int(x[::-1])+u%2, 10**len(x))
        check(b == u//2%2, "incompatible middle")
        x = (str(u//4-1) if u >= 4 else "")+str(t).zfill(len(x))
        mids.append(x)
    check(not hit or x == x[::-1], "final center")
    return mids


def windows(tags):
    a,b = ("9091909","9094307") if tags == EVEN else ("0910090","2957090")
    return [center(a,tags[:5],False),center(b,tags[1:],True)]


def table():
    """Index by the output sum. Values are (input sum, next raw tag)."""
    result = []
    for v in range(44):
        back = [[] for _ in range(19)]
        for x in range(19):
            carry,l = divmod(x+v%2,10)
            for b in (0,1):
                top,h = divmod(x+b,10)
                if top != v//2%2:
                    continue
                z = 2*b+carry
                if v >= 4:
                    z += 4+4*h
                    h = v//4-1
                back[h+l].append((x,z))
        result.append(back)
    return result


BACK = table()


def strip(w, ends=(9,)):
    paths = [(z,b"") for z in ends]
    for tag in reversed(w):
        row = BACK[tag]
        paths = [(x,bytes([u])+s) for y,s in paths for x,u in row[y]]
    return paths


def check_prefix(block):
    """All 128 bit strings, including forbidden choices."""
    q = d.decode("1"+block+END)
    paths = [(q, b"")]
    roots = set()
    common = []
    for t in range(1,8):
        nxt = []
        for w,hist in paths:
            for b in (0,1):
                tag, z, same = edge(w,b)
                hist1 = hist+bytes([tag])
                if same:
                    check(t == 7, "early apparent hit")
                    roots.add(hist1)
                nxt.append((z,hist1))
        paths = nxt
        heads = {z[:len(block)+1] for z,_ in paths}
        check(len(heads) == 1, "visible block depends on trial carry")
        common.append(d.encode(heads.pop()))
    check(common[6] == "2"+"I"*len(block), "missing band")
    return common, roots


def closure(roots):
    seen = set(roots)
    todo = list(roots)
    arcs = []
    for u in todo:
        check(u[4]//2%2 == 1, "lost the forced carry")
        for a,v in strip(u,range(19)):
            arcs.append((u,a,v))
            if v not in seen:
                todo.append(v)
                seen.add(v)
    vertices = sorted(seen)
    ids = {v:i for i,v in enumerate(vertices)}
    return dict(states=[list(w) for w in vertices], roots=sorted(ids[v] for v in roots),
                edges=sorted([ids[u],a,ids[v]] for u,a,v in arcs))


def component():
    todo = [START]
    adj = {}
    rev = defaultdict(list)
    for u in todo:
        if u in adj:
            continue
        adj[u] = strip(u)
        for _,v in adj[u]:
            rev[v].append(u)
            if v not in adj:
                todo.append(v)
    distance = {START:0}
    queue = [START]
    period = 0
    for v in queue:
        for u in rev[v]:
            if u not in distance:
                distance[u] = distance[v]+1
                queue.append(u)
            period = gcd(period,distance[v]+1-distance[u])
    live = {u:[(x,v) for x,v in adj[u] if v in distance] for u in distance}
    check(period == 2, "return period")
    return live, dict(reachable=len(adj), vertices=len(live),
                      edges=sum(map(len,live.values())), period=period)


def vectors(text):
    result = {}
    for line in text.splitlines():
        *row,a,b = map(int,line.split())
        u = bytes(row)
        check(len(u) == 6 and u not in result and a > 0 and b > 0, "bad coordinates")
        result[u] = (a,b)
    return result


def boundary():
    """Remove the middle tile. Its two interface records must agree."""
    active = {d.decode("1"+END)}
    ports = []
    rows = []
    for _ in range(7):
        choices, nxt = set(), set()
        for q in active:
            place = 10**(len(q)-1)
            for b in (0,1):
                tag, z, _ = edge(q,b)
                high, _ = divmod(b+sum(a*10**i for i,a in enumerate(reversed(q[1:]))), place)
                g, raw = divmod(q[0]+high,10)
                check(g == (tag >= 4), "leading carry")
                v = (4+4*raw if g else 0)+2*high+q[0]//10
                choices.add((v,q[0]%10,1 if g else raw))
                nxt.add(z)
        check(len(choices)==1, "boundary changed")
        port,l,h = choices.pop()
        ports.append(port)
        rows.append([l,h])
        active = nxt
    check(bytes(ports) == START+b"\0", "interface")
    return rows


def first_column(adj, rows):
    """A nonempty return forces a mismatch even at steps three and five."""
    first = set()
    for x,v in adj[START]:
        q = x
        column = []
        for u,z in zip(START,v,strict=True):
            b = z//2%2
            lo = (q+u%2)%10
            hi = u//4-1 if u>=4 else (q+b)%10
            column.append((lo,hi))
            q = lo+hi
        check(q == 9, "last input")
        check(all(a!=b or x!=y for (a,b),(x,y) in zip(rows[:6],column,strict=True)),
              "possible earlier match")
        first.add((x,tuple(column)))
    check(len(first) == 1, "different second pair")
    x,column = first.pop()
    return [x,[list(t) for t in column]]


def loops(adj, length):
    """Enumerate short blocks returning to the initial cut."""
    back = [{START}]
    for _ in range(length):
        back.append({u for u,row in adj.items() if any(v in back[-1] for _,v in row)})
    def go(u,left,w):
        if not left:
            yield d.encode(w)
            return
        for x,v in adj[u]:
            if v in back[left-1]:
                yield from go(v,left-1,w+bytes([x]))
    return sorted(go(START,length,b""))


def entries(adj,weighted):
    return {u:[(v,1+min(x,18-x) if weighted else 1) for x,v in row]
            for u,row in adj.items()}


def rates(matrix, values, weighted):
    def apply(r):
        return {u:sum(c*r[v] for v,c in row) for u,row in matrix.items()}
    x = {u:p[int(weighted)] for u,p in values.items()}
    y = apply(apply(x))
    lo = min(isqrt(y[u]*SCALE**2//x[u]) for u in x)
    hi = max(isqrt(y[u]*SCALE**2//x[u]) for u in x)+1
    check(hi == lo+1 and all(lo**2*x[u] <= SCALE**2*y[u] < hi**2*x[u] for u in x),
          "wide growth interval")
    return dict(lower=lo, upper=hi, denominator=SCALE)


def census(adj):
    active = {START:(1,1)}
    result = {}
    for t in range(1,101):
        counts = defaultdict(int)
        weights = defaultdict(int)
        for u,(n,w) in active.items():
            for x,v in adj[u]:
                counts[v] += n
                weights[v] += w*(1+min(x,18-x))
        active = {u:(k,weights[u]) for u,k in counts.items()}
        if START in active:
            result[str(t)] = list(active[START])
    return result


def example(m, depth=0, middle=""):
    q = d.decode(word(m,depth))
    s = d.example(q,"_")
    w = s[:len(q)]+middle+s[len(q):]
    initial = w
    limit = (40*m+14)//3
    for i in range(limit+1):
        check(w != w[::-1], "literal hit")
        if i == 7:
            check(w[1:1+10*m] == w[::-1][1:1+10*m] == "9"*(10*m), "literal band")
            band = w
        if i < limit:
            w = str(int(w)+int(w[::-1]))
    return dict(copies=m, further_pairs=depth, start=initial, seventh=band,
                last_checked=limit, endpoint=w)


def report(text):
    common, roots = check_prefix(BLOCK)
    for n in range(10):
        q = d.decode(word(2,n))
        trace(q, ODD if n%2 else EVEN)
    local = closure(roots)
    check((len(roots),len(local["states"]),len(local["edges"])) == (6,24,24),
          "wrong trapped set")
    adj, info = component()
    v = vectors(text)
    check(v.keys() == adj.keys(), "wrong component")
    check({x for x,_ in adj[START]} == {15}, "first label")
    rows = boundary()
    short = loops(adj,14)
    check(loops(adj,10) == [BLOCK] and len(set(short)) == len(short) == 132, "short blocks")
    check(all(check_prefix(b)[1] == roots for b in short), "different trapped roots")
    return dict(block=BLOCK, tail=END, common=common, trapped=local,
                lead=rows, second=first_column(adj,rows), fourteen=short,
                windows=[windows(EVEN),windows(ODD)], graph=info,
                bounds=[rates(entries(adj,w),v,w) for w in (False,True)],
                counts=census(adj), vectors_sha256=sha256(text.encode("ascii")).hexdigest(),
                examples=[example(1),example(3,1,"007"),example(10,4,"196")])

def proof(write):
    from scripts import proof_replay as pr
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
               "MiddleDigits", "MiddleFlat", "MiddleGrowth", "MiddleDefect",
               "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
               "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep",
               "GuardReference", "GuardTime", "GuardFirst", "GuardCopy",
               "CopyColumns", "RunCertificate", "DecimalDelay", "DecimalLocks",
               "MarkerHit", "MarkerBand", "MarkerBudget", "DecimalCut",
               "DecimalFrame", "DecimalGap", "DecimalForecast", "DecimalUnbounded")
    keys = ["DecimalGap."+k for k in ("unbounded", "actual", "prefix_ok", "delay",
            "seven", "impossible", "forecast_seven", "windows", "predict")]
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), modules, keys)
    report["inputs"] = {"formal/"+m+".lean":pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in modules}
    store(ROOT/"results/decimal_gap_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = report(d.db.run("decimal_gap"))
    store(REPORT,data,args.write)
    print("Closed histories",len(data["trapped"]["states"]),"growth bounds",data["bounds"])
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
