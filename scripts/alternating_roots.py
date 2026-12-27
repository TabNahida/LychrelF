"""Check affine seven-step graphs and depth-one Lychrel families in 210 bases.

Build with xmake -b alternating_roots. C++ discovers the strips and integer
vectors. Python checks every used edge symbolically, verifies walk inequalities
and replays the reference words. No numerical eigenvalue is trusted.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from io import StringIO
from itertools import product
import json
from math import lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import (center_powers, deep_centers, deep_starts, four_survey,  # noqa: E402
                     paired_seeds as pairs, proof_replay, short_cycles, switch_codes)
from scripts.return_seeds import check, fingerprint, step, store  # noqa: E402

REPORT = ROOT/"results/alternating_roots.json"
LEAN = ROOT/"results/alternating_roots_lean.json"
MODULES = (*proof_replay.replay.MODULES, "PowerBases", "RootStrips", "MiddleDigits",
           "PowerRoots", "ImagePairs", "AncestorCut", "RootCount", "BlockedFiber", "Alternating26")
KEYS = ["Alternating26.every", "Alternating26.example56",
        "BlockedFiber.complete", "BlockedFiber.whole"]
RATES = {26: (371, 175), 30: (385, 187)}
STEPS, OFFSET = 128, (7, 6)


def graph(stream, b):
    """The two affine coefficients are value at b and slope per eight bases."""
    n = int(next(stream))
    labels, edges = [], []
    for _ in range(n):
        row = list(map(int, next(stream).split()))
        labels.append(tuple(zip(row[:21:3], row[1:21:3], row[2:21:3], strict=True)))
        check(len(row) == 22+3*row[21], "row size")
        edges.append(list(zip(row[22::3], row[23::3], row[24::3], strict=True)))
    check(labels[0] == ((b-1,8,1), (-1,0,0))*3+((b-1,8,1),), "neutral cut")
    check(len(set(labels)) == n, "duplicate vertex")
    for i, row in enumerate(edges):
        for h, (a, d, c) in enumerate(labels[i]):
            growth = 1-h%2
            check(c in (0,1) and -1 <= a < b**growth and 0 <= d <= 8*growth, "cut")
        seen = set()
        for j, t, r in row:
            check(0 <= j < n, "vertex")
            # At the first fork a low carry differs, in every actual base.
            carries = tuple(s[2] for s in labels[j])
            check(carries not in seen, "repeated choice")
            seen.add(carries)
            check_edge(b, labels[i], labels[j], t, r)
    return labels, edges


def check_edge(b, left, right, t, r):
    """Read forwards, unlike the backwards construction. B = b + 8h."""
    check(0 <= t <= 2*b-2 and 0 <= r <= 16, "sum")
    for i, ((a,d,c),(A,D,C)) in enumerate(zip(left,right,strict=True)):
        x, dx = t+c-b*C, r-8*C
        if i%2:
            y, dy = t+b*a-A, r+8*a
        else:
            # B(y-a) = t-A. A constant quotient cancels the quadratic term.
            z, rem = divmod(t-A,b)
            check(rem == 0 and r-D == 8*z, "affine quotient")
            y, dy = a+z, d
        check(0 <= x < b and 0 <= y < b and 0 <= dx <= 8 and 0 <= dy <= 8, "digits")
        t, r = x+y, dx+dy
    check((t,r) == (b-1,8), "terminal sum")


def candidates(b, t, a, c, C):
    """All ordinary predecessor cuts. Parity fixes the inward high label."""
    A = -((t-c+b*C-b*a) % 2)
    q = (t-c+b*C-b*a+A)//2
    x = q+c-b*C
    y = t-x
    return A, (q, 2*b-2-q, x, b-1-x, y, b-1-y)


def barrier(b, edges, path):
    v, sums = 0, []
    for j in path:
        check(0 <= j < len(edges[v]), "edge")
        v, t, d = edges[v][j]
        sums.append((t,d))
    check(v == 0 and len(sums) == 18, "closed barrier")
    for parity in range(2):
        possible = set(product((-1,0), range(2)))
        # For each parity h = parity + 2k, each slack is affine in k.
        for t, d in sums:
            after = set()
            for a, c in possible:
                for C in range(2):
                    A, lo = candidates(b+8*parity,t+d*parity,a,c,C)
                    other, hi = candidates(b+8*parity+16,t+d*parity+2*d,a,c,C)
                    check(A == other, "parity")
                    if not any(u < 0 and v <= u for u,v in zip(lo,hi,strict=True)):
                        # Overestimate. A negative nonincreasing slack suffices to reject.
                        after.add((A,C))
            possible = after
        check(not possible, "ordinary predecessor not ruled out")
    return sums


def powers(b, edges, vector, weighted):
    """Exact truncated powers followed by a componentwise induction."""
    rate = RATES[b][weighted]
    D = lcm(8,b) if weighted else 1
    graph = [[(j, min((b-abs(b-1-t))*(D//b), (8-abs(8-r))*(D//8)) if weighted else 1)
              for j,t,r in row] for row in edges]
    check(len(vector) == len(graph) and min(vector) >= 0, "vector")
    values = [1]+[0]*(len(graph)-1)
    prefix = []
    for i in range(STEPS+1):
        if i == STEPS:
            check(all(u <= z for u,z in zip(vector,values,strict=True)), "subvector")
            values = vector
        length = max(i-OFFSET[weighted], 0)
        check(values[0]*100**length >= D**i * rate**length, "walk bound")
        prefix.append(values[0])
        nxt = [0]*len(graph)
        for node, row in enumerate(graph):
            total = 0
            for j,w in row:
                total += w*values[j]
            nxt[node] = total
        values = nxt
    check(all(100*z >= D*rate*u for u,z in zip(vector,values,strict=True)), "induction")
    return dict(scale=D, rate_hundredths=rate, offset=OFFSET[weighted], steps=STEPS,
                terminal=prefix[-1], nonzero=sum(x > 0 for x in vector),
                sha256=sha256(" ".join(map(str,vector)).encode()).hexdigest())


def certificates(text):
    stream = StringIO(text)
    results = {}
    for b in RATES:
        labels, edges = graph(stream,b)
        path = list(map(int,next(stream).split()))
        block = barrier(b,edges,path)
        certs = [powers(b,edges,list(map(int,next(stream).split())),w) for w in (0,1)]
        results[b] = dict(vertices=len(labels), edges=sum(map(len,edges)), barrier=block,
                          images=certs[0], roots=certs[1])
    check(stream.read().strip() == "", "unused data")
    return results



def jobs():
    for mod in (short_cycles,center_powers,deep_centers,pairs,four_survey):
        rows = json.loads(mod.REPORT.read_text())["entries"]
        seq = mod.read(rows) if mod is four_survey else zip(rows,mod.read(),strict=True)
        for meta, seed in seq:
            p = meta["period"]
            if (meta["base"] % 4 == 2 and meta["schedule"] == "01"*(p//2)
                    and meta.get("carries") in ("01"*(p//2),"10"*(p//2))):
                yield mod.REPORT.name, meta, seed


def transition(b, u, w, g, c):
    check(len(u) >= 2*w and w > 0, "cut position")
    n = b-1
    check((u[0],u[-1]) in (((n,n-1),(n-1,n)) if g else ((1,n-2),)), "ends")
    z = step(b,u)
    check(len(z) == len(u)+g, "growth")
    h, f = switch_codes.plus(b,u[:w],u[-w:][::-1],1-b**g*c)
    a, y = switch_codes.plus(b,u[-w:],u[:w][::-1],0)
    if g:
        check(f[-1] == 0, "overflow digit")
        f,h = (h,)+f[:-1],0
    check(h == 0 and a == c and f == z[:w] and y == z[-w:], "exterior")
    return z


def references(meta,x):
    """Return one pair of reference widths per eventual orbit."""
    b,s,c,_,w,_ = four_survey.job_for(meta)
    check(len(x) == meta["length"] and fingerprint(x) == meta["seed_sha256"], "seed")
    check(b >= 26 and len(s) in (4,8) and all(0 <= a < b for a in x), "size")
    u = x
    starts = []
    for i,bit in enumerate(c):
        if i%2:
            check(len(u) == len(x)+i//2, "phase width")
            starts.append(u)
        if i == 4:
            check(u != pairs.insert(x,w,(b-1)*int(c[-1]),b,1), "orbit separation")
        u = transition(b,u,w,i%2,int(bit))
    check(u == pairs.insert(x,w,(b-1)*int(c[-1]),b,len(s)//4), "return")
    if b == deep_starts.BASE:
        starts = []
        for j,u in enumerate(deep_starts.read()):
            for i in range(5+4*j):
                if i in (0,2):
                    check(len(u) == 6155+i//2, "short reference")
                    starts.append(u)
                u = transition(b,u,w,1-i%2,1-i%2)
            check(u == pairs.insert(x,w,b-1,b,j), "short route")
        check(len(starts) == 4, "two routes")
    return starts


def splits(b, sums):
    """Balanced exact product, even when the input has half a million digits."""
    blocks = [prod([b-abs(b-1-t) for t in sums[j:j+256]]) for j in range(0,len(sums),256)]
    while len(blocks)>1:
        blocks = [prod(blocks[j:j+2]) for j in range(0,len(blocks),2)]
    return blocks[0] if blocks else 1


def evaluate(b, block, inverted):
    start = 26 if b%8 == 2 else 30
    h = (b-start)//8
    sums = [q+d*h for q,d in block]
    return [2*b-2-q for q in sums] if inverted else sums


def sample(b, w, start, sums, inverted):
    """Directly add a concrete choice of all eighteen pairs, then rejoin."""
    left = tuple(min(b-1,q) for q in sums)
    right = tuple(reversed([t-x for t,x in zip(sums,left,strict=True)]))
    u = start[:w]+left+start[w:-w]+right+start[-w:]
    for _ in range(7):
        check(u[0] != u[-1], "sample palindrome")
        u, start = step(b,u),step(b,start)
    check(u == pairs.insert(start,w,0 if inverted else b-1,b,len(sums)), "sample join")
    return u


def lower(b, start, sums, width):
    """Round down after including the common factor P."""
    extra = width-len(start)-2*len(sums)
    check(extra >= 0 and extra%2 == 0, "input width")
    k = extra//2
    profile = [start[i]+start[-1-i] for i in range(len(start)//2)]
    factor = splits(b,profile)*splits(b,sums)
    rates = RATES[26 if b%8 == 2 else 30]
    a,d = max(0,k-OFFSET[0]), max(0,k-OFFSET[1])
    return rates[0]**a//100**a, factor*b**k*rates[1]**d//100**d


def decimal_bound(N):
    """Three leading decimal digits rounded down, without a float logarithm."""
    if N < 1000:
        return str(N)
    digits = (N.bit_length()-1)*30103//100000+1
    while 10**digits <= N:
        digits += 1
    while 10**(digits-1) > N:
        digits -= 1
    m = N//10**(digits-3)
    return f"{m//100}.{m%100:02d}e{digits-1}"


def verify(result, query=None):
    rows, examples, counts = [], [], {}
    for _,meta,x in jobs():
        b, w = meta["base"],meta["width"]
        short = references(meta,x)
        inverted = meta["carries"][1] == "0"
        block = result[26 if b%8 == 2 else 30]["barrier"]
        sums = evaluate(b,block,inverted)
        row = [b,w,len(short[0]),int(inverted),len(short)//2]
        rows.append(row)
        for i,start in enumerate(short):
            if b in (26,114,126,242,5954) or (query and b == query[0]):
                sample(b,w,start,sums,inverted)
            if b in (26,114,5954):
                width = {26:1000,114:1000,5954:7000}[b]
                if (width-len(start))%2 == 0:
                    a,r = lower(b,start,sums,width)
                    examples.append([b,width,i//2,decimal_bound(a),decimal_bound(r)])
            if query and b == query[0] and query[1] >= len(start)+36 and (query[1]-len(start))%2 == 0:
                counts[i//2] = lower(b,start,sums,query[1])
    check(len({r[0] for r in rows}) == len(rows) == 210, "reference set")
    if query:
        check(counts, "select a listed base and a width at least D0+36")
        for branch, (a,r) in counts.items():
            print(f"Family {branch} gives at least {decimal_bound(a)} targets and {decimal_bound(r)} roots")
    return dict(graphs=result, columns=["base","cut","D0","complement","families"],
                rows=sorted(rows), example_columns=["base","width","branch","images","roots"],
                examples=sorted(examples))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir",type=Path,default=ROOT/"build/native")
    ap.add_argument("--at",nargs=2,type=int,metavar=("BASE","DIGITS"))
    ap.add_argument("--lean", action="store_true", help="exact counts for every width from 56 in base 26")
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    text = subprocess.check_output([args.bin_dir/"alternating_roots"],text=True)
    result = certificates(text)
    store(REPORT,verify(result,args.at),args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN,proof_replay.verify(Path(tmp),MODULES,KEYS),args.write)
        print("Verified exact base-26 counts in both kernels")
    print("Verified the two affine graphs, four integer bounds and all 210 reference families")


if __name__ == "__main__":
    main()
