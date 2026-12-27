"""Count the range of reverse-and-add, overlaps of widths and palindrome roots.

The constant-size paired graph is certified on entire arithmetic progressions
of bases. --brute compares with direct integer sets in C++. --lean replays
the power-of-two Lychrel families (not the general counting argument).
"""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts import proof_replay  # noqa: E402
from scripts.return_seeds import check,step,store  # noqa: E402

REPORT = ROOT/"results/two_widths.json"
LEAN = ROOT/"results/two_widths_lean.json"
MODULES = (*proof_replay.replay.MODULES,"PowerBases","MiddleDigits","ImagePairs",
           "RadixShift","TwoWidths")
KEYS = ["RadixShift.exactShifts","RadixShift.stageSafe","TwoWidths.every",
        "TwoWidths.first","TwoWidths.tall"]
ROOT_CUT = (0,0,0,0)
OPTIONS = tuple(product((0,1),(-1,0),(0,1),(-1,0,1)))
FINALS = (None, *product((0,1),repeat=2))


def slack(v, lo, hi):
    return v-lo,hi-v


def candidate(b, v, choice, final, head):
    """Give the label, next cut, input sums, marginal slacks and parity.

    Every entry is affine in b and the overflow offset u. A final center
    with one or two output digits imposes an additional parity check.
    """
    a,c,u,d = v
    if final and choice is None:
        y = u+d
        q = y-b*a-c
        return (y,),None,(q,0),(*slack(y,0,b-1),*slack(q,0,2*b-2)),q%2
    if final:
        C,D = choice
        A,e = -C,0
        dest = None
    else:
        C,A,D,e = choice
    y = u+D-e
    x = y+c+A-b*(C+a)
    q,r = x-c+b*C,x-d+b*D
    bounds = (*slack(x,0,b-1),*slack(y,0,b-1),*slack(q,int(head),2*b-2),
              *slack(r,2 if head and final else int(head),2*b-2))
    if head:
        bounds += (y-1,1-y)
    if not final:
        U = x-d+b*e
        dest = (A,C,U,D)
        bounds += (U+1,b-1-U)
    return (y,x),dest,(q,r),bounds,(r%2 if final else 0)


def stable(v, w, b, B, choice, final, head):
    """Check a candidate on the whole ray. Equality of parity uses B-b even."""
    z = candidate(b,v,choice,final,head)
    y = candidate(B,w,choice,final,head)
    check(v[:2] == w[:2] and v[3] == w[3] and (w[2]-v[2])%2 == 0, "cut slopes")
    check(z[4] == y[4] and all((s-t)%2 == 0 for s,t in zip(z[2],y[2])), "parity")
    if z[4]:
        return
    tests = list(zip(z[3],y[3],strict=True))
    # At h=0 and h>=1 different constraints can exclude the same choice.
    if min(z[3]) < 0 and any(j < 0 and j <= i for i,j in tests):
        return
    check(all(0 <= i <= j for i,j in tests),"ambiguous slope")
    # Filters count palindromic outputs and inputs. Only the former
    # tests equality of a pair, so also exclude a later crossing.
    if len(z[0]) == 2:
        diff, other = z[0][0]-z[0][1],y[0][0]-y[0][1]
        check((diff == other == 0) or diff*(other-diff) >= 0 and diff != 0,
              "possible palindrome crossing")
    return (z[1],y[1]),z[0],z[2]


def graph(b):
    """Rows store inner edges and ways to terminate after one or two digits."""
    check(b >= 2,"base")
    B = b+2 if b > 2 else b
    root = ROOT_CUT,ROOT_CUT
    # Keep the root separate. First-column restrictions do not recur.
    cuts = []
    ids = {}
    rows = []
    caps = []
    for i in range(33):
        if i > len(cuts):
            break
        head = i == 0
        v,w = root if head else cuts[i-1]
        edges,ends = [],[]
        for opt in OPTIONS:
            arc = stable(v,w,b,B,opt,False,head)
            if arc:
                to,xy,qr = arc
                if to not in ids:
                    ids[to] = len(cuts)+1
                    cuts.append(to)
                edges.append((ids[to],xy,qr))
        for opt in FINALS:
            if head and opt is None:
                continue
            cap = stable(v,w,b,B,opt,True,head)
            if cap:
                _,xy,qr = cap
                ends.append((xy,qr))
        rows.append(edges)
        caps.append(ends)
    check(len(rows) == len(cuts)+1 and len(rows[0]) == 1,"incomplete graph")
    return cuts,rows,caps



# Numerator and denominator in ascending degrees, indexed from D=2.
DOUBLE = {
    2: ([0,0,1,0,-2,1,1,-1,-2],[1,0,-3,0,2,0,-2,0,1,0,2,0,0,0,1]),
    3: ([1],[1,-1,-1,0,-1]),
    4: ([0,1,1],[1,0,-2,0,-3,0,-1])
}
PALINDROME = {
    2: ([0,0,1,0,-1,0,1,1],[1,0,-2,0,1,0,0,0,-1]),
    3: ([1,1],[1,0,-2]),
    4: ([0,1,1],[1,0,-2])
}
FROM_PALINDROME = {2: ([0],[1]),3: ([1,1],[1,0,-2,0,-1,0,1]),4: ([0],[1])}


def kind(b):
    check(b >= 2,"base")
    return 2 if b == 2 else 3 if b%2 else 4


def counts(G, degree, pal=False, origin=False):
    """Number of overlaps satisfying additional constraints on either end."""
    _,rows,caps = G
    out = [0]*(degree+1)
    v = Counter({0:1})
    # After j matched pairs, the remaining center has 1 or 2 digits.
    for j in range(degree//2+2):
        u = Counter()
        for i,num in v.items():
            for xy,qr in caps[i]:
                d = 2*j+len(xy)
                if d <= degree+2 and (not pal or xy[0] == xy[-1]):
                    out[d-2] += num
            for dest,xy,qr in rows[i]:
                if (not pal or xy[0] == xy[-1]) and (not origin or qr[1]%2 == 0):
                    u[dest] += num
        v = u
    return out


def rational(G, frac, pal=False, origin=False):
    """Multiply by the proposed denominator through a proved degree bound."""
    num,den = frac
    check(den[0] == 1,"normalization")
    # The root is separate. Both transfer polynomials have degree at
    # most 2s for s interior states. Cross-multiply before comparing.
    bound = 2*len(G[0])+max(len(num),len(den))-1
    a = counts(G,bound,pal,origin)
    for k in range(bound+1):
        got = sum(i*j for i,j in zip(den,a[k::-1]))
        check(got == (num[k] if k < len(num) else 0),"polynomial mismatch")
    return dict(numerator=num,denominator=den,degree_bound=bound)


def certificate(b):
    G = graph(b)
    cuts,rows,ends = G
    check((len(cuts),sum(map(len,rows))-1) == ((22,46) if b == 2 else (14,38)),
          "graph size")
    return dict(cuts=cuts,successors=[[e[0] for e in row] for row in rows],
                terminal_counts=[[sum(len(xy)==s for xy,_ in row) for s in (1,2)]
                                 for row in ends],
                all=rational(G,DOUBLE[b]),palindrome=rational(G,PALINDROME[b],True),
                palindrome_parent=rational(G,FROM_PALINDROME[b],False,True),
                both=rational(G,PALINDROME[b] if b==3 else ([0],[1]),True,True))


def series(frac, n):
    num,den = frac
    a = []
    for j in range(n):
        v = num[j] if j < len(num) else 0
        a.append(v-sum([den[i]*a[j-i] for i in range(1,min(j+1,len(den)))]))
    return a


def words(b, d):
    """Generate the two-width targets in a small fixed width."""
    check(d >= 2,"width")
    _,rows,caps = graph(b)
    def walk(i,left,right,rem):
        if rem <= 2:
            for middle,_ in caps[i]:
                if len(middle) == rem:
                    yield left+middle+right
        else:
            for j,(x,y),_ in rows[i]:
                yield from walk(j,left+(x,),(y,)+right,rem-2)
    return walk(0,(),(),d)


def single(b,d):
    """Numbers of distinct T outputs of d-digit inputs, by growth."""
    if d <= 1:
        return ((b-1)//2,b//2) if d == 1 else (0,0)
    h = (2*b-1)**(d//2-1)*b**(d%2)
    return (b-2)*h+(h+1)//2,(b-1)*h+h//2


def census(b,d):
    check(b >= 2 and d >= 1,"base or width")
    long, short = single(b,d)[0],single(b,d-1)[1]
    shared, pal, from_pal = ((series(f[kind(b)],d-1)[-1] if d > 1 else 0)
                             for f in (DOUBLE,PALINDROME,FROM_PALINDROME))
    images = long+short-shared
    return [b,d,long,short,shared,images,(b-1)*b**(d-1)-images,pal,from_pal]


def brute(folder):
    rows = subprocess.check_output([folder/"two_widths"],text=True).splitlines()
    pairs = []
    for line in rows:
        row = list(map(int,line.split()))
        b,d = row[:2]
        check(row == census(b,d),"direct enumeration "+line)
        pairs.append((b,d))
    expected = [(b,d) for b in range(2,21) for d in range(1,26) if b**d <= 5_000_000]
    check(pairs == expected,"brute coverage")
    print("Verified",len(expected),"direct width counts")


def power(b,j,k):
    """Runs of unequal lengths in a power-of-two base."""
    check(b >= 2 and b&(b-1) == 0 and j >= 0 and k >= 0,"parameters")
    n = b-1
    return (1,0)+(n,)*(j+k+2)+(n-1,n)+(0,)*(j+2)


def target(b,d):
    check(b >= 4 and b&(b-1) == 0 and d >= 7,"base or width")
    if d == 7:
        return (1,1,b-1,b-3,b-2,0,1)
    return (1,1,b-1,b-2)+(b-1,)*(d-8)+(b-2,b-2,0,1)


def verify():
    summary = {b:certificate(b) for b in (2,3,4)}
    for b in (4,8,16,32,64,128):
        for d in range(2,7):
            check(all(x == x[::-1] for x in words(b,d)),"nonpalindrome below seven")
        seven = [x for x in words(b,7) if x != x[::-1]]
        check(len(seven) == 3 and target(b,7) in seven,"seven digits")
        for x in seven:
            if x == target(b,7):
                continue
            for _ in range(12+b.bit_length()):
                x = step(b,x)
                if x == x[::-1]:
                    break
            check(x == x[::-1],"missed palindrome")
    return dict(graphs=summary,
                columns=["base","D","same_width","shorter","both","images","roots",
                         "both_palindrome","both_with_palindrome_parent"],
                examples=[census(b,d) for b,d in ((2,10),(3,10),(4,10),(10,10),(10,50),(10,100))])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir",type=Path,default=ROOT/"build/native")
    ap.add_argument("--brute",action="store_true",help="compare direct enumeration in bases 2 to 20")
    ap.add_argument("--lean",action="store_true",help="replay the power-of-two families")
    ap.add_argument("--at",nargs=2,type=int,metavar=("BASE","DIGITS"))
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    obj = verify()
    store(REPORT,obj,args.write)
    print("Verified rational series for every base")
    if args.at:
        print(json.dumps(dict(zip(obj["columns"],census(*args.at),strict=True))))
    if args.brute:
        brute(args.bin_dir)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN,proof_replay.verify(Path(tmp),MODULES,KEYS),args.write)
        print("Both kernels verified the radix shifts and exact power-of-two counts")


if __name__ == "__main__":
    main()
