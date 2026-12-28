"""Verify the earliest positive decimal hit for all five-pair prefixes.

The C++ reader independently proves lower bounds. This driver checks the
order and all finite witnesses with Python integers. For the deepest cases
it also checks the entire inward graph of possible boundary histories.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from itertools import product
import lzma
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts import decimal_delay as d, decimal_exterior as e  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_quints.json"
ROWS = ROOT/"results/decimal_quints.txt.xz"
THIRTY = ("I9114", "I911D", "I91A4", "I91AD")
DEEP = tuple("D"+a+b+c+"B" for a,b,c in product("2B","6F","4D"))


@cache
def moves(q):
    """Keep the residual high offset, in addition to the digit comparisons."""
    m = 10**len(q)
    a = sum(x*10**i for i,x in enumerate(reversed(q)))
    b = sum(x*10**i for i,x in enumerate(q))
    low = str(b%m).zfill(len(q))[::-1]
    rows = set()
    for bit in (0, 1):
        grow = int(a+bit >= m)
        hi = (a+bit)//10**grow
        high = str(hi)
        tag = e.pack("H" if grow else "O", a-hi*10**grow, b//m)
        dest = bytes(int(x)+int(y) for x,y in zip(high, low, strict=True))
        rows.add((tag, dest, high == low))
    return rows


def boundaries(q, t):
    work = {(b"",q)}
    for i in range(1,t+1):
        work = {(prefix+bytes([tag]), nxt) for prefix, w in work
                for tag,nxt,pal in moves(w) if i<t or pal}
    return {w for w,_ in work}


def strip_pair(w):
    """Generate one further pair of digits at every step in a history."""
    paths = {(b"",q,q) for q in range(19)}
    for i,tag in enumerate(w):
        mode,a,c = e.letter(tag)
        table = paired.local(10, mode, (a,c))
        paths = {(pref+bytes([e.pack(mode,x,y)]), first, z)
                 for pref,first,q in paths
                 for z,(x,y),high,low in table.get(q,())
                 if i+1<len(w) or high == low}
    return {(prefix,first) for prefix,first,_ in paths}


def no_center(w):
    for x in ["", *"0123456789"]:
        for u in w:
            mode,a,c = e.letter(u)
            y = int(x or 0)+int(x[::-1] or 0)+a*10**len(x)+c
            size = len(x)+(mode=="H")
            if not 0 <= y < 10**size:
                break
            x = str(y).zfill(size) if size else ""
        else:
            check(x != x[::-1], "accepted a center at an excluded time")


def exceptional():
    """A second proof for the eight inputs needing a twelfth pair."""
    roots = boundaries(d.decode(DEEP[0]), 15)
    for w in DEEP:
        q = d.decode(w)
        check(d.safe(q,14,free=True), "earlier hit")
        check(roots == boundaries(q,15), "different boundary histories")
        check(not boundaries(q,16), "unexpected sixteenth step")
        d.witness(q,"182",17)
    arcs = {}
    pending = list(roots)
    while pending:
        w = pending.pop()
        if w not in arcs:
            no_center(w)
            arcs[w] = strip_pair(w)
            pending.extend(v for v,_ in arcs[w] if v not in arcs)

    @cache
    def height(w):
        return max((1+height(v) for v,_ in arcs[w]), default=0)

    return dict(words=list(DEEP), roots=len(roots), vertices=len(arcs),
                transitions=sum(map(len, arcs.values())), height=max(map(height, roots)))


def witnesses(lines):
    times, gains, sizes = Counter(), Counter(), Counter()
    best, gap, sample = [], [], {}
    for j in range(19**4, 19**5):
        row = next(lines, "")
        check(row.endswith("\n"), "incomplete catalogue")
        w, a, b, middle = row.split()
        free, h = int(a), int(b)
        q = d.decode(w)
        check(len(q)==5 and int(w,19)==j and 1<=free<=h<=30, "wrong row")
        start, end = d.witness(q,middle,h)
        times[h] += 1
        sizes[len(start)] += 1
        gains[h-free] += 1
        if h == 30:
            best.append(w)
        if h-free == 22:
            gap.append(w)
        if w in ("7I700","D264B","B886D","G5670",*THIRTY):
            sample[w] = dict(free=free, first=h, start=start, palindrome=end)
    check(next(lines,None) is None, "extra rows")
    check(tuple(best)==THIRTY and max(gains)==22 and len(gap)==16, "changed extrema")
    return dict(profiles=sum(times.values()), histogram=d.counts(times), maximum=max(times),
                slowest=best, witness_widths=d.counts(sizes), improvements=d.counts(gains),
                largest_gap=gap, examples=sample)


def verify(file):
    raw = d.db.run("audit_decimal_quints",source=file)
    depths = {int(k):int(n) for k,n in (row.split() for row in raw.splitlines())}
    check(sorted(depths)==list(range(5,13)) and sum(depths.values())==18*19**4, "depth totals")
    with file.open(encoding="ascii") as rows:
        data = witnesses(rows)
    return dict(table=d.db.digest(file), **data, depths=d.counts(depths), exception=exceptional())


def proof(write):
    from scripts import proof_replay as pr
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
               "MiddleDigits", "MiddleFlat", "MiddleGrowth", "MiddleDefect",
               "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
               "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep",
               "GuardReference", "GuardTime", "GuardFirst", "GuardCopy",
               "CopyColumns", "RunCertificate", "DecimalDelay", "DecimalWitness",
               "DecimalLocks", "DecimalThirty")
    keys = ["DecimalDelay.Thirty."+n for n in ("seen_five","first","second","third","fourth")]
    keys += ["DecimalDelay.mustReturn", "DecimalDelay.mark_correct", "DecimalDelay.avoid_correct"]
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), modules, keys)
    report["inputs"] = {"formal/"+m+".lean":pr.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in modules}
    store(ROOT/"results/decimal_quints_lean.json",report,write)
    print("Replayed",report["declarations_checked"],"declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="regenerate the five-pair catalogue")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/"rows"
        if args.search:
            d.db.run("decimal_delay",5,output=path)
        else:
            with lzma.open(ROWS) as src, path.open("wb") as out:
                shutil.copyfileobj(src,out)
        report = verify(path)
        if args.search and args.write:
            with path.open("rb") as src, lzma.open(ROWS,"wb",preset=7) as out:
                shutil.copyfileobj(src,out)
        with lzma.open(ROWS) as src:
            check(path.read_bytes()==src.read(),"different catalogue")
    store(REPORT,report,args.write)
    print("Five pairs",report["profiles"],"prefixes, maximum",report["maximum"])
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
