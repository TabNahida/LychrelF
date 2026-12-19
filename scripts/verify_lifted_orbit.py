#!/usr/bin/env python3
"""Independent arithmetic and path tests for the 50 binary orbit codes."""
from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.lifted_languages import LANGUAGES, check, expand
from scripts.lifted_orbit import constructor
from scripts.verify_short_periods import check_seed

REPORT = ROOT/"results/lifted_orbit_codes.json"


def audit(row):
    graph, end = expand(row)
    g = constructor(row)
    u = g.loops[0][0][0]
    check(g.loops[1][0][0] == u and len({t[0][2] for t in g.loops}) == 2, "first choice")
    for i, path in enumerate((g.entry, *g.loops, g.exit)):
        v = 0 if i==0 else u
        for a,b,label in path:
            check(a==v and graph[a][label]==b, "walk")
            v = b
        check(v == (end if i==3 else u), "endpoints")
        if i in (1,2):
            check(all(a!=u for a,b,label in path[1:]), "early return")
    check(g.exit[-1][0]!=end, "noncanonical exit")
    letters = [len(t) for t in g.loops]
    common = len(g.entry)+len(g.exit)
    seeds = set()
    for code in ("","0","1","01","10"):
        full = g.family(code, False)
        short = g.family(code, True)
        check(full.width == common+sum(letters[int(a)] for a in code), "width")
        check_seed(full.base,tuple(map(int,full.schedule)),full.digit,list(full.seed))
        for k in (0,1):
            check(all(w != w[::-1] for w in short.phases(k)), "short mismatch")
        seeds.add(short.seed)
    check(len(seeds)==5, "collision")
    if g.base==608818487:
        check((len(g.entry), letters, len(g.exit)) == (18,[33,34],1), "short binary code")
    return dict(base=g.base, period=g.period, vertex=u, entry=len(g.entry),
                turns=letters, exit=len(g.exit), short_digits=2*(common-1))


def verify():
    rows = json.loads(LANGUAGES.read_text())["rows"]
    data = [audit(row) for row in rows if row["kind"]=="exponential"]
    return dict(counts=Counter(str(r["period"]) for r in data), codes=data)


if __name__ == "__main__":
    report = verify()
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(report["counts"])
