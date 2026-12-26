"""Complete half matches at short decimal spacings. See docs/decimal-halves.md."""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_insertions as di  # noqa: E402
from scripts.decimal_ends import WITNESSES, phases  # noqa: E402
from scripts.decimal_streams import TWELVE  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

REPORT = ROOT/"results/decimal_halves.json"
FINITE = ROOT/"results/decimal_halves.tsv"
LEAN = ROOT/"results/decimal_halves_lean.json"
FORMAL = ROOT/"formal/DecimalHalves.lean"
BORDER = 34


def images(seed, steps):
    seq = [seed]
    for _ in range(steps):
        x = seq[-1]
        seq.append(str(int(x)+int(x[::-1])))
    return seq


def observe(p, x, n):
    """Replay until and including the first failed test."""
    d = len(x)//2
    snapshots = images(x, p*(n+1))[::p]
    frames = [(y[:d],y[-d:]) == (x[:d],x[-d:]) for y in snapshots]
    check(frames == [True]*(n+1)+[False], "literal orbit disagreement")
    return [y[d:-d] for y in snapshots[:-1]]


def small(p, sums, audit):
    """Count distinct outside labels with a specified central digit or empty center."""
    sets, graph = di.automaton(sums,p)
    flag = int(sums)
    edges = sum(map(len,graph))
    audit.append(f"D {flag} {len(sets)} {edges}")
    life = {}
    winners, profile = [], []
    for m in range(2):
        _, win, pr = di.lifetimes(sets,m,life)
        profile.append(pr)
        winners.append(win)
        audit.append(" ".join(map(str,["P",flag,m,*pr])))
    caps = defaultdict(list)
    for (i,w),n in life.items():
        caps[i].append((w,n))
    history, counts = [], []
    level = {0:1}
    outside = {0:[("","")]}
    literal = {}
    for d in range(1,151):
        history.append(level)
        after = defaultdict(int)
        extend = defaultdict(list)
        for u,n in level.items():
            for pair,v in graph[u]:
                after[v] += n
                if not sums:
                    a,b = pair
                    extend[v].extend((h+str(a),str(b)+l) for h,l in outside[u])
        if after in history:
            start = history.index(after)
            audit.append(f"R {d} {start}")
            break
        level = dict(after)
        outside = extend
        row = [[],[]]
        for i,n in level.items():
            for w,k in caps.get(i,[]):
                r = row[len(w)]
                while len(r) < k:
                    r.append(0)
                for j in range(k):
                    r[j] += n
                if not sums:
                    check(len(outside[i]) == n, "wrong multiplicity")
                    for h,l in outside[i]:
                        x = h+w+l
                        check(x not in literal, "double counting")
                        literal[x] = observe(p,x,k)
        counts.append(row)
        audit.append(" ".join(map(str,["L",d,len(level),len(row[0]),*row[0],
                                        len(row[1]),*row[1]])))
    else:
        raise ValueError("count vectors not periodic")
    extremal = []
    for m in range(2):
        k = max(len(r[m]) for r in counts)
        check(k == len(profile[m]), "greatest lifetime")
        if k:
            depth = next(i for i,a in enumerate(counts,1) if len(a[m]) == k)
            best = di.least(graph,sums,m,winners[m],depth,k,p)
        else:
            best = None
        extremal.append(dict(rounds=k, least=best))
    return dict(states=len(sets), edges=edges, cycle=[start,d-start],
                counts=counts, extrema=extremal), literal


@cache
def frames():
    """Three extra pairs move the initial phase back by four steps."""
    rows = phases(TWELVE,WITNESSES[TWELVE])
    check(len({h+l for h,u,v,l in rows}) == 12, "repeated outside")
    a,c = WITNESSES[TWELVE][4:]
    for i in range(12):
        h,u,v,l = rows[i]
        check(len(h) == len(l) == BORDER and len(u) == len(v) == 9 and
              h != l[::-1] and h[0] != "0", "asymmetric borders")
        # Reindexing the same identity three times adds the full blocks.
        p,q,r,s = rows[i-4]
        check(q[3:] == u[:6] and r[:6] == v[3:], "block rotation")
        for j in (0,3):
            def ends(t):
                left, high, low, right = rows[(t-(4 if j else 0))%12]
                return left+high[:j], low[9-j:]+right
            h,l = ends(i)
            f,g = ends(i+1)
            check(int(h)+int(l[::-1]) == 10**int(TWELVE[i])*int(f)+a[i] and
                  int(l)+int(h[::-1]) == int(g)+10**(BORDER+j)*int(c[i]), "insertion rule")
    return rows


def phase(seed):
    return next(i for i,(h,u,v,l) in enumerate(frames())
                if seed.startswith(h) and seed.endswith(l))


def pad(seed):
    """Insert three pairs, changing the outer words with the time phase."""
    h,u,v,l = frames()[phase(seed)-4]
    return h+u[:3]+seed[BORDER:-BORDER]+v[-3:]+l


def pattern_ok(seed, middle):
    i = phase(seed)
    seq = images(seed,12*(len(middle)-1))
    d = len(seed)//2
    for j,y in enumerate(seq):
        h,_,_,l = frames()[(i+j)%12]
        if not y.startswith(h) or not y.endswith(l) or len(y) < 2*BORDER:
            return False
        if j%12 == 0 and y != seed[:d]+middle[j//12]+seed[-d:]:
            return False
    return True


def shrink(seed, middle):
    check(pattern_ok(seed,middle), "missing outside")
    while len(seed)//2 >= BORDER+3:
        h,_,_,l = frames()[(phase(seed)+4)%12]
        y = h+seed[BORDER+3:-BORDER-3]+l
        if pad(y) != seed or not pattern_ok(y,middle):
            break
        seed = y
    return seed


def families(literal, counts):
    chosen = sorted((x,y) for x,y in literal.items() if 69 <= len(x)//2 < 72)
    check(len(chosen) == 39, "number of templates")
    specs, covered = [], {}
    for x, values in chosen:
        seed = shrink(x,values)
        n = len(seed)//2
        specs.append(dict(phase=phase(seed), depth=n, center=seed[BORDER:-BORDER],
                          middle=values))
        while len(seed)//2 <= len(counts):
            check(seed in literal and literal[seed] == values and seed not in covered,
                  "predicted family or lifetime")
            check(pattern_ok(seed,values), "replay of a padded orbit")
            covered[seed] = values
            step = seed
            for _ in range(3):
                step = pad(step)
            h,u,v,l = frames()[phase(seed)]
            check(step == h+u+seed[BORDER:-BORDER]+v+l, "three padding steps")
            seed = pad(seed)
    remaining = {x:v for x,v in literal.items() if x not in covered}
    for m,first in enumerate((68,69)):
        check(max(len(x)//2 for x in remaining if len(x)%2 == m)+1 == first, "threshold")
        for d in range(first,len(counts)+1):
            folded = [[0,1,0], [11,18,9]][m][d%3]
            row = counts[d-1][m]
            check(row == ([] if not folded else
                          [folded,1] if m and d%3 == 0 else [folded]), "periodic table")
    return sorted(specs,key=lambda r:(r["depth"],r["phase"],r["center"])), remaining


def census(folder=None):
    audit = []
    table = ["steps\tseed\trounds"]
    cases = []
    specs = None
    for p in range(1,13):
        if p == 8:
            continue
        audit.append(f"T {p}")
        digit, literal = small(p,False,audit)
        sums, _ = small(p,True,audit)
        # For a first success each sum-label word has one exact initial split.
        check(digit["cycle"] == sums["cycle"] and
              all(x[:1] == y[:1] for a,b in zip(digit["counts"],sums["counts"],strict=True)
                  for x,y in zip(a,b,strict=True)), "first-return bijection")
        if p == 12:
            check(digit["cycle"] == [71,3], "twelve-step period")
            specs,literal = families(literal,digit["counts"])
        else:
            check(digit["counts"][-1] == [[],[]] and digit["cycle"][1] == 1, "infinite class")
        table.extend(f"{p}\t{x}\t{len(literal[x])-1}" for x in sorted(literal,key=int))
        cases.append(dict(steps=p,digits=digit,sums=sums,finite=len(literal)))
    if folder:
        raw = native(folder/"decimal_insertions", ("--other",), "", None).splitlines()
        check(audit == raw, "C++ and Python counts")
    text = "\n".join(table)+"\n"
    return dict(cases=cases, templates=specs, frames=frames(),
                finite_sha256=sha256(text.encode()).hexdigest()), text


NAMES = ["DecimalHalves."+n for n in ("even", "double", "many")]


def template(spec):
    h,_,_,l = frames()[spec["phase"]]
    return h+spec["center"]+l


def lean_source(specs):
    """All choices, including distinctness, reduce to three sets of nine-pair pads."""
    def word(s):
        return "["+",".join(s)+"]"

    out = ["import FullHalves", "", "-- Generated by scripts/decimal_halves.py.",
           "namespace DecimalHalves", "open EndFrames FullHalves", "",
           "set_option maxHeartbeats 0", "set_option maxRecDepth 32768", ""]
    for i,row in enumerate(frames()):
        out.append(f"def r{i} : Row := ⟨"+",".join(map(word,row))+"⟩")
    out.append("")
    offsets,carries = WITNESSES[TWELVE][4:]
    def entry(name,x,history,steps):
        i = phase(x)
        d = len(x)//2
        a,b = history[0],history[steps//12]
        path = []
        for t,y in enumerate(images(x,steps)[1:]):
            j = (i+t)%12
            action = f"⟨{TWELVE[j]},{offsets[j]+1},{carries[j]},r{(j+1)%12}⟩"
            path.append("⟨"+action+","+word(y[BORDER:-BORDER])+"⟩")
        body = [x[BORDER:d],x[-d:-BORDER],a,b]
        out.append(f"def {name} : Case := ⟨r{i},"+",".join(map(word,body))+",[\n    "+
                   ",\n    ".join(path)+"]⟩\n")
    for parity,lo,hist in ((0,40,["","747"]),(1,39,["6","8142","8184471"])):
        spec, = [s for s in specs if s["middle"] == hist]
        x = template(spec)
        cases = []
        for d in range(lo,lo+9,3):
            name = "w"+str(d)
            check(len(x) == 2*d+parity, "starting width")
            entry(name,x,hist,12)
            goal = f"Inserts ({d}+9*k) 12 (Case.seed k {name}) {word(hist[0])} {word(hist[1])}"
            if parity:
                entry(name+"b",x,hist,24)
                goal += f" ∧\n    Inserts ({d}+9*k) 24 (Case.seed k {name}) [6] {word(hist[2])}"
            out.append(f"theorem at{d} (k : Nat) :\n    "+goal+" := by")
            if parity:
                out.append("  constructor")
            for j in range(1+parity):
                tag = name+("b" if j else "")
                out.append(("  · " if parity else "  ")+
                           f"exact FullHalves.insert (e:={tag}) (d:={d}) (t:={12*(j+1)}) (by decide +kernel) k")
            cases.append(f"  · rw [h]; exact ⟨_,at{d} k⟩")
            x = pad(x)
        name = "double" if parity else "even"
        result = f"Inserts d 12 x {word(hist[0])} {word(hist[1])}"
        if parity:
            result += " ∧ Inserts d 24 x [6] "+word(hist[2])
        out.extend(["",f"theorem {name} (d : Nat) (size : {lo} ≤ d) (r : d%3 = {lo%3}) :",
                    f"    ∃ x, {result} := by",
                    f"  let k := (d-{lo})/9",
                    f"  have hs : d = {lo}+9*k ∨ d = {lo+3}+9*k ∨ d = {lo+6}+9*k := by omega",
                    "  rcases hs with h|h|h",*cases,""])
    for d in range(69,78):
        keys = []
        for spec in specs:
            if not spec["middle"][0] or (spec["depth"]-d)%3:
                continue
            x = template(spec)
            while len(x)//2 < d:
                x = pad(x)
            tag = f"e{d}_{len(keys)}"
            entry(tag,x,spec["middle"],12)
            keys.append(tag)
        n = (11,18,9)[d%3]
        check(len(keys) == n, "odd population")
        out.extend([f"def cases{d} : List Case := ["+", ".join(keys)+"]",
                    f"theorem count{d} (k : Nat) : OddCount ({d}+9*k) {n} :=",
                    f"  batch (d:={d}) cases{d} k (by decide) (by decide +kernel) (by decide +kernel)",""])
    out.extend(["theorem many (d : Nat) (size : 69 ≤ d) :",
                "    OddCount d (if d%3 = 0 then 11 else if d%3 = 1 then 18 else 9) := by",
                "  let k := (d-69)/9",
                "  have hs : "+" ∨ ".join(f"d = {d}+9*k" for d in range(69,78))+" := by omega",
                "  rcases hs with "+"|".join(["h"]*9)])
    for d in range(69,78):
        out.extend([f"  · rw [show d%3 = {d%3} by omega,h]", f"    exact count{d} k"])
    out.extend(["",*("#print axioms "+n.split(".")[1] for n in NAMES),"end DecimalHalves",""])
    return "\n".join(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--keep", type=Path)
    args = ap.parse_args()
    check(not args.keep or args.lean, "--keep requires --lean")
    check(not args.write or args.search or args.lean, "--write requires --search or --lean")
    data, table = census(args.bin_dir if args.search else None)
    source = lean_source(data["templates"])
    store(REPORT,data,args.write and args.search)
    if args.write and args.search:
        FORMAL.write_text(source)
        FINITE.write_text(table)
    else:
        check(source == FORMAL.read_text() and table == FINITE.read_text(), "files")
    if args.lean:
        from scripts.block_replay import verify
        modules = [(n,None) for n in ("EndFrames","EndStep","EndReturns","FullHalves")]
        with TemporaryDirectory() as tmp:
            replay, goals = verify(args.keep or Path(tmp),modules+[("DecimalHalves",NAMES)],
                                   NAMES,REPORT)
        check("FullHalves.OddCount" in goals and "FullHalves.Inserts" in goals, "goals")
        store(LEAN,replay,args.write)
    print("Verified all short half matches outside spacing eight, including 39 templates")


if __name__ == "__main__":
    main()
