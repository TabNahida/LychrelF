"""Eight-step decimal insertions and consecutive returns at all widths."""
from __future__ import annotations

import argparse
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts.decimal_palindrome import encode, layer, rotate  # noqa: E402
from scripts.decimal_spacing import add  # noqa: E402
from scripts.decimal_streams import EIGHT, components, labels, radial  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402

REPORT = ROOT/"results/decimal_insertions.json"
TABLE = ROOT/"results/decimal_insertions.tsv"


def middle(s, cut, word):
    """One return at the given oriented cut, with exact intermediate widths."""
    width = len(word)
    z = int(word or "0")
    for bit, (a, d) in zip(s, cut, strict=True):
        rev = int(str(z).zfill(width)[::-1])
        z += rev + a*10**width + d
        width += int(bit)
        if not 0 <= z < 10**width:
            return None
    return str(z).zfill(width)


def exclude(s, cut):
    """Take the open closure. A length 0 or 1 cap would refute exclusion."""
    queue = [cut]
    seen = {cut}
    for u in queue:
        for c in [""]+list("0123456789"):
            check(middle(s, u, c) is None, "nonempty language")
        for v in layer(s, u, None):
            if v not in seen:
                queue.append(v)
                seen.add(v)
    return len(seen)


def signature(cuts):
    return sha256("".join(w+"\n" for w in sorted(encode(EIGHT,v) for v in cuts)).encode()).hexdigest()


def replacements(seq):
    """All lengths at once. seq maps depths 192 to 196 to unrotated cuts."""
    g = radial(EIGHT)
    group = components(g)[0]
    reach = set(group)
    queue = list(group)
    for u in queue:
        for v in g[u]:
            if v not in reach:
                reach.add(v)
                queue.append(v)
    check(len(reach) == 21324 and seq[194] < seq[195] == seq[196] == reach, "stability")
    lost = seq[195]-seq[194]
    check(len(lost) == 8, "last cuts")
    dead = {}
    for v in lost:
        for i in (0, 1):
            s, u = rotate(EIGHT, i), rotate(v, i)
            dead[s+" "+encode(s,u)] = exclude(s,u)
    def outputs(d, w):
        return {y for v in seq[d] for i in (0,1)
                if (y := middle(rotate(EIGHT,i), rotate(v,i), w)) is not None}
    diff = outputs(194, "0") - outputs(193, "0")
    check("40314" in diff, "one-digit separation")
    return dict(sizes=[len(seq[d]) for d in range(192,197)], stable_sha256=signature(reach),
                empty_cuts=dict(sorted(dead.items())), new_from_zero=sorted(diff))


def instance(s, cut, word, d, layers, output):
    """Recover a path at a prescribed depth and replay all eight full additions."""
    i = int(s[0])
    g = radial(EIGHT)
    target = rotate(cut, -i)
    parents = defaultdict(list)
    for u, vs in g.items():
        for v in vs:
            parents[v].append(u)
    h, l = "", ""
    for j in range(d-1, -1, -1):
        old = min(u for u in parents[target] if u in layers[j])
        a, b = labels(old, target)[i]
        h, l = str(a)+h, l+str(b)
        target = old
    check(not target and len(h) == len(l) == d and h[0] != "0", "recovery")
    start = h+word+l
    x = start
    for _ in range(8):
        x = add(x)
    check(x == h+output+l, "eight additions")
    return dict(depth=d, input=word, output=output, seed=start, schedule=s, cut=encode(s,cut))


def nonalternating():
    # The other necklaces can occur only at small depths. Count every rotation.
    tally = defaultdict(int)
    for growth in (2,3):
        for bits in paired.schedules(10, 8, growth):
            states = {()}
            d = 0
            while states:
                states = {w for v in states for w in radial(bits)[v]}
                d += 1
                tally[d] += len(states)*period(bits)
                check(d <= 13, "long nonalternating prefix")
    return tally


def period(s):
    return (s+s).index(s,1)


def census(audit):
    """Two time orientations suffice. Count paths directly for one return."""
    g = radial(EIGHT)
    edges = {u: [(v, *(sum(pair) for pair in labels(u,v)[:2])) for v in vs]
             for u,vs in g.items()}
    table = {v: tuple(middle(rotate(EIGHT,i), rotate(v,i), "") for i in (0,1))
             for v in g if v}
    ways = {(): (1,1,1)}
    layers = [{()}]
    other = nonalternating()
    spectra = {}
    for d in range(1,201):
        after = {}
        for u,(c,a,b) in ways.items():
            for v,q,r in edges[u]:
                old,x,y = after.get(v, (0,0,0))
                after[v] = (c+old, x+a*(min(q+1,19-q)-int(not u and q<=9)),
                             y+b*(min(r+1,19-r)-int(not u and r<=9)))
        stable = after.keys() == ways.keys() and not other[d]
        ways = after
        layers.append(set(ways))
        outputs = {w for v in ways for w in table[v] if w is not None}
        if d >= 192:
            spectra[d] = outputs
        audit.append(f"S {d} {2*len(ways)+other[d]} {int(stable)} {len(outputs)}")
    check(spectra[193]-spectra[192] == {"4674"} and
          all(spectra[d] == spectra[193] for d in range(193,201)), "insertion threshold")
    counts = defaultdict(lambda: [0,0,0,0])
    for v,(n,t,u) in ways.items():
        for i,w in enumerate(table[v]):
            if w is not None:
                counts[w][i] += n
                counts[w][2+i] += (t,u)[i]
    totals = [sum(r) for r in zip(*counts.values(),strict=True)]
    sizes = [sum(r[i] > 0 for r in counts.values()) for i in (0,1)]
    check(len(counts) == 560 and sizes == [420,152] and
          all(len(w) == 4 and int(w)%3 == 0 for w in counts), "insertion classes")
    header = "word exact_O exact_H sums_O sums_H"
    lines = [header.replace(" ","\t")]
    for w,values in sorted(counts.items()):
        row = w+" "+" ".join(map(str, values))
        audit.append("V "+row)
        lines.append(row.replace(" ","\t"))
    examples = []
    for d, source, result in ((193, "", "4674"),(194, "0", "40314"),(200, "", "0000")):
        s, v = min((rotate(EIGHT,i), rotate(u,i)) for u in layers[d] for i in (0,1)
                   if middle(rotate(EIGHT,i), rotate(u,i), source) == result)
        examples.append(instance(s,v,source,d,layers,result))
    report = dict(depth=200, columns=header.split()[1:], totals=totals, sizes=sizes,
                  intersection=sum(sizes)-len(counts), distinct=len(counts), examples=examples,
                  replacements=replacements(layers))
    return report, "\n".join(lines)+"\n"


def automaton(sums, steps=8):
    """State = all (necklace, phase, cut) reached by this word of labels."""
    check(1 <= steps <= 12, "short period")
    roots = [(s,i,()) for g in range((steps+3)//4,steps//2+1)
             for s in paired.schedules(10,steps,g)
             for i in range(period(s))]
    sets = [frozenset(roots)]
    ids = {sets[0]: 0}
    graph = []
    for states in sets:
        choices = defaultdict(set)
        for s,i,u in states:
            for v in radial(s)[u]:
                pair = (labels(u,v) if s == EIGHT else paired.labels(10,paired.modes(s),u,v))[i]
                choices[sum(pair) if sums else pair].add((s,i,v))
        row = []
        for q, group in sorted(choices.items()):
            target = frozenset(group)
            if target not in ids:
                ids[target] = len(sets)
                sets.append(target)
            row.append((q,ids[target]))
        graph.append(row)
    return sets, graph


def lifetimes(sets, m, record=None):
    live = [(i, w, w) for i in range(1,len(sets))
            for w in ([""] if not m else "0123456789")]
    best = [0]*len(sets)
    profile = []
    for k in range(1,101):
        after = []
        for i, w, y in live:
            choices = [v for s,j,u in sets[i] if
                       (v := middle(rotate(s,j), rotate(u,j), y)) is not None]
            check(len(choices) <= 1, "ambiguous return")
            if choices:
                after.append((i,w,choices[0]))
                if record is not None:
                    record[i,w] = k
                best[i] = k
        if not after:
            return best, live, profile
        live = after
        profile.append(len(live))
    raise ValueError("lifetime limit reached")


def pair_sums(x,d):
    return tuple(int(a)+int(b) for a,b in zip(x[:d],x[::-1]))


def least(graph, sums, m, winners, d, peak, steps=8):
    """For equal-length partial words compare the high part first, then the low."""
    level = {0: ("", "")}
    for _ in range(d):
        new = {}
        for u, (h,l) in level.items():
            for q,v in graph[u]:
                if sums:
                    a = max(q-9,int(u == 0))
                    b = q-a
                else:
                    a,b = q
                candidate = h+str(a), str(b)+l
                if v not in new or candidate < new[v]:
                    new[v] = candidate
        level = new
    start = min(level[u][0]+w+level[u][1] for u,w,_ in winners if u in level)
    check(len(start) == 2*d+m and start[0] != "0", "minimal example")
    x = start
    pals = []
    for t in range(steps*(peak+1)+1):
        if x == x[::-1]:
            pals.append(t)
        if t%steps == 0:
            ok = (pair_sums(x,d) == pair_sums(start,d) if sums else
                  (x[:d],x[-d:]) == (start[:d],start[-d:]))
            check(ok == (t <= steps*peak), "lifespan replay")
        if t == steps*peak:
            last = x
        x = add(x)
    return dict(seed=start, last=last, palindromes=pals)


def consecutive(sums, audit):
    sets, graph = automaton(sums)
    flag = int(sums)
    arcs = sum(map(len, graph))
    audit.append(f"D {flag} {len(sets)} {arcs}")
    cases, heights, winners = [], [], []
    for m in (0,1):
        best, live, profile = lifetimes(sets,m)
        audit.append(f"P {flag} {m} "+" ".join(map(str, profile)))
        heights.append(best)
        winners.append(live)
        ends = []
        for u, w, _ in live:
            (s,j,v), = sets[u]
            ends.append([w, rotate(s,j), encode(rotate(s,j),rotate(v,j))])
        cases.append(dict(middle=m, survivors=profile, final_cuts=sorted(ends), maxima=[]))
    levels = {0}
    for d in range(1,501):
        after = {v for u in levels for _,v in graph[u]}
        row = [max(best[v] for v in after) for best in heights]
        audit.append(f"B {flag} {d} {len(after)} {row[0]} {row[1]}")
        if after == levels:
            break
        for r,h in zip(cases,row,strict=True):
            r["maxima"].append(h)
        levels = after
    check(d == 196, "subset stabilization")
    for m, r in enumerate(cases):
        values = r["maxima"]
        peak = len(r["survivors"])
        check(peak == (10,18)[m] == max(values) == values[-1], "maximum rounds")
        r["first_depth"] = first = 1+values.index(peak)
        r["all_from"] = 2+max(i for i,v in enumerate(values) if v != peak)
        r["least"] = least(graph,sums,m,winners[m],first,peak)
    return dict(sums=sums, states=len(sets), edges=arcs, stable_from=d-1, cases=cases)


def report(folder=None):
    audit = []
    census_row, text = census(audit)
    rounds = [consecutive(sums,audit) for sums in (False,True)]
    if folder:
        lines = native(folder/"decimal_insertions", (), "", None).splitlines()
        check(lines == audit, "native comparison")
    return dict(census=census_row, consecutive=rounds), text


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--search", action="store_true", help="also compare the C++ search")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    check(not args.write or args.search, "use --search before writing")
    check(not args.keep or args.lean, "use --lean with --keep")
    data, text = report(args.bin_dir if args.search else None)
    store(REPORT, data, args.write)
    if args.write:
        TABLE.write_text(text)
    else:
        check(TABLE.read_text() == text, "insertion table")
    if args.lean:
        from scripts.block_replay import verify
        names = ["DecimalInsertions.even", "DecimalInsertions.odd"]
        modules = [("EndAgreement", None), ("DecimalInsertions", names)]
        with TemporaryDirectory() as tmp:
            replay, goals = verify(args.keep or Path(tmp), modules, names, REPORT)
        for r in data["consecutive"][0]["cases"]:
            check(r["least"]["seed"] in goals, "exported seed")
        store(ROOT/"results/decimal_insertions_lean.json", replay, args.write)
    print("Verified 560 insertions. Sharp return counts at multiples of eight:", 10, 18)


if __name__ == "__main__":
    main()
