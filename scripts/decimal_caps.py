"""Smallest largest gaps in four to six twelve-step decimal comparisons.

C++ enumerates the forced prefix and fills out each remaining center.
For every hit Python recomputes the actual integers. A comparison may go
deeper than the normalized cut, especially at the shortest input widths.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from copy import copy
import json
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_fixed as fixed, decimal_neutral as neutral  # noqa: E402
from scripts import decimal_lifetime as dl, decimal_tracking as track  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_caps.json"
PROFILES = ROOT/"results/decimal_caps.txt"
# number of comparisons, gap cap, prefix length
PLAN = ((4, 16, 5), (5, 21, 7), (6, 24, 9))


def neutral_graph():
    """The neutral node and its single possible last-pair exception."""
    bits, carry, _ = dl.SYSTEMS[12]
    check(bits == track.BITS, "wrong clock")
    node = tuple((10**int(e)*int(c)-1, int(c)) for e, c in zip(bits, carry, strict=True))
    graph = track.streams.radial(bits)
    other, = [y for y in graph[node] if y != node]
    q = tuple(map(sum, track.digits(node, other)))
    check(node in graph[node] and not graph[other] and 9 not in q, "neutral successors")
    check(set(map(sum, track.digits(node, node))) == {9}, "neutral loop")
    entries = [(i, i, fixed.pack(dl.rotate(bits, i), dl.rotate(node, i))) for i in range(12)]
    lines = ["24"]
    for x in (node, other):
        for i in range(12):
            lines.append(" ".join(map(str, (71, i, *(v for z in dl.rotate(x, i) for v in z)))))
            for f in (0, 1):
                edges = [] if x == other else [(i, [9]*(1+f)), (12+i, [9]*f+[q[i]])]
                lines.append(" ".join(map(str, [len(edges), *(v for j, a in edges for v in (j, *a))])))
    return entries, "\n".join(lines)+"\n"


def regular_graph(ex):
    """Keep every cut compatible with one additional, unclosed pair."""
    rows, _, _ = fixed.outside(ex)
    live = {j for j, (_, i, path, _) in enumerate(ex.data)
            if fixed.e.possible(fixed.pack(dl.rotate(track.BITS, i), dl.rotate(path[-1], i)))}
    view = copy(ex)
    view.edges = [[[(k, q) for k, q in row if k in live] if j in live else []
                   for row in pair] for j, pair in enumerate(ex.edges)]
    with TemporaryDirectory() as tmp:
        file = Path(tmp)/"edges"
        view.write_small(file)
        return rows, file.read_text()


def write_inputs(ex, folder, read=False):
    folder.mkdir(parents=True, exist_ok=True)
    info = {}
    for typ, (rows, graph) in (("nine", regular_graph(ex)), ("neutral", neutral_graph())):
        entries, edges = folder/(typ+".txt"), folder/(typ+"_edges.txt")
        for path, data in ((entries, fixed.inputs(rows, [])[0]), (edges, graph)):
            if not read:
                path.write_text(data)
            check(path.read_text() == data, "changed input "+path.name)
        info[typ] = entries, edges, {j for j, _, _ in rows}
    return info


def files(folder, typ, rounds, f):
    stem = f"{typ}_{rounds}_{f}"
    return [folder/(stem+suffix+".txt") for suffix in ("_prefix", "_audit", "_hits")]


def search(folder, inputs, rounds, cap, depth, read, cuda):
    hits, census = [], []
    for typ, (entries, edges, tags) in inputs.items():
        if typ == "neutral" and rounds == 4:
            # Even the shallowest common depth leaves at most cap digits.
            test, = [v for v in json.loads(neutral.REPORT.read_text())["minima"]
                     if v["period"] == 12 and v["rounds"] == 4]
            check(test["gap"] > cap, "neutral threshold")
            continue
        for f in (0, 1):
            m = cap-1+f
            prefix, audit, out = files(folder, typ, rounds, f)
            if not read:
                dl.db.run("decimal_tracking", "prefixes", depth, f, rounds,
                          source=edges, output=prefix)
                dl.db.run("audit_decimal_caps", depth, f, rounds, prefix,
                          source=edges, output=audit)
                binary = "cuda_fixed" if cuda else "decimal_fixed"
                dl.db.run(binary, m, m, rounds, depth, prefix, "--cap", cap,
                          source=entries, output=out)
            size = int(audit.read_text())
            with prefix.open("rb") as fp:
                check(size == sum(int(s.split(b" ", 2)[1]) for s in fp) > 0,
                      "prefix count")
            found, totals = fixed.collect(out, tags, m, m, rounds, depth, size)
            check(not found or typ == "nine", "neutral example requires separate replay")
            hits.extend(found)
            census.append(dict(exterior=typ, gap=m, prefixes=size, filter=dl.db.digest(prefix),
                               trials=size*19**(m//2-depth)*(10 if m%2 else 1),
                               surviving_from_two=totals[m]))
            print(typ, rounds, m, size, len(found), flush=True)
    return sorted(hits), census


def matching(x, y):
    """Largest disjoint matching depths for sums and for literal digits."""
    k = len(x)//2
    for i in range(k):
        if x[i] != y[i] or x[-1-i] != y[-1-i]:
            literal = i
            break
    else:
        return k, k
    for i in range(literal, k):
        if int(x[i])+int(x[-1-i]) != int(y[i])+int(y[-1-i]):
            return i, literal
    return k, literal


def replay(ex, m, tag, code, r, shift=0):
    """The first exterior is fixed by the first return. Beyond it, the
    first digit splits can be chosen to attain any matched sum depth.
    """
    base = ex.data[tag][0]
    d = base+shift
    q, z = fixed.decode(code, m)
    seed = ex.seed(tag, d, dl.sample(q, z))
    steps = track.halves.images(seed, 12*r)
    check(all(x != x[::-1] for x in steps), "palindrome before return")
    a, b = [], []
    for j in range(r):
        x, y = steps[12*j], steps[12*(j+1)]
        u, v = matching(x, y)
        check(len(y) == len(x)+3 and u >= d, "missing base match")
        if j == 0:
            check(v >= d, "first literal match")
            v = u
        a.append(u-d)
        b.append(v-d)
    return steps, a, b


def cost(m, offsets):
    return max(m+3*j-2*v for j, v in enumerate(offsets))


def splits(q):
    return prod(min(x+1, 19-x) for x in q)


def free(x):
    """Positive inputs with the complete ordered sums and center of x."""
    q = dl.sums(x)
    return min(q[0], 19-q[0])*splits(q[1:])


def extend(x, length):
    for _ in range(length):
        x = track.halves.pad(x)
    return x


def digit_seed(steps, d, extra):
    # The first d+extra pairs must have the same split as at step twelve.
    x, y = steps[0], steps[12]
    k = d+extra
    value = y[:k]+x[k:-k][::-1]+y[-k:]
    check(dl.sums(x) == dl.sums(value) and
          str(int(value)+int(value[::-1])) == steps[1], "initial redistribution")
    return value


def verify_example(x, r, cap, literal):
    steps = track.halves.images(x, 12*r)
    depths = [matching(steps[12*j], steps[12*(j+1)])[int(literal)] for j in range(r)]
    check(min(depths) >= 71 and cost(len(x), depths) == cap, "invalid minimizing example")
    check(all(y != y[::-1] for y in steps), "palindrome in example")
    return depths


def summarize(ex, r, cap, hits, census):
    check(hits and len({hit[:3] for hit in hits}) == len(hits), "missing or repeated profiles")
    rows = {i: row for i, _, row in fixed.outside(ex)[0]}
    lists = [defaultdict(list), defaultdict(list)]
    table = []
    count = Counter()
    distinct = set()
    for m, tag, code, n in hits:
        check(n >= r and m in (cap-1, cap), "wrong gap or duration")
        d = ex.data[tag][0]
        q, _ = fixed.decode(code, m)
        steps, a, b = replay(ex, m, tag, code, r)
        check(fixed.signature(steps[0], d) == rows[tag], "first exterior")
        x = steps[0]
        label = len(x), dl.sums(x), x[len(x)//2] if len(x)%2 else ""
        check(label not in distinct, "sum classes overlap")
        distinct.add(label)
        check(cost(m, a) == cap and cost(m, b) >= cap, "smaller cap or false hit")
        table.append(" ".join(map(str, (r, m, tag, code, *a, *b)))+"\n")
        rotations = [x]
        for _ in range(3):
            rotations.append(extend(rotations[-1], 1))
        check(all(y[34+3:-34-3] == z[34:-34] for z, y in zip(rotations, rotations[1:])),
              "rotated middle")
        for literal, v in enumerate((a, b)):
            if cost(m, v) > cap:
                continue
            count[literal] += 1
            for h in range(min(v)+1):
                if h and (d+h-71)%3:
                    continue
                cut = 71-h if h else d
                w = 2*cut+m
                actual = steps
                if h:
                    actual, s, t = replay(ex, m, tag, code, r, cut-d)
                    check((s, t) == (a, b), "changed depth near the boundary")
                if literal:
                    y = digit_seed(actual, cut, h)
                    term = (splits(q[h:]),)
                else:
                    y = fixed.least(actual[0], 0, False)
                    term = (free(y),) if h else tuple(map(free, rotations))
                lists[literal][w, int(not h)*6].append((y, term))

    report = dict(rounds=r, cap=cap, census=census)
    for literal, name in enumerate(("sums", "digits")):
        cases = []
        for (w, step), values in sorted(lists[literal].items()):
            least = min(x for x, _ in values)
            check(len(least) == w, "wrong width")
            ds = verify_example(least, r, cap, literal)
            rec = dict(width=w, stride=step, profiles=len(values), least=least, depths=ds)
            if step and not literal:
                # A full rotation inserts the same nine regular pairs.
                groups = defaultdict(Counter)
                for _, (a, b, c, d) in values:
                    k, rem = divmod(d, a)
                    check(not rem and k > 0, "cycle ratio")
                    groups[k].update({0:a, 1:b, 2:c})
                rec["counts"] = [dict(factor=k, initial=[v[0], v[1], v[2]])
                                 for k, v in sorted(groups.items())]
                rec["integers"] = sum(group["initial"][0] for group in rec["counts"])
            else:
                rec["integers"] = sum(n for _, (n,) in values)
            cases.append(rec)
        check(sum(c["profiles"] for c in cases if c["stride"]) == count[literal] > 0,
              "missing unbounded families")
        report[name] = dict(profiles=count[literal], widths=cases)
    return report, "".join(table)


def verify(folder, read=False, cuda=False):
    ex = track.Exterior()
    fileset = write_inputs(ex, folder, read)
    values = []
    payload = ""
    for r, cap, k in PLAN:
        hits, totals = search(folder, fileset, r, cap, k, read, cuda)
        group, text = summarize(ex, r, cap, hits, totals)
        values.append(group)
        payload += text
    return dict(neutral=dl.db.digest(neutral.REPORT), minima=values), payload


def programs(data, *, seven=False):
    four = "enoughSeven" if seven else "enough4"
    module = "DecimalSeven" if seven else "DecimalCaps"
    lines = ["import DecimalTrackFrames", "", "-- Generated by scripts/decimal_caps.py.",
             "namespace DecimalTracking", "open Coded EndPattern DecimalLifetime",
             "set_option maxHeartbeats 30000000", "set_option maxRecDepth 32768", "",
             "theorem "+four+" {a b c : Nat} (h : 71 ≤ a + b * 4 + c) (k : Nat) :",
             "    71 ≤ a + b * (4+k) + c := by",
             "  rw [Nat.mul_add]",
             "  omega", ""]
    keys = []
    for table in data["minima"]:
        r, cap = table["rounds"], table["cap"]
        if seven:
            # Each template adds 18 digits. These three base widths
            # already give all widths 161+6k, including both short ones.
            check((r, cap) == (7, 29) and
                  [(t["width"], t["stride"]) for t in table["digits"]["widths"]] ==
                  [(161, 0), (167, 0), (173, 6)], "seven-round residues")
        for row in table["digits"]["widths"]:
            seed = row["least"]
            for j in range(3 if row["stride"] and not seven else 1):
                name = f"cap{r}_{row['width']}_{j}"
                depths = [d+3*j for d in row["depths"]]
                track.track_family(lines, keys, name, seed, depths, cap, four=four)
                seed = extend(seed, 1)
    return {module: "\n".join(lines+["end DecimalTracking", ""])}, keys


def proof(data, write, *, seven=False):
    from scripts import proof_replay
    files, keys = programs(data, seven=seven)
    keys.extend(["DecimalTracking.step", "DecimalTracking.enoughSeven" if seven
                 else "DecimalTracking.enough4"])
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
               "RunCertificate", "EndAgreement", "EndPattern", "DecimalLifetime",
               "DecimalTracking", "DecimalTrackFrames", *files)
    for name, text in files.items():
        source = ROOT/"formal"/(name+".lean")
        if write:
            source.write_text(text)
        check(source.read_text() == text, "generated certificate "+name)
    with TemporaryDirectory() as tmp:
        info = proof_replay.verify(Path(tmp), modules, keys)
    inputs = [Path("formal")/(name+".lean") for name in modules]
    info["inputs"] = {str(f):proof_replay.replay.digest(ROOT/f) for f in inputs}
    report = "decimal_seven_lean.json" if seven else "decimal_caps_lean.json"
    store(ROOT/"results"/report, info, write)
    print("Replayed", info["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--read", type=Path, help="replay retained outputs")
    group.add_argument("--keep", type=Path, help="retain graph, filters and censuses")
    parser.add_argument("--cuda", action="store_true", help="use CUDA for the center search")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        data, text = verify(args.read or args.keep or Path(tmp), bool(args.read), args.cuda)
    store(REPORT, data, args.write)
    if args.write:
        PROFILES.write_text(text)
    check(PROFILES.read_text() == text, "changed profiles")
    if args.lean:
        proof(data, args.write)


if __name__ == "__main__":
    main()
