"""Decimal peak depth at spacing twelve.

Two C++ calculations bound the gain preceding a failed reference sum and
enumerate the twenty-two-digit middles at the crossing. This driver constructs
the terminal rows, checks every survivor and runs the short reverse trees.
"""
from __future__ import annotations
import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_ceiling as c, decimal_fixed as f  # noqa: E402
from scripts import decimal_exterior as e  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_peaks.json"
db = c.t.db
PLAN = ((0, 4, 2, 0), (5, 7, 2, 0), (8, 9, 2, 3), (10, 10, 3, 4), (11, 12, 4, 4),
        (13, 14, 4, 5))
SOLVERS = ("decimal_peaks", "audit_decimal_peaks")


def terminals(ex, entries):
    """First differing pair, and the nine sums at each possible cut."""
    goals = [set() for _ in range(7)]
    assigned = Counter()
    for j, _, _ in entries:
        b, phase, path, sums = ex.data[j]
        loss = 0
        for i in range(12):
            for k, pair in enumerate(c.t.pairs(path, i)):
                if sum(pair) != c.q_at(ex, b-7+k, i):
                    loss = max(loss, 7-k)
                    break
        check(loss <= 6, "excursion too long")
        if sums == tuple(c.q_at(ex, b-7+h, phase) for h in range(7)):
            assigned[loss] += 1
        for skip in range(7):
            cut = b-9-skip
            word = tuple(c.q_at(ex, cut+h, phase) for h in range(2+skip))+sums[:7-skip]
            d = (cut-34+3*(phase//4))%9
            code = sum(q*19**k for k, q in enumerate(word))
            goals[skip].add((d, phase%4, code))
    check(assigned == {0:36, 1:52, 2:3}, "reference endpoints")
    check(all(v <= u for u, v in zip(goals, goals[1:])) and len(goals[-1]) == 36,
          "non-nested terminal sets")
    lines = "".join(f"{d} {i} {k}\n"
                    for d, i, k in sorted(goals[1]))
    return lines, [len(v) for v in goals]


def parse(text):
    fixed, tips, counts = [], set(), {}
    for line in text.splitlines():
        key, *xs = line.split()
        z = list(map(int, xs))
        if key == "F":
            d, code, q, stop = z
            check(0 <= d < 9 and 0 <= code < 19**9 and 0 <= q < 361 and stop >= 12 and
                  tuple(z) not in tips, "invalid crossing case")
            tips.add(tuple(z))
        elif key == "D":
            i, fail, hit = z
            check(i >= 0 and min(fail, hit) >= 0 and i not in counts, "duration")
            counts[i] = [fail, hit]
        else:
            fixed.append((key, z))
    check([key for key, z in fixed] == ["B", "P", "T"], "solver format")
    graph, potential, trials = (z for _, z in fixed)
    check(potential[1:] == [8, 7], "gain bound")
    by_time = Counter(t for d, code, q, t in tips)
    check(all(hit == by_time[i] for i, (fail, hit) in counts.items()) and
          sum(hit for fail, hit in counts.values()) == len(tips), "crossing frequency")
    check(sum(sum(v) for v in counts.values()) == trials[1] == 361*trials[0],
          "incomplete middle count")
    data = "".join(" ".join(map(str, v))+"\n" for v in sorted(tips))
    result = dict(graph=graph, potential=potential, trials=trials,
                  durations=[counts.get(i, [0, 0]) for i in range(max(counts)+1)],
                  cases=len(tips), sha256=sha256(data.encode()).hexdigest())
    return result, tips


def paired(s):
    """Store a single digit as 20 to 29, and an empty centre as 19."""
    return f.dl.sums(s)+((20+int(s[len(s)//2]),) if len(s)%2 else (19,))


def value(q):
    return f.dl.sample(q[:-1], str(q[-1]-20) if q[-1] != 19 else "")


def advance(table, node):
    d, t, q = node
    a, b, _ = table[4*d+t]
    s = value(q)
    z = int(s or "0")+int(s[::-1] or "0")+a*10**len(s)+b
    width = len(s)+(t == 3)
    if 0 <= z < 10**width:
        return (d+3*(t == 3))%9, (t+1)%4, paired(str(z).zfill(width) if width else "")
    return None


def starting(table, tips):
    nodes = set()
    for d, code, center, stop in sorted(tips):
        q = tuple(code//19**j%19 for j in range(9))
        start = (d, 0, q+(center%19, center//19, 19))
        check(start not in nodes, "duplicate initial profile")
        nodes.add(start)
        seen = []
        node = start
        for t in range(stop+1):
            check(node is not None, "exterior failed")
            if t >= 12:
                check((node[2][:10] == seen[t-12]) == (t == stop), "first repetition")
            seen.append(node[2][:10])
            node = advance(table, node)
    return nodes


def predecessors(y, n, u):
    """Input sums of an n-digit middle, with exact short last column."""
    if n < 2:
        for q in ((19,) if not n else range(20, 30)):
            if e.TABLE[u][q] >> y[0] & 1:
                yield (q,)
        return
    for q, v in e.incoming(u, e.SUMS)[y[0]]:
        for tail in predecessors(y[1:], n-2, v):
            yield (q,)+tail


def rewind(table, node):
    d, phase, after = node
    gain = int(phase == 0)
    # Retract the observation cut by three pairs when undoing a gain.
    for _ in range(3*gain):
        d = (d-1)%9
        after = (table[4*d+phase][2],)+after
    target = d, phase, after
    k, t = (d-3*gain)%9, (phase-1)%4
    a, b, _ = table[4*k+t]
    u = e.pack("H" if gain else "O", a, b)
    n = 2*(len(after)-1)+int(after[-1] != 19)-gain
    for word in predecessors(after, n, u):
        prev = k, t, word
        check(advance(table, prev) == target, "reverse step")
        yield prev


def short_targets(ex, entries, gap):
    """A comparison to depth b starting at width 2b or 2b+1."""
    nodes = set()
    for j, _, row in entries:
        b, i, _, _ = ex.data[j]
        extra = 10+3*(2-gap)
        for digit in ("0123456789" if gap else ("",)):
            x = ex.seed(j, b, digit)
            y = c.t.halves.images(x, 12)[-1]
            if f.exterior_sums(x, b) != f.exterior_sums(y, b) or f.signature(x, b) != row:
                continue
            cut = b-extra
            d = (cut-34+3*(i//4))%9
            nodes.add((d, i%4, paired(x[cut:-cut])))
    return nodes


def margin(table, nodes):
    """If w = 2b-1, the case still at issue has b-a <= 10. At round
    boundaries the ends through b-10 are regular. In this check the
    cut is at b-19 and the first full comparison at b can only begin
    at step twelve or later.
    """
    counts = Counter()
    for node in nodes:
        d, t, q = node
        check(len(value(q)) == 37, "short boundary")
        outer = tuple(table[4*((d+j)%9)+t][2] for j in range(9))
        previous = None
        for i in range(20):
            if node is None or node[2][:9] != outer:
                counts[i] += 1
                break
            if i:
                check(node[2][:19] != previous, "peak at short boundary")
                previous = node[2][:19]
            for _ in range(12):
                node = advance(table, node)
                if node is None:
                    break
        else:
            raise ValueError("increase boundary guard")
    return [counts[i] for i in range(max(counts)+1)]


def backwards(table, nodes, crossing):
    widths, edge = [len(nodes)], []
    for step in range(1, 14 if crossing else 13):
        nodes = {u for v in nodes for u in rewind(table, v)}
        widths.append(len(nodes))
        if crossing and 9 <= step <= 12:
            edge.append(margin(table, nodes))
        if not nodes:
            break
    check(not nodes, "surviving ancestor")
    return widths, edge


def large(folder, read, ex, entries):
    text, counts = terminals(ex, entries)
    table = c.frames(ex)
    source = folder/"goals"
    expected = "".join(f"{a} {b} {q}\n" for a, b, q in table)+text
    if not read:
        source.write_text(expected)
    check(source.read_text() == expected, "terminal sum input")
    results = []
    for name in SOLVERS:
        file = folder/name
        if not read:
            db.run(name, source=source, output=file)
        results.append(parse(file.read_text()))
        print(name, results[-1][0]["graph"], len(results[-1][1]), flush=True)
    check(results[0] == results[1], "independent graph or crossing results")
    data, tips = results[0]
    data["terminal_counts"] = counts
    data["early"] = [backwards(table, short_targets(ex, entries, j), False)[0] for j in (0, 1)]
    data["backwards"], data["boundary"] = backwards(table, starting(table, tips), True)
    return data


def short_runs(folder, read, entries, doubles):
    source, both = folder/"entries.txt", folder/"pairs.txt"
    for file, text in zip((source, both), f.inputs(entries, doubles), strict=True):
        if not read:
            file.write_text(text)
        check(file.read_text() == text, "changed exterior input")
    verified = json.loads(f.REPORT.read_text())
    counts = {0: len(entries)}
    for depth in sorted({k for _, _, _, k in PLAN if k}):
        out = folder/f"filter{depth}.txt"
        if not read:
            db.run("decimal_filter", depth, source=both, output=out)
        check(db.digest(out) == verified["filters"][str(depth)], "unverified short filter")
        counts[depth] = verified["prefixes"][str(depth)]
    tags = {j for j, _, _ in entries}
    hits = []
    for lo, hi, threshold, depth in PLAN:
        out = folder/f"search{lo}.txt"
        if not read:
            db.run("decimal_fixed", lo, hi, threshold, depth, folder/f"filter{depth}.txt",
                   source=source, output=out)
        saved, totals = f.collect(out, tags, lo, hi, threshold, depth, counts[depth])
        for m in range(lo, hi+1):
            check(totals[m] == verified["survival"][m] and not totals[m][-1], "fixed census")
        hits.extend(saved)
    return sorted(hits)


def excesses(x, d, r):
    """The first image only uses the pair sums. Initial matching
    digits can therefore be copied up to the first sum mismatch.
    Subsequent digit comparisons have no such freedom.
    """
    for i in range(r+1):
        y = x
        for _ in range(12):
            y = str(int(y)+int(y[::-1]))
        check(len(y) == len(x)+3 or i == r, "gain")
        good = y[:d] == x[:d] and y[-d:] == x[-d:]
        if i == r:
            check(not good and f.exterior_sums(x, d) != f.exterior_sums(y, d),
                  "unreported round")
            return
        check(good or f.exterior_sums(x, d) == f.exterior_sums(y, d), "missing return")
        a, b = 0, 0 if good else -1
        for j in range(d, len(x)//2):
            if int(x[j])+int(x[-1-j]) != int(y[j])+int(y[-1-j]):
                break
            if b == a and x[j] == y[j] and x[-1-j] == y[-1-j]:
                b += 1
            a += 1
        yield a, a if i == 0 else b
        x = y


def extremal(ex):
    examples = []
    for m, j, code, r in ((0, *first(ex), 1), (1, 1875, 6, 2),
                          (8, 1096, 24724, 3), (7, 314, 40887, 3),
                          (11, 2512, 8619418, 4)):
        d = ex.data[j][0]
        x = ex.seed(j, d, f.dl.sample(*f.decode(code, m)))
        seq = c.t.halves.images(x, 12*r)[::12]
        word = seq[1]
        h = next((k for k in range(len(x)//2) if int(x[k])+int(x[-k-1]) !=
                  int(word[k])+int(word[-k-1])), len(x)//2)
        seed = word[:h]+x[h:len(x)-h]+word[-h:]
        orbit = c.t.halves.images(seed, 12*r)
        check(orbit[12::12] == seq[1:] and all(v != v[::-1] for v in orbit), "changed image")
        rows = orbit[::12]
        result = {}
        for name in ("sums", "digits"):
            depths = []
            for u, v in zip(rows, rows[1:]):
                n = len(u)//2
                if name == "sums":
                    a, b = f.exterior_sums(u, n), f.exterior_sums(v, n)
                else:
                    a, b = list(zip(u, u[::-1])), list(zip(v, v[::-1]))
                depths.append(next((i for i in range(n) if a[i] != b[i]), n))
            check(min(depths) >= d, "example depth")
            result[name] = depths
        examples.append(dict(start=seed, width=len(seed), **result))
    return examples


def first(ex):
    hits = f.one(ex, f.outside(ex)[0])
    (_, j, o, _), = (h for h in hits if h[0] == 0)
    return j, o


def score(ex, hits):
    @cache
    def outer(j):
        d = ex.data[j][0]
        x = ex.seed(j, d, "")
        return d, x[:d], x[d:]

    minima, cover = {}, Counter()
    digest = sha256()
    for begin in range(0, len(hits), 12500):
        batch = hits[begin:begin+12500]
        records = []
        for m, j, code, r in batch:
            d, a, b = outer(j)
            x = a+f.dl.sample(*f.decode(code, m))+b
            records.append((d, r, x))
        with TemporaryDirectory() as folder:
            file = Path(folder)/"short"
            file.write_text("".join(f"{d} {r} {x}\n" for d, r, x in records))
            check_rows = db.run("audit_decimal_peaks", "--short", source=file).splitlines()
        for hit, rec, line in zip(batch, records, check_rows, strict=True):
            m, j, code, r = hit
            depths = list(excesses(rec[2], rec[0], r))
            check(list(map(int, line.split())) == [v for pair in depths for v in pair],
                  "independent digit and sum comparisons")
            digest.update(f"{m} {j} {code} {r} {line}\n".encode())
            for i in range(2, r+1):
                if m > (9, 10, 14)[min(i, 4)-2]:
                    continue
                cover[i, m] += 1
                for k in (0, 1):
                    vals = [pair[k] for pair in depths[:i]]
                    if min(vals) < 0:
                        continue
                    val = 3*m-5*max(vals)
                    key = (i, m, k)
                    minima[key] = min(minima.get(key, val), val)
        print("checked", begin+len(batch), flush=True)
    rows = [[i, m, count, minima[i, m, 0], minima.get((i, m, 1))]
            for (i, m), count in sorted(cover.items())]
    for i, m, count, s, d in rows:
        check(s >= (3, 4, 8)[min(i, 4)-2] and (d is None or d >= (3, 6, 8)[min(i, 4)-2]),
              "short bound")
    return dict(rows=rows, profiles=len(hits), sha256=digest.hexdigest())


def program(examples):
    lines = ["""import DecimalTrackFrames
import DecimalPeaks

-- Generated from the equality cases by scripts/decimal_peaks.py.
namespace DecimalPeaks
open Coded EndPattern DecimalLifetime DecimalTracking

def measure (u v : Word 10) (s d : Nat) : Bool :=
  let sums := fun x : Word 10 => List.zipWith (fun a b => a.val + b.val) x x.reverse
  let digits := fun x : Word 10 => List.zip x x.reverse
  let same := fun k => (sums u).take k == (sums v).take k
  let equal := fun k => (digits u).take k == (digits v).take k
  let limit := u.length / 2
  decide (v.length = u.length + 3 ∧ 71 ≤ d ∧ d ≤ s ∧ s ≤ limit) &&
    same s && (decide (s = limit) || !same (s+1)) &&
    equal d && (decide (d = limit) || !equal (d+1))

def Depths : List (Nat × Nat) → Nat → Prop
  | [], _ => True
  | (s,d)::xs, n =>
    let y := Ordinary.orbit 10 n 12
    measure (digits ten n).reverse (digits ten y).reverse s d = true ∧ Depths xs y

theorem takeRound {p : Row 10} {es : List (Action 10)} {u : Word 10}
    {s d : Nat} {xs : List (Nat × Nat)} (z : Word 10) (ys : List Nat)
    (edge : exterior p 12 p 0 es = true) (size : es.length = 12)
    (good : p.good) (cert : ends z es ys u.length (total u) = true)
    (test : measure (word p 3 u) (word p 3 z) s d = true)
    (last : Depths xs (num p 3 z)) :
    Depths ((s,d)::xs) (num p 3 u) := by
  have hop := (follow (x:=u) edge cert (by omega) 3).1
  rw [size] at hop
  rw [Depths, Ordinary.orbit_eq ten, hop, (actual ten good _ _).2, (actual ten good _ _).2]
  exact ⟨test,last⟩

set_option maxRecDepth 24576
set_option maxHeartbeats 32000000
"""]
    keys = []
    for j, ex in enumerate(examples):
        seed, n = ex["start"], ex["width"]
        pairs = list(zip(ex["sums"], ex["digits"], strict=True))
        i = c.t.halves.phase(seed)
        row = f"row{i}"
        h, u, v, l = c.t.halves.frames()[i]
        images = c.t.halves.images(seed, 12*len(pairs))

        def digits(x):
            check(x[:61] == h+3*u and x[-61:] == 3*v+l, "example frame")
            return f.dl.numeral_list(x[61:-61])

        base = f"num {row} 3 {digits(seed)}"
        name = f"example{j+1}"
        keys.append(name)
        lines.extend([f"theorem {name} :", f"    Ordinary.width 10 {seed} = {n} ∧",
                      f"    Depths {pairs} {seed} := by",
                      f"  have start : {base} = {seed} := by decide +kernel",
                      "  rw [← start]", "  constructor",
                      f"  · rw [Ordinary.width_eq ten, ← List.length_reverse,",
                      f"      (actual ten (p:={row}) (by decide +kernel) 3 _).2]",
                      "    decide +kernel"])
        for a in range(0, len(images)-1, 12):
            values = [str(int(x[61:-61])) for x in images[a+1:a+12]]
            lines.extend([f"  refine takeRound (p:={row}) {digits(images[a+12])}",
                          "    ["+",\n     ".join(values)+"]",
                          f"    edge{i} (by decide +kernel) (by decide +kernel)",
                          "    (by decide +kernel) (by decide +kernel) ?_"])
        lines.extend(["  trivial", f"#print axioms {name}", ""])
    return "\n".join(lines+["end DecimalPeaks",""]), keys


def proof(examples, write):
    batch = f.batch
    modules = (*batch.MODULES[:-1], "DecimalTrackFrames", "DecimalPeaks", "DecimalPeakExamples")
    code, names = program(examples)
    file = ROOT/"formal/DecimalPeakExamples.lean"
    if write:
        file.write_text(code)
    check(file.read_text() == code, "example statements changed")
    replay = batch.proof_replay
    keys = ["charge", "allCuts", "wide", "peaks", "gap"] + names
    with TemporaryDirectory() as tmp:
        info = replay.verify(Path(tmp), modules, ["DecimalPeaks."+k for k in keys])
    info["inputs"] = {m: replay.replay.digest(ROOT/"formal"/(m+".lean")) for m in modules}
    store(ROOT/"results/decimal_peaks_lean.json", info, write)
    print("Replayed", info["declarations_checked"], "declarations", flush=True)


def verify(folder, read):
    folder.mkdir(parents=True, exist_ok=True)
    ex = f.t.Exterior()
    entries, pairs, _ = f.outside(ex)
    bounds = large(folder, read, ex, entries)
    small = score(ex, short_runs(folder, read, entries, pairs))
    examples = extremal(ex)
    for data, expected in zip(examples, [(0, 0), (3, 3), (4, 9), (6, 6), (8, 8)], strict=True):
        for mode, k in zip(("sums", "digits"), expected, strict=True):
            depths = data[mode]
            check(3*data["width"] == 5*max(depths)+min(depths)+k, "sharp example")
    return dict(large=bounds, small=small, examples=examples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--read", type=Path, help="check previously retained search outputs")
    group.add_argument("--keep", type=Path, help="retain the inputs and search outputs")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        data = verify(args.read or args.keep or Path(tmp), bool(args.read))
    store(REPORT, data, args.write)
    if args.lean:
        proof(data["examples"], args.write)


if __name__ == "__main__":
    main()
