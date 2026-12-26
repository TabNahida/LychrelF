"""Count collision-free base-nine trajectories with a growing four-digit word."""
from __future__ import annotations

import argparse
from collections import deque
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.paired import labels, modes  # noqa: E402
from scripts.word_exterior import audit, graph, parse  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

BITS = "0001100011"
PATTERN = modes(BITS)
REPORT = ROOT / "results/nine_word.json"
ORDER = 4000
SCALE = 10**14


def numeral(value, width=0):
    check(value >= 0, "negative word")
    out = ""
    while value:
        value, d = divmod(value, 9)
        out = str(d)+out
    return out.zfill(width)


def val(word):
    return int(word or "0", 9)


def step(word):
    return numeral(val(word)+val(word[::-1]))


def core(cut, word):
    """Apply ten interior equations with their actual overflow schedule."""
    out = [word]
    for bit, (a, d) in zip(BITS, cut, strict=True):
        x = out[-1]
        y = numeral(val(x)+val(x[::-1])+a*9**len(x)+d, len(x)+int(bit))
        check(len(y) == len(x)+int(bit), "interior width")
        out.append(y)
    return out


def factor(x, y, z):
    for j in range(len(x)+1):
        block = y[j:j+4]
        if y == x[:j]+block+x[j:] and z == x[:j]+block*2+x[j:]:
            return x[:j], block, x[j:]
    raise ValueError("no fixed insertion site")


def motifs(cut):
    # A necessary test at zero and one copy for all reachable cuts.
    try:
        x = core(cut, "")
        y = core(cut, x[-1])
    except ValueError:
        return None
    if y[-1] != x[-1]*2:
        return None
    z = core(cut, y[-1])
    rows = [factor(*s) for s in zip(x, y, z)]
    # The identities at zero and one now extend to all k by affinity.
    for k in (2, 11):
        real = core(cut, x[-1]*k)
        check(real == [p+w*k+r for p, w, r in rows], "larger sample")
    pre, words, post = zip(*rows[:-1])
    return dict(prefixes=pre, motifs=words, suffixes=post)


def useful(adj, targets):
    incoming = [[] for _ in adj]
    for i, row in enumerate(adj):
        for j in row:
            incoming[j].append(i)
    seen = set(targets)
    work = list(targets)
    for v in work:
        for i in incoming[v]:
            if i not in seen:
                seen.add(i)
                work.append(i)
    return {v: [j for j in adj[v] if j in seen] for v in sorted(seen)}


def pairs(states, path):
    rows = [labels(9, PATTERN, states[i], states[j]) for i, j in zip(path, path[1:])]
    return [("".join(str(row[t][0]) for row in rows),
             "".join(str(row[t][1]) for row in rows[::-1])) for t in range(10)]


def check_edges(states, graph):
    """Check each digit pair, including the transition from phase 9 back to 0."""
    for u, row in graph.items():
        check(len(set(row)) == len(row), "ambiguous productive edge")
        old = states[u] or ((0, 0),)*10
        for v in row:
            ds = labels(9, PATTERN, states[u], states[v])
            for i, (h, x) in enumerate(ds):
                q = h+x
                y, w = ds[(i+1) % 10]
                a, c = old[i]
                A, C = states[v][i]
                check(0 <= h < 9 and 0 <= x < 9 and (u or h), "input pair")
                check(q+9*a == A+9**int(BITS[i])*y and q+c == w+9*C, "cut update")
    prefix = [0]
    while len(graph[prefix[-1]]) == 1:
        prefix.append(graph[prefix[-1]][0])
        check(len(prefix) <= len(graph), "no branch")
    shared = pairs(states, prefix)
    return [next(j for j, (x, y) in enumerate(zip(a, b[::-1])) if x != y) for a, b in shared]


def series(data, dimension):
    """Find a rational generating function and certify it by Cayley-Hamilton.

    The first 512 terms only propose a denominator. All identities below
    use integer arithmetic and include a full matrix dimension past its
    last possible transient.
    """
    poly, old = [Fraction(1)], [Fraction(1)]
    pivot, shift, order = Fraction(1), 1, 0
    for n in range(512):
        error = sum(a*data[n-i] for i, a in enumerate(poly))
        if not error:
            shift += 1
            continue
        previous = poly.copy()
        poly.extend([Fraction(0)]*max(0, shift+len(old)-len(poly)))
        for j, a in enumerate(old):
            poly[j+shift] -= error*a/pivot
        if 2*order <= n:
            old, pivot, order, shift = previous, error, n+1-order, 1
        else:
            shift += 1
    check(poly[0] == 1 and all(q.denominator == 1 for q in poly), "denominator")
    q = list(map(int, poly))
    while not q[-1]:
        q.pop()
    terms = [(j, x) for j, x in enumerate(q) if x]
    p = [sum(x*data[i-j] for j, x in terms if j <= i) for i in range(len(data))]
    while p and not p[-1]:
        p.pop()
    check(p and max(len(p), len(q)-1)+dimension <= len(data), "not a certified identity")
    return dict(numerator=p, denominator=q)


def count(graph, targets, known, first):
    """Count backwards from the target. Compare with a separate forward calculation."""
    ids = {v: i for i, v in enumerate(graph)}
    edges = [(ids[u], ids[v]) for u in graph for v in graph[u]]
    goal = [ids[v] for v in targets]
    n = len(ids)
    rows = [int(i in goal) for i in range(n)]
    front = [1]+[0]*(n-1)
    history = deque(maxlen=12)
    double = None
    for d in range(ORDER+1):
        check(known[d] == rows[0] == sum(front[i] for i in goal), "path count")
        check((known[d] == 0) if d < 60 else known[d] >= 2**((d-60)//12), "initial bound")
        if double is None and d >= 12 and all(y >= 2*x for x, y in zip(history[0], front)):
            double = d
        if d == ORDER:
            break
        history.append(front)
        f, r = [0]*n, [0]*n
        for i, j in edges:
            f[j] += front[i]
            r[i] += rows[j]
        front, rows = f, r
    check(double == first == 587, "doubling index")
    # Nonnegative multiplication propagates both inequalities to all later depths.
    check(all(y == 0 or x > 0 for x, y in zip(history[-1], front)), "support")
    quotients = {y*SCALE//x for x, y in zip(history[-1], front) if x}
    check(len(quotients) == 1, "growth interval")
    lower, = quotients
    return dict(depth=ORDER, lower=lower, upper=lower+1, scale=SCALE,
                double_from=double-12,
                generating_function=series(known, n),
                sample={str(2*d): known[d] for d in (60, 61, 64, 65, 66, 78, 100, 150, 200, 500, 1000)})


def shortest(graph, u, ends):
    pred = {u: None}
    queue = [u]
    for i in queue:
        if i in ends:
            path = []
            while i is not None:
                path.append(i)
                i = pred[i]
            return path[::-1]
        for j in graph[i]:
            if j not in pred:
                pred[j] = i
                queue.append(j)
    return []


def binary(states, graph, targets):
    """Find two readable walks returning to one cut on the shortest path."""
    end, = [v for v, core in targets.items() if core["motifs"][0] == "5830"]
    path = shortest(graph, 0, {end})
    best = []
    for j, u in enumerate(path[:-1]):
        if len(graph[u]) < 2:
            continue
        for v in graph[u]:
            loop = shortest(graph, v, {u})
            if loop:
                best.append((j, [u]+loop))
    j, = {j for j, path in best if len(path) == 36 and
          any(j == i and len(w) == 38 for i, w in best)}
    a, = [p for i, p in best if i == j and len(p) == 36]
    b, = [p for i, p in best if i == j and len(p) == 38]
    outer, zero, one, inner = (pairs(states, p) for p in (path[:j+1], a, b, path[j:]))
    check(j == 36 and len(path) == 62, "changed anchor")
    check(all(not x[0].startswith(outer[0][0]) for x in outer[1:]), "phase collision")
    fronts = [s[0][0] for s in (zero, one, inner)]
    check(all(sum(z.startswith(x) for z in fronts) == 1 for x in fronts), "prefix ambiguity")
    rows = []
    cut = states[path[j]]
    for i in range(10):
        motif = targets[end]["motifs"][i]
        suffix = targets[end]["suffixes"][i]
        rows.append(dict(outer=outer[i], zero=zero[i], one=one[i],
                         inner=(inner[i][0]+targets[end]["prefixes"][i], suffix+inner[i][1]), motif=motif,
                         overflow=int(BITS[i]), insert=int(i == 9), alpha=cut[i][0], carry=cut[i][1]))
    for bits in ("", "0", "1", "10100", "11011001"):
        for k in (0, 1, 3):
            word = make(rows[0], bits, k)
            for row in rows:
                check(word == make(row, bits, k) and word != word[::-1], "sample")
                word = step(word)
            check(word == make(rows[0], bits, k+1), "ten steps")
    return rows


def make(row, bits, k):
    x, y = row["inner"]
    word = x+row["motif"]*k+y
    for digit in bits[::-1]:
        u, v = row["one" if digit == "1" else "zero"]
        word = u+word+v
    return row["outer"][0]+word+row["outer"][1]


def first_words(states, graph, targets, depth):
    layers = [set(targets)]
    for _ in range(depth):
        layers.append({v for v in graph if any(j in layers[-1] for j in graph[v])})

    def grow(path, d):
        if d == 0:
            yield path
            return
        for v in graph[path[-1]]:
            if v in layers[d-1]:
                yield from grow(path+[v], d-1)
    words = []
    for path in grow([0], depth):
        rows = pairs(states, path)
        end = targets[path[-1]]
        word = "".join(rows[0])
        original = word
        for i, (x, y) in enumerate(rows):
            check(word == x+end["prefixes"][i]+end["suffixes"][i]+y and word != word[::-1], "sample path")
            word = step(word)
        check(word == rows[0][0]+end["motifs"][0]+rows[0][1], "first return")
        words.append(original)
    check(len(set(words)) == len(words), "coincident initial words")
    return sorted(words)


def build(folder):
    data = subprocess.check_output([folder/"word_exterior"],
                                   input=f"9 {PATTERN} - 4 {ORDER}\n", text=True)
    lines = iter(data.splitlines())
    primary = parse(lines, 10)
    states, adj = graph(9, PATTERN)
    check(audit(states, adj, 4) == primary, "raw walk census")
    ids = {s: i for i, s in enumerate(states)}
    targets = {i: words for i, s in enumerate(states) if i and (words := motifs(s))}
    check(len(targets) == 6, "end cuts")
    raw = []
    for _ in targets:
        mark, *fields = next(lines).split()
        check(mark == "T" and len(fields) == 20, "terminal cut")
        it = iter(map(int, fields))
        raw.append(ids[tuple(zip(it, it))])
    check(sorted(raw) == sorted(targets), "terminal disagreement")
    live = useful(adj, targets)
    tag, v, e = next(lines).split()
    check(tag == "N" and (len(live), sum(map(len, live.values()))) == (int(v), int(e)), "trim")
    known = [int(next(lines)) for _ in range(ORDER+1)]
    tag, first = next(lines).split()
    check(tag == "B" and next(lines, None) is None, "count protocol")
    counts = count(live, targets, known, int(first))
    rows = binary(states, live, targets)
    prior = make(rows[0], "", 0)
    early, = first_words(states, live, targets, 60)
    split = first_words(states, live, targets, 65)
    w = early
    for _ in range(5):
        w = step(w)
    check(w == prior and len(split) == 2, "shorter entrance")
    for _ in range(20):
        prior = step(prior)
    check(prior in split, "prior orbit missing")
    return dict(base=9, overflow=BITS, raw_vertices=primary[0], raw_edges=primary[1],
                vertices=len(live), edges=int(e), first_mismatch=check_edges(states, live),
                targets=[dict(cut=states[v], **targets[v]) for v in sorted(targets)],
                counts=counts, earliest=early, earlier_at_130=prior, other_at_130=next(s for s in split if s != prior),
                binary=rows)
SOURCE = ROOT / "formal/NineWord.lean"
LEAN = ROOT / "results/nine_word_lean.json"
KEYS = ["NineWord.second", "NineWord.first", "NineWord.split", "NineWord.earlier",
        "NineWord.shortest_example", "NineWord.connect",
        "NineWord.all_codes", "NineWord.ten", "NineWord.classes", "NineWord.other",
        "NineWord.exact_count", "ReturnCensus.recurrence"]


def second_cycle(word):
    """Extract a second ten-row certificate directly from a complete pair of rounds."""
    d = len(word)//2
    check(2*d == len(word) and d in (60, 65), "width")
    trail = [word]
    for _ in range(30):
        trail.append(step(trail[-1]))
    rows = []
    for i, h in enumerate(BITS):
        x, y, z = trail[i], trail[i+1], trail[i+10]
        a = val(x[:d])+val(x[-d:][::-1])-9**int(h)*val(y[:d])
        c, low = divmod(val(x[-d:])+val(x[:d][::-1]), 9**d)
        check(low == val(y[-d:]) and c in (0, 1) and -1 <= a < 9**int(h), "cut")
        u, v, w = factor(x[d:-d], z[d:-d], trail[i+20][d:-d])
        check(x[:d]+u+v+w+x[-d:] == z, "insert")
        rows.append(dict(outer=(x[:d], x[-d:]), zero=("", ""), one=("", ""),
                         inner=(u, w), motif=v, overflow=int(h),
                         insert=int(i == 9), alpha=a, carry=c))
    return rows


def source(report):
    def digits(x):
        check(set(x) <= set("012345678"), "digit range")
        return "["+",".join(x)+"]"

    def pair(q):
        return "⟨"+digits(q[0])+", "+digits(q[1])+"⟩"

    def frames(name, rows):
        text = f"def {name} (i : Fin 10) : Frame 9 :=\n  match i.val with\n"
        for i, r in enumerate(rows):
            a = r["alpha"]
            coef = [r["insert"], r["overflow"], max(a, 0), r["carry"], max(-a, 0)]
            fields = [pair(r[k]) for k in ("outer", "zero", "one", "inner")]
            fields.append("⟨"+digits(r["motif"])+", rfl⟩, "+", ".join(map(str, coef)))
            text += f"  | {i if i < 9 else '_'} => ⟨"+",\n          ".join(fields)+"⟩\n"
        return text

    x = report["earlier_at_130"]
    y = report["other_at_130"]
    short = report["earliest"]
    return f"""import WordCode

/-! Two disjoint base-nine constructions. Generated by scripts/nine_word.py.
The empty code follows the previously known four-digit interior.
-/
namespace NineWord
open Coded WordCode
open ReturnCode (Bits)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

{frames("code", report["binary"])}
{frames("early", second_cycle(short))}
{frames("extra", second_cycle(y))}
private theorem ok : Cycle code := by decide +kernel
private theorem beginOK : Cycle early := by decide +kernel
private theorem more : Cycle extra := by decide +kernel
private theorem readOK : CodeOK code := by decide +kernel
private theorem diff : Separate code extra := by decide +kernel
private theorem dims : Shape code 122 70 74 := by decide +kernel

def start (x : Bits) (k : Nat) := (code 0).num k x

theorem all_codes (x : Bits) (k : Nat) :
    Lychrel (b:=9) (by decide) (start x k) := avoids (by decide) ok x k

theorem ten (x : Bits) (k : Nat) :
    iterate (b:=9) (by decide) (start x k) 10 = start x (k+1) :=
  cycle_step (by decide) ok x k

theorem classes (x y : Bits) (k l : Nat) :
    Merge (b:=9) (by decide) (start x k) (start y l) ↔ x = y :=
  exact_merge (by decide) ok readOK x y k l

theorem exact_count : Census (b:=9) (by decide) code 122 70 74 :=
  census (by decide) ok readOK dims

theorem shortest_example : Lychrel (b:=9) (by decide) {val(short)} := by
  have e : (early 0).num 0 [] = {val(short)} := by decide +kernel
  rw [← e]
  exact avoids (by decide) beginOK [] 0

theorem connect :
    iterate (b:=9) (by decide) {val(short)} 5 = start [] 0 := by
  have e : (early 0).num 0 [] = {val(short)} := by decide +kernel
  rw [← e,advance (by decide) beginOK]
  decide +kernel

theorem second : Lychrel (b:=9) (by decide) {val(y)} := by
  have e : (extra 0).num 0 [] = {val(y)} := by decide +kernel
  rw [← e]
  exact avoids (by decide) more [] 0

theorem other (x : Bits) (k : Nat) :
    ¬ Merge (b:=9) (by decide) (start x k) {val(y)} := by
  have e : (extra 0).num 0 [] = {val(y)} := by decide +kernel
  rw [← e]
  exact disjoint (by decide) ok more diff x [] k 0

theorem earlier :
    iterate (b:=9) (by decide) (start [] 0) 20 = {val(x)} := by
  change iterate (b:=9) (by decide) ((code 0).num 0 []) (10*2) = _
  rw [many (by decide) ok]
  decide +kernel

theorem first : Lychrel (b:=9) (by decide) {val(x)} := by
  rw [← earlier]
  refine ⟨?_,?_⟩
  · rw [earlier]
    decide
  · intro t
    rw [← iterate_sum]
    exact (all_codes [] 0).2 _

theorem split :
    ¬ Merge (b:=9) (by decide) {val(x)}
      {val(y)} := by
  rw [← earlier]
  rintro ⟨u,v,e⟩
  exact other [] 0 ⟨20+u,v,by rw [iterate_sum]; exact e⟩

#print axioms NineWord.split
#print axioms NineWord.exact_count
end NineWord
"""


def main():
    from tempfile import TemporaryDirectory
    from scripts import proof_replay

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--keep", type=Path)
    args = parser.parse_args()
    data = build(args.bin_dir)
    text = source(data)
    if args.write:
        SOURCE.write_text(text)
    check(SOURCE.read_text() == text, "different Lean certificate")
    store(REPORT, data, args.write)
    print("Checked all graph counts, including", data["counts"]["sample"]["1000"], "at width 1000")
    if args.lean:
        with TemporaryDirectory() as tmp:
            modules = ("CodedLychrel", "ReturnCode", "ReturnCensus", "WordCode", "NineWord")
            record = proof_replay.verify(args.keep or Path(tmp), modules, KEYS)
        store(LEAN, record, args.write)
        print("Checked", record["declarations_checked"], "declarations in both kernels")


if __name__ == "__main__":
    main()
