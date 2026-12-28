"""Independently check decimal lifetime bounds and shortest repeated returns.

The C++ solver propagates scores through prefix trees. This reader constructs
the two carry choices by integer arithmetic, checks every transition and
also enumerates the smallest possible middles.
"""
from __future__ import annotations

import argparse
from functools import cache
from itertools import product
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts import decimal_bounds as db, decimal_streams as streams  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_lifetime.json"
TREE = ROOT/"results/decimal_lifetime.txt"
SIGNATURE = (14, 14, 9, 9, 4, 12, 14, 13)
SYSTEMS = {11: (streams.ELEVEN, "00111010011", 4),
           12: (streams.TWELVE, "001010110101", 1)}
CAP = 26
ALPHABET = "0123456789ABCDEFGHI"


def sums(s):
    return tuple(int(x)+int(y) for x, y in zip(s[:len(s)//2], s[::-1]))


def strip(s):
    i = 0
    while 2*i < len(s) and int(s[i])+int(s[-1-i]) == 9:
        i += 1
    return s[i:len(s)-i]


def add(s, e, c):
    """Both reversals have fixed width. None means the prescribed cut fails."""
    z = int(s)+int(s[::-1])-(10**len(s)-1)
    size = len(s)+e
    value = z-1+c*(10**size+1)
    if 0 <= value < 10**size:
        return str(value).zfill(size)
    return None


def lifetime(p, i, s, bonus=0):
    growth, carry, fee = SYSTEMS[p]
    n = 0
    earned = 0
    s = strip(s)
    while s:
        j = (i+n)%p
        out = add(s, int(growth[j]), int(carry[j]))
        if out is None:
            break
        earned += fee
        if bonus and j == 0 and (len(s)<16 or sums(s)[:8] != SIGNATURE):
            earned += bonus
        s = strip(out)
        n += 1
        check(n < 200, "unexpected duration in direct check")
    return n, earned


def sample(q, middle):
    return ("".join(str(min(x,9)) for x in q)+middle+
            "".join(str(max(x-9,0)) for x in reversed(q)))


def literal(p, i, q, z):
    s = sample(q, str(z) if z >= 0 else "")
    if SYSTEMS[p][1][i] == "1":
        s = s.translate(str.maketrans("0123456789", "9876543210"))
    return s


def short(p, i, q, bonus):
    for z in range(-1, 10):
        if not q and 0 <= z < 5:
            continue
        s = literal(p, i, q, z)
        yield len(s), lifetime(p, i, s, bonus)[1]


def destinations(q, e, flip):
    """Treat the two known blocks as integers with an unknown inner carry."""
    scale = 10**len(q)
    low = high = 0
    for x, y in zip(q, q[::-1]):
        low = 10*low+y
        high = 10*high+x
    units = str(low%scale).zfill(len(q))[::-1]
    for carry in (0, 1):
        left = str((high+carry-scale)//(10**e)).zfill(len(q))
        word = tuple(int(x)+int(y) for x, y in zip(units, left, strict=True))
        if flip:
            word = tuple(18-z for z in word)
        r = next((i for i, x in enumerate(word) if x != 9), len(q))
        if r == len(q) or word[r] > 9:
            yield word[r:], 2*r-e


def decode(s):
    q = tuple(ALPHABET.index(c) for c in s)
    check(0 < len(q) <= 15 and q[0] >= 10, "invalid normalized word")
    return q


def get_bound(row, q):
    while q not in row:
        q = q[:-1]
    return row[q]


def certify(file, p, bonus):
    growth, carry, fee = SYSTEMS[p]
    rows = [{} for _ in growth]
    branch = [set() for _ in growth]
    with file.open() as stream:
        for line in stream:
            phase, word, *values = line.split()
            i, q = int(phase), decode(word)
            check(len(values) == CAP+1 and 0 <= i < p, "bad score row")
            check(q not in rows[i], "duplicate leaf")
            rows[i][q] = list(map(int, values))
            branch[i].update(q[:j] for j in range(len(q)))

    leaves = sum(map(len, rows))
    count = 0
    for i, (row, inside) in enumerate(zip(rows, branch)):
        check(() in inside, "empty tree")
        for q in sorted(inside, key=len, reverse=True):
            check(q not in row, "nested leaves")
            children = [q+(j,) for j in range(0 if q else 10, 19)]
            check(all(child in row for child in children), "incomplete partition")
            bounds = [row[a] for a in children]
            for width, earned in short(p, i, q, bonus):
                bounds.append([earned-p*max(width,u) for u in range(CAP+1)])
                count += 1
            row[q] = list(map(max, zip(*bounds, strict=True)))

    moves = 0
    for i, (row, inside) in enumerate(zip(rows, branch)):
        nxt = (i+1)%p
        for q, scores in row.items():
            if q in inside:
                continue
            edges = set(destinations(q, int(growth[i]), carry[i] != carry[nxt]))
            transitions = [(get_bound(rows[nxt], d), step) for d, step in edges]
            moves += len(transitions)
            cost = fee+(bonus if not i and q[:8] != SIGNATURE else 0)
            for u, score in enumerate(scores):
                size = max(u, 2*len(q))
                check(score >= cost-p*size, "stopping bound")
                for dest, step in transitions:
                    check(score >= cost-p*step+dest[min(CAP,size-step)], "edge bound")
    roots = [r[()] for r in rows]
    peaks = list(map(max, zip(*roots, strict=True)))
    if p == 11 and not bonus:
        check(peaks[0] <= 27 and peaks[14] <= -23, "eleven-step bounds")
    elif p == 11:
        check(bonus == 11 and peaks[14] <= 32, "deviation bound")
    else:
        check(peaks[1] <= -3 and peaks[4] <= -25, "twelve-step bounds")
    return rows, dict(bonus=bonus, leaves=leaves, prefixes=sum(map(len, branch)),
                      short_cases=count, transitions=moves,
                      by_phase=[r[int(p==12)] for r in roots], maximum=peaks)


def rotate(s, i):
    return s[i:]+s[:i]


def escape_duration(bits, cut):
    """One more pair, with arbitrary starting phase and sum, no time closure."""
    modes = paired.modes(bits)
    possible = {(i, q) for i in range(len(bits)) for q in range(19)}
    for t in range(19*len(bits)+1):
        if not possible:
            return t-1
        possible = {((i+1)%len(bits), v) for i, q in possible
                    for v, *_ in paired.local(10, modes[i], cut[i]).get(q, ())}
    raise ValueError("a departure might persist")


def exceptional():
    """At 58 pairs only one additional path can compete with the steady cut."""
    bits = streams.ELEVEN
    graph = streams.radial(bits)
    pattern = paired.modes(bits)
    paths = [((),)]
    for _ in range(58):
        paths = [path+(v,) for path in paths for v in graph[path[-1]]]
    check(len(paths) == 3, "depth-58 paths")
    keys = set()
    other = []
    for path in paths:
        for labels in zip(*(paired.labels(10, pattern, u, v)
                            for u, v in zip(path, path[1:]))):
            keys.add(tuple(map(sum, labels)))
        if paired.carry_word(10, pattern, path[29]) is None:
            other.append(path[-1])
    check(len(keys) == 33, "depth-58 paths or phases can switch")
    cut, = other
    check(escape_duration(bits, cut) == 12, "exception lasts too long")
    for i in range(11):
        for r in range(3):
            for initial in range(10**r):
                w, y = r, initial
                for e, (a, b) in zip(rotate(bits,i), rotate(cut,i)):
                    y += int(str(y).zfill(w)[::-1])+a*10**w+b
                    w += int(e)
                    if not 0 <= y < 10**w:
                        break
                else:
                    raise ValueError("exception reaches a short middle")
    seed, = (s for t, s, _ in (line.split() for line in
             (ROOT/"results/decimal_halves.tsv").read_text().splitlines())
             if t == "11" and len(s) == 115)
    y = seed
    for _ in range(11):
        y = str(int(y)+int(y[::-1]))
    check(seed[:57] == y[:57] and seed[-57:] == y[-57:], "sharp cutoff")
    return dict(paths=len(paths), words=len(keys), extra_steps=12, seed57=seed)


def exterior(p):
    bits, carry, _ = SYSTEMS[p]
    width = {11: 29, 12: 53}[p]
    cases = [b for g in range(1, p+1) for b in paired.schedules(10, p, g)]
    dead = []
    for b in cases:
        if b != bits:
            live, _, removed = streams.live_graph(b)
            check(not live, "other schedule with a cycle")
            dead.append(len(removed)-1)
    graph = streams.radial(bits)
    live, labels, _ = streams.live_graph(bits)
    pattern = paired.modes(bits)

    @cache
    def height(x):
        check(x not in live, "finite branch required")
        return max((1+height(y) for y in graph[x]), default=0)

    paths = [((),)]
    for j in range(width):
        dead.extend(j+1+height(y) for path in paths for y in graph[path[-1]] if y not in live)
        paths = [path+(v,) for path in paths for v in live[path[-1]]]
    depth = max(dead)+1
    check(depth == {11: 59, 12: 71}[p], "exterior threshold")
    tags, fixed = {}, {}
    exits = set()
    for path in paths:
        x = path[-1]
        c = paired.carry_word(10, pattern, x)
        if c is not None:
            check(live[x] == [x] and all(sum(z) == 9 for z in labels[x, x]), "self-loop")
            y, = [v for v in graph[x] if v != x]
            check(not graph[y] and all(sum(z) != 9 for z in paired.labels(10, pattern, x, y)),
                  "departure must be last and non-neutral")
            exits.add(escape_duration(bits, y))
        else:
            check(p == 12, "unexpected nonconstant path")

        for i, row in enumerate(zip(*(labels[u,v] for u,v in zip(path,path[1:])))):
            key = tuple(map(sum, row))
            phase = None
            if c is not None:
                phase, = [j for j in range(p) if rotate(bits, j) == rotate(bits, i)
                          and rotate(carry, j) == rotate(c, i)]
                left = "".join(str(a) for a, _ in row)
                right = "".join(str(b) for _, b in row[::-1])
                h, l = labels[x, x][i]
                frame = left, str(h), str(l), right
                check(fixed.setdefault(phase, frame) == frame, "two digit frames")
            check(tags.setdefault(key, phase) == phase, "ambiguous phase or type")
    check(len(tags) == (p if p == 11 else 2*p) and set(fixed) == set(range(p)), "missing frame")
    check(exits == {18 if p == 11 else 14}, "duration after departure")
    return fixed, dict(schedules=len(cases), compare=depth-int(p==11), forced=depth,
                       boundary_case=exceptional() if p==11 else None,
                       phase_prefix=width, words=len(tags),
                       paths=len(paths), escape_steps=max(exits),
                       neutral_frames=[list(fixed[i]) for i in range(p)])


def boundary(p):
    """One distinguished last pair and at most two further digits.
    A first return in these cases must use the neutral last pair.
    """
    bits, carry, _ = SYSTEMS[p]
    for r in range(3):
        for q in range(19):
            if q == 9:
                continue
            for z in range(10**r):
                for i in range(p):
                    word = sample((q,), str(z).zfill(r) if r else "")
                    for t in range(p):
                        j = (i+t)%p
                        word = add(word, int(bits[j]), int(carry[j]))
                        if word is None:
                            break
                    else:
                        check(sums(word)[0] != q, "last pair could depart")
    for i in range(p):
        for x in "0123456789":
            check(lifetime(p, i, x)[0] < p, "one central digit")


def candidates(p, rows, m, rounds):
    """Enumerate actual short cores. A prefix bound can only reject a candidate.
    Even when every visible pair drops out, the width used remains an upper bound.
    """
    bits, carry, fee = SYSTEMS[p]
    def possible(i, q, w, t, left):
        if w <= 0 or fee*t-p*w > get_bound(rows[i], q)[min(w,CAP)]:
            return False
        if not left or not q or t <= 1:
            return True
        j = (i+1)%p
        for a, d in set(destinations(q, int(bits[i]), carry[i] != carry[j])):
            if possible(j, a, w-d, t-1, left-1):
                return True
        return False

    def visit(i, q):
        if not possible(i, q, m, p*rounds, 8):
            return
        if len(q) == m//2:
            for z in range(10) if m%2 else [-1]:
                if lifetime(p, i, literal(p, i, q, z))[0] >= p*rounds:
                    yield i, q, z
        else:
            for j in range(0 if q else 10, 19):
                yield from visit(i, q+(j,))
    return [(i, q, z) for i in range(p) for i, q, z in visit(i, ())]


def replay(p, frame, middle, d, rounds):
    h, a, b, l = frame
    check(len(h) == len(l) <= d, "frame length")
    left, right = h+a*(d-len(h)), b*(d-len(h))+l
    word = left+middle+right
    check(word[0] != "0", "leading zero")
    for j in range(rounds+1):
        for _ in range(p):
            word = str(int(word)+int(word[::-1]))
        check((word.startswith(left) and word.endswith(right)) == (j < rounds), "wrong return count")


def fillings(q, z):
    for a in product(*(range(max(0, t-9), min(9, t)+1) for t in q)):
        yield ("".join(map(str, a))+z+
               "".join(str(u-v) for u, v in zip(q, a))[::-1])


def smallest(p, m, rounds, found, frame, d):
    choices = []
    for i, q, z in found:
        s = literal(p, i, q, z)
        data = sums(s)
        center = s[m//2] if m%2 else ""
        count = prod(min(x+1,19-x) for x in data)
        # For each fixed sum vector all fillings give the same first iterate.
        for w in fillings(data, center) if m < 10 else [s]:
            replay(p, frame[i], w, d, rounds)
        choices.append(dict(phase=i, sums=list(data), center=center, fillings=count))
    total = sum(a["fillings"] for a in choices)
    return dict(rounds=rounds, gap=m, count=total, cases=choices)


def verify(folder, read=False):
    report = dict(width_cap=CAP, signature=list(SIGNATURE), partition=db.digest(TREE), systems=[])
    folder.mkdir(parents=True, exist_ok=True)
    for p, (bits, carry, fee) in SYSTEMS.items():
        source = folder/f"partition{p}.txt"
        if not read:
            lines = []
            for line in TREE.read_text().splitlines():
                k, i, q = line.split()
                if int(k) == p:
                    lines.append(f"{i} {q}\n")
            source.write_text("".join(lines))
        frames, profile = exterior(p)
        boundary(p)
        tables = []
        for extra in ([11, 0] if p == 11 else [0]):
            out = folder/f"scores{p}_{extra}.txt"
            if not read:
                db.run("decimal_lifetime", p, extra, source=source, output=out)
            rows, data = certify(out, p, extra)
            tables.append(data)
            print(p, "bonus", extra, "checked", data["leaves"], "leaves", flush=True)

        # There are fewer than seven central digits in the gaps between
        # the first and second attainable thresholds. Test all shorter cores.
        second = 6 if p == 11 else 7
        for m in range(2, second):
            check(not candidates(p, rows, m, 2), "earlier second return")

        hits = []
        widths = (2, 6, 15) if p == 11 else (2, 7)
        for rounds, m in enumerate(widths, 1):
            out = folder/f"cores{p}_{m}.txt"
            if not read:
                db.run("decimal_lifetime", p, 0, m, rounds, source=source, output=out)
            found = candidates(p, rows, m, rounds)
            listed = [(int(i), decode(q), int(z))
                      for i, q, z in (line.split() for line in out.read_text().splitlines())]
            check(listed == found and found, "disagreement on exact cores")
            hit = smallest(p, m, rounds, found, frames, profile["compare"])
            hits.append(hit)
            print(p, "rounds", rounds, "gap", m, "count", hit["count"], flush=True)
        report["systems"].append(dict(growth=bits, carry=carry, fee=fee,
                                      exterior=profile, tables=tables, shortest=hits))
    return report


def numeral_list(xs):
    return "["+",".join(map(str,xs))+"]"


def lean_program(record):
    ext = ["import DecimalLifetime", "", "/-! Decimal frames from the exterior graph. -/",
           "namespace DecimalLifetime", "open Coded EndPattern",
           "set_option maxHeartbeats 8000000", "set_option maxRecDepth 12000", ""]
    examples = ["import DecimalOrbitFrames", "",
                "/-! Every stated length and mirror sum works for all exterior depths. -/",
                "namespace DecimalLifetime", "open Coded EndPattern",
                "set_option maxHeartbeats 30000000", "set_option maxRecDepth 16000", ""]
    keys = []
    for data in record["systems"]:
        bits, carry = data["growth"], data["carry"]
        p, frames = len(bits), data["exterior"]["neutral_frames"]
        w = len(frames[0][0])
        for i, (left, high, low, right) in enumerate(frames):
            terms = (numeral_list(s) for s in (left, high, low, right))
            ext.append(f"def row{p}_{i} : Row 10 := ⟨"+", ".join(terms)+"⟩")
        ext.append("")
        for hit in data["shortest"]:
            m, n = hit["gap"], hit["rounds"]
            groups = {}
            for case in hit["cases"]:
                i = case["phase"]
                s = sample(case["sums"], case["center"])
                start = int(s)+int(s[::-1])
                ys = []
                for t in range(n*p):
                    j = (i+t)%p
                    s = add(s, int(bits[j]), int(carry[j]))
                    check(s is not None and len(s) <= 32, "Lean middle widths")
                    ys.append(int(s))
                groups.setdefault(i, []).append((start, ys))
            for i, cases in sorted(groups.items()):
                tag = f"{p}_{n}_{i}"
                ring = []
                for step in range(p):
                    j = (i+step)%p
                    g, c = int(bits[j]), int(carry[j])
                    ring.append(f"⟨{g},{10**g*c},{c},row{p}_{(j+1)%p}⟩")
                row, path = f"row{p}_{i}", f"path{tag}"
                ext += [f"def {path} : List (Action 10) :=",
                        f"  (List.replicate {n} {numeral_list(ring)}).flatten",
                        f"theorem exterior{tag} : exterior {row} {p} {row} 0 {path} = true := by",
                        "  decide +kernel", ""]
                values = [f"({s}, {numeral_list(ys)})" for s, ys in cases]
                examples += [f"def cases{tag} : List (Nat × List Nat) := [",
                             "  "+",\n  ".join(values)+"]", "",
                             f"theorem returns{tag} (k : Nat) {{x : Word 10}} (w : x.length = {m})",
                             f"    (s : total x ∈ {numeral_list(s for s, _ in cases)}) :",
                             f"    Returns {row} k x ({w}+k) {m} {p} {n} :=",
                             f"  table (es:={path}) cases{tag} exterior{tag}",
                             "    (by decide +kernel) (by decide +kernel) k w s",
                             "", f"#print axioms returns{tag}", ""]
                keys.append("DecimalLifetime.returns"+tag)
    seed = record["systems"][0]["exterior"]["boundary_case"]["seed57"]
    last, lengths = seed, []
    for _ in range(11):
        lengths.append(len(last))
        last = str(int(last)+int(last[::-1]))
    examples += [f"def seed57 : Nat := {seed}", "",
                 "theorem sharp57 : Ordinary.width 10 seed57 = 115 ∧",
                 "    EndAgreement.Agree ten 57 seed57 (Ordinary.orbit 10 seed57 11) := by",
                 f"  have calc11 : Ordinary.orbit 10 seed57 11 = {last} :=",
                 f"    EndAgreement.sound ten (d:=7) (ns:={numeral_list(lengths)}) (by decide +kernel)",
                 "  rw [calc11]",
                 "  refine ⟨by decide +kernel,?_⟩",
                 f"  exact EndAgreement.common ten (a:={seed[:57]}) (c:={int(seed[-57:])})",
                 f"    (u:={seed[57]}) (m:=1) (v:={int(last[57:-57])}) (n:={len(last)-114})",
                 "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
                 "", "#print axioms sharp57", ""]
    keys.append("DecimalLifetime.sharp57")
    end = ["end DecimalLifetime", ""]
    return {"DecimalOrbitFrames": "\n".join(ext+end),
            "DecimalTightExamples": "\n".join(examples+end)}, keys


def proof(record, write):
    from scripts import proof_replay
    programs, keys = lean_program(record)
    modules = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
               "RunCertificate", "EndAgreement", "EndPattern", "DecimalLifetime",
               *programs, "DecimalDescent")
    keys += ["DecimalLifetime."+s for s in (
        "track", "realise", "table", "peel", "restore", "swap", "sign",
        "Estimate.sound", "widthCharge", "minimumGaps", "deviations")]
    for name, program in programs.items():
        path = ROOT/"formal"/(name+".lean")
        if write:
            path.write_text(program)
        else:
            check(path.read_text() == program, "generated source "+name)
    with TemporaryDirectory() as tmp:
        report = proof_replay.verify(Path(tmp), modules, keys)
    inputs = [Path("formal")/(m+".lean") for m in modules]
    report["inputs"] = {str(f): proof_replay.replay.digest(ROOT/f) for f in inputs}
    store(ROOT/"results/decimal_lifetime_lean.json", report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--keep", type=Path, help="retain temporary scores and core lists")
    group.add_argument("--read", type=Path, help="check retained tables without the solver")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        record = verify(args.keep or args.read or Path(tmp), args.read is not None)
    store(REPORT, record, args.write)
    if args.lean:
        proof(record, args.write)


if __name__ == "__main__":
    main()
