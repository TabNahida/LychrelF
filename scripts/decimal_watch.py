"""Sharp widths for eleven-step decimal returns from depth 54 onwards.

Rebuild the closed exterior paths, discard short-lived alternatives and
check every candidate for equality. Use --native for both C++ directions
and --history for a separate inverse check.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import cache, lru_cache
from hashlib import sha256
import json
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts import decimal_sightings as ds, decimal_palindrome as dp  # noqa: E402
from scripts import decimal_streams as st, decimal_lifetime as li  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_watch.json"
DATA = ROOT/"results/decimal_watch.txt"
PROOF = ROOT/"results/decimal_watch_lean.json"
LEAN = ROOT/"formal/DecimalWatchExamples.lean"
HARD = (1, 12)
# Maximal number of vertices at one retained time and number of extra pairs.
LIMITS = [(3000, 2), (6000, 4), (9000, 6), (16000, 9), (50000, 11),
          (85000, 13), (260000, 15), (1300000, 17), (5400000, 19),
          (5400000, 22), (3250000, 23), (260000, 27)]


@cache
def labels(bits, before, after):
    return tuple(sum(p) for p in paired.labels(10, paired.modes(bits), before, after))


def exteriors():
    """Group all alternatives by exactly the observation repeated at time zero."""
    roots = [s for n in range(1, 12) for s in paired.schedules(10, 11, n)]
    check(len(roots) == 14, "schedule count")
    states = [(s, (), ()) for s in roots]
    for depth in range(1, 59):
        states = [(s, b, path+(labels(s, a, b),)) for s, a, path in states
                  for b in st.radial(s)[a]]
        if depth < 54:
            continue
        check({s for s, _, _ in states} == {st.ELEVEN}, "growth word")
        groups = defaultdict(list)
        for s, cut, path in states:
            row = ds.e.encode(s, st.encode(s, cut))
            for j in range(11):
                q = tuple(z[j] for z in path)
                groups[q].append(li.rotate(row, j))
        cases = [(q, tuple(words)) for q, words in sorted(groups.items())]
        yield depth, cases


def neutral(words):
    check(len({ds.label(row)[0] for row in words}) == 1, "phase ambiguity")
    for row in words:
        bits, word = ds.label(row)
        c = paired.carry_word(10, paired.modes(bits), dp.unpack(bits, word))
        if c is not None:
            s, b, _ = li.SYSTEMS[11]
            check(len(words) == 1 and any((bits, c) == (li.rotate(s, j), li.rotate(b, j))
                                          for j in range(11)), "neutral path")
            return True
    return False


# Link labels are cuts of one addition. A state is an index of a possible
# eleven-step path followed by a base-19 encoding of additional sums.
MOVE = [tuple(tuple((r, v) for w, r, v in ds.EDGES[u] if w == q) for q in range(19))
        for u in range(26)]


@cache
def front(u, m):
    mask = 0
    for q, r, _ in ds.EDGES[u]:
        if m >> q & 1:
            mask |= 1 << r
    return mask


def layers(words, rounds, cap=10000):
    """After every extension retain all time paths on a nested interval."""
    start = 0
    rows = [[(j, h, w[i % 11]) for j, w in enumerate(words)
             for h in (range(len(words)) if i % 11 == 10 else (j,))]
            for i in range(11*rounds)]
    for depth in range(1, 24):
        reach = [dict.fromkeys((x for x, _, _ in rows[0]), ds.e.SUMS)]
        for row in rows:
            nxt = defaultdict(int)
            for x, y, u in row:
                if (s := reach[-1].get(x, 0)) and (w := front(u, s)):
                    nxt[y] |= w
            if not nxt:
                yield [-depth, start+len(reach)], None
                return
            reach.append(nxt)
        for t in reversed(range(len(rows))):
            seen = defaultdict(int)
            for x, y, u in rows[t]:
                if (s := reach[t+1].get(y, 0)):
                    seen[x] |= ds.back(u, s)
            reach[t] = {x: keep for x, m in reach[t].items() if (keep := m & seen[x])}
        counts = [sum(s.bit_count() for s in k.values()) for k in reach]
        a = b = i = 0
        for j, m in enumerate(counts):
            if m > cap:
                i = j+1
            elif j-i > b-a:
                a, b = i, j
        yield [start+a, start+b, max(counts[a:b+1]), sum(counts[a:b+1])], (start, reach[0])
        check(a < b, "no room for further rows")
        more = []
        for t in range(a, b):
            out = []
            for x, y, u in rows[t]:
                if (v := reach[t+1].get(y, 0)):
                    for q in ds.bits(reach[t].get(x, 0)):
                        for r, c in MOVE[u][q]:
                            if v >> r & 1:
                                out.append((19*x+q, 19*y+r, c))
            more.append(out)
        start += a
        rows = more
    raise ValueError("horizon not excluded")


def exclude(words, rounds):
    rows = []
    for row, possible in layers(words, rounds):
        rows.append(row)
        if possible is None:
            return rows
    raise ValueError("missing obstruction")


def profile(word):
    return tuple(int(a)+int(b) for a, b in zip(word[:(len(word)+1)//2], word[::-1]))


def least(q, first=False):
    a, b, _ = dp.least_and_count(q[:len(q)//2], first)
    if len(q) % 2:
        check(q[len(a)] % 2 == 0, "odd center")
    return a+(str(q[len(a)]//2) if len(q) % 2 else "")+b


def overlapping(q):
    """Test the forced central suffix of an observation longer than half."""
    d = len(q)
    for n in range(d, 2*d):
        v = q[n-d:]
        if v != v[::-1] or len(v) % 2 and v[len(v)//2] % 2:
            continue
        x = least(q+q[:n-d][::-1], True)
        seq = dp.iterate(x, 22)
        if tuple(dp.sums(seq[11][:d], seq[11][-d:])) == q:
            check(tuple(dp.sums(seq[22][:d], seq[22][-d:])) != q, "overlap returns twice")
            yield x


def middle(v, n):
    return least(v+v[:n//2][::-1])


def direct(q, v, n, rounds):
    """Check actual integers and all splits of a viable list v of inner sums."""
    d = len(q)
    a, b, factors = dp.least_and_count(q, True)
    z = middle(v, n)
    x = a+z+b
    seq = dp.iterate(x, 11*rounds)
    ends = [(s[:d], s[-d:]) for s in seq[11::11]]
    if any(tuple(dp.sums(*p)) != q for p in ends):
        return None
    h, l = ends[0]
    y = h+z+l if len(set(ends)) == 1 else None
    check(y is None or dp.iterate(y, 1)[1] == seq[1], "representative")
    c = prod(min(t+1, 19-t) for t in v[:n//2])
    return (x, y, factors*c, c if y else 0, seq)


def short(q, words, rounds):
    """Read the time-zero sums before trying all center digits."""
    k = 2*rounds-2
    heads = [()]
    ext = layers(words, rounds, 50000)
    for h in range(k+1):
        if h:
            _, data = next(ext)
            if data is None:
                return
            origin, support = data
            check(origin == 0, "trimmed the initial time")
            keys = {19*x+y for x, m in support.items() for y in ds.bits(m)}
            heads = []
            for key in sorted({x % 19**h for x in keys}):
                heads.append(tuple(key//19**r % 19 for r in reversed(range(h))))
        for p in heads:
            for z in range(-1, 10):
                v = p if z < 0 else p+(2*z,)
                n = 2*h+(z >= 0)
                rec = direct(q, v, n, rounds)
                if rec:
                    check(n == 4*rounds-3, "short middle")
                    yield rec


def summary(d, rounds, records):
    check(records, "no equality example")
    starts = [x for x, *_ in records]
    digit_examples = [y for _, y, *_ in records if y]
    check(len(set(starts)) == len(starts) and digit_examples, "ambiguous records")
    return dict(depth=d, rounds=rounds, width=len(starts[0]), profiles=len(starts),
                literal_profiles=len(digit_examples), sums=sum(v[2] for v in records),
                digits=sum(v[3] for v in records), least_sums=min(starts),
                least_digits=min(digit_examples))


def classify():
    stats, examples = [], []
    for d, groups in exteriors():
        skipped = 0
        cases = []
        overlaps = []
        by_round = defaultdict(list)
        if d == 54:
            hard = [groups[i] for i in HARD]
        for i, (q, w) in enumerate(groups):
            overlaps.extend([i, x] for x in overlapping(q))
            if neutral(w):
                skipped += 1
                continue
            if d == 58:
                continue  # Only the overlap test is new at this depth.
            stop = 19 if d == 54 and i in HARD else 59-d
            layers_used = exclude(w, stop)
            cases.append([i, stop, len(layers_used), layers_used[-1][1]])
            if d > 54:
                for r in range(1, stop):
                    by_round[r].extend(short(q, w, r))
        check(skipped == 11, "steady phases")
        check((len(overlaps) == 1 and len(overlaps[0][1]) == 107) if d == 54 else not overlaps,
              "overlapping starts")
        stats.append(dict(depth=d, words=len(groups), paths=sum(len(w) for _, w in groups),
                          neutral=skipped, overlaps=overlaps, excluded=cases))
        examples.extend(summary(d, r, recs) for r, recs in sorted(by_round.items()))
    check([(s["depth"], s["rounds"]) for s in examples] ==
          [(55, 1), (55, 2), (55, 3), (56, 1), (56, 2), (57, 1)], "small examples")
    return stats, examples, hard


def inner_value(cut, n, z):
    """Add reversed integers at the stated width, with the two cut offsets."""
    for u in cut:
        e, a, b = ds.e.letter(u)
        z += int(str(z).zfill(n)[::-1])+a*10**n+b
        n += int(e == "H")
        if not 0 <= z < 10**n:
            return None
    return str(z).zfill(n) if n else ""


def continuation(words, rounds, t, j, w, target):
    """Independently replay the exact-width suffix of each C++ result."""
    a, b = divmod(t, 11)
    x = middle(target, w)
    later = inner_value(words[j][b:], w, int(x or "0"))
    if later is None:
        return False
    choices = {later}
    for _ in range(a+1, rounds):
        choices = {v for x in choices for word in words
                   if (v := inner_value(word, len(x), int(x or "0"))) is not None}
        if not choices:
            return False
    return True


BACK = [[[] for _ in range(19)] for _ in range(26)]
for u in range(26):
    for q, r, nxt in ds.EDGES[u]:
        BACK[u][r].append((q, nxt))


@lru_cache(100000)
def inward(cut, y):
    """Next cuts over a time interval given just the final pair sum."""
    if not cut:
        return (b"",)
    return tuple(row+bytes([v]) for q, v in BACK[cut[-1]][y] for row in inward(cut[:-1], q))


def before(target, width, cut):
    n = width-sum(u >= 4 for u in cut)
    check(n >= 0, "past width")
    states = {cut}
    for i in range(n//2):
        states = {v for row in states for v in inward(row, target[i])}
        if not states:
            return False
        check(len(states) < 800000, "reverse trace limit, no conclusion")
    for row in states:
        for z in range(10**(n % 2)):
            s = inner_value(row, n % 2, z)
            if s is not None and profile(s) == target[n//2:]:
                return True
    return False


def past(words, target, w, t, j):
    """Exclude a full history as soon as its last few steps are impossible."""
    cuts = [words[j][:t % 11]]
    for h in range(1, t+1):
        if len(cuts[0]) < h:
            cuts = [c+v for c in words for v in cuts]
        if not any(before(target, w, e) for e in sorted({v[-h:] for v in cuts})):
            return h
    return 0


def origins(target, n, cut):
    """When a whole history exists, recover every time-zero list of sums."""
    @cache
    def labeled(row, y):
        if not row:
            return ((b"", y),)
        return tuple((child+bytes([v]), start) for q, v in BACK[row[-1]][y]
                     for child, start in labeled(row[:-1], q))

    @cache
    def recover(k, row):
        if k == n//2:
            res = []
            for z in range(10**(n % 2)):
                x = inner_value(row, n % 2, z)
                if x is not None and profile(x) == target[k:]:
                    res.append((2*z,) if n % 2 else ())
            return res
        return [(q, *tail) for child, q in labeled(row, target[k])
                for tail in recover(k+1, child)]

    result = recover(0, cut)
    check(result and len(set(result)) == len(result), "initial profiles")
    return sorted(result)


def request(r, cap, k, hard):
    return "".join(f"{r} {k} {cap} {4*r-25} {len(w)}\n" +
                   "".join(" ".join(ds.label(v))+"\n" for v in w)
                   for q, w in hard)


def replay_hard(hard, folder, cache_dir):
    chunks = []
    for r, (cap, k) in enumerate(LIMITS, 7):
        print("Rounds", r, flush=True)
        data = request(r, cap, k, hard)
        a, b = (ds.native(folder/"decimal_watch", (str(i),), data, cache_dir)
                for i in range(2))
        check(a == b, "opposite directions")
        chunks.append(a)
    return "".join(chunks)


def packed(v):
    return "".join(chr(97+d) for d in v) or "-"


def unpack(s):
    if s == "-":
        return ()
    q = tuple(ord(t)-97 for t in s)
    check(all(0 <= v <= 18 for v in q), "profile letters")
    return q


def parse(it, words, rounds, cap, k, audit=None):
    a, b = 0, 11*rounds
    cells = []
    intervals = []
    for h in range(k+1):
        tag, *args = next(it).split()
        level, low, high, n = map(int, args)
        check(tag == "L" and level == h and a <= low < high <= b and
              high-low+1 <= n <= (high-low+1)*cap, "window")
        if not h:
            check((low, high, n) == (0, b, (b+1)*len(words)), "initial window")
        a, b = low, high
        cells.append(n)
        intervals.append((a, b))
    trials = hits = 0
    discarded = Counter()
    alive = []
    bits = ds.label(words[0])[0]*rounds
    for m in range(4*rounds-25+1):
        found = set()
        while True:
            tag, *line = next(it).split()
            if tag == "P":
                break
            j, code = line
            pair = int(j), unpack(code)
            check(tag == "H" and 0 <= int(j) < len(words) and pair not in found, "candidate")
            found.add(pair)
        length, t, h, count, total, size = map(int, line)
        check(0 <= h <= k and intervals[h][0] <= t <= intervals[h][1] and
              t < 11*rounds and m == length and size == len(found), "plan")
        w = m+bits[:t].count("1")
        check(2*h <= w and 0 < count <= cells[h] and
              total == count*ds.trials(1, w-2*h), "remaining assignments")
        hits += size
        trials += total
        for j, goal in sorted(found):
            check(len(goal) == (w+1)//2 and continuation(words, rounds, t, j, w, goal),
                  "future additions")
            stopped = past(words, goal, w, t, j)
            if audit is not None:
                codes = "".join(chr(97+u) for row in words for u in row)
                query = f"{w} {t} {j} {packed(goal)} {codes}\n"
                answer = str(stopped)
                if not stopped:
                    check(0 < t < 11, "unhandled history")
                    answer += "".join(" "+packed(v) for v in origins(goal, m, words[j][:t]))
                audit.append((query, answer))
            if stopped:
                discarded[stopped] += 1
                continue
            check(rounds == 14 and m == 31 and 0 < t < 11, "new equality or counterexample")
            alive.append((t, j, goal))
    return dict(rounds=rounds, trials=trials, hits=hits, vertices=sum(cells),
                excluded_by_steps=[[h, n] for h, n in sorted(discarded.items())]), alive


def ends(x, d=54):
    return x[:d], x[-d:]


def finish(q, words, survivors):
    (t, j, goal), = survivors
    values = origins(goal, 31, words[j][:t])
    records = []
    pattern = set()
    for v in values:
        result = direct(q, v, 31, 14)
        check(result is not None, "invalid initial profile")
        x, y, _, _, seq = result
        check(profile(seq[t][54:-54]) == goal and all(s != s[::-1] for s in seq),
              "orbit of an extremal profile")
        check(any(x % 2 for x in q), "initial nonpalindrome")
        check("".join(str(len(b)-len(a)) for a, b in zip(seq, seq[1:])) ==
              ds.label(words[0])[0]*14, "growth")
        if t == 7:
            z = seq[1::11]+[dp.iterate(seq[-1], 1)[1]]
            check(y is None and len({ends(s) for s in z}) == 1, "literal after one addition")
        else:
            check(t == 6 and y is not None, "literal case")
        pattern.add(tuple(ends(s) for s in seq[11::11]))
        records.append(result)
    check(len(pattern) == 1, "ambiguous exterior")
    timeline = [len({row[-1][i] for row in records}) for i in range(1, t+1)]
    check(timeline[-1] == 1, "common image")
    return dict(step=t, profiles=len(values), images=timeline,
                sums=sum(r[2] for r in records), digits=sum(r[3] for r in records)), records


def verify(text, hard, folder=None, cache_dir=None):
    audit = [] if folder else None
    stream = iter(text.splitlines())
    rounds = []
    active = [[], []]
    for r, (cap, k) in enumerate(LIMITS, 7):
        for idx, (q, words) in enumerate(hard):
            row, alive = parse(stream, words, r, cap, k, audit)
            rounds.append(row)
            active[idx].extend(alive)
    check(next(stream, None) is None, "trailing rows")
    if audit is not None:
        request = "".join(q for q, _ in audit)
        expected = [s for _, s in audit]
        reply = ds.native(folder/"decimal_history", (), request, cache_dir)
        check(reply.splitlines() == expected, "inverse histories")
    left, a = finish(*hard[0], active[0])
    right, b = finish(*hard[1], active[1])
    check((left["profiles"], right["profiles"]) == (262, 617), "profile counts")
    # At the first step every left-hand class becomes a literal start on the right.
    literal = {(ends(y), profile(y[54:-54])) for _, y, *_ in b}
    images = {row[-1][1] for row in a}
    check(len(images) == 262 and all((ends(x), profile(x[54:-54])) in literal for x in images),
          "inclusion after one addition")
    check(a[0][-1][7] == b[0][-1][6], "common image of both phases")
    eq = summary(54, 14, a+b)
    check(eq["digits"] == 44356146312344, "extremal starts")
    return dict(slices=rounds, classes=[left, right], common=a[0][-1][7]), eq


def example_table(records):
    text = ["import DecimalWatch", "", "/-! Generated by scripts/decimal_watch.py. -/",
            "namespace DecimalWatch", "set_option maxHeartbeats 0",
            "set_option maxRecDepth 12000", "set_option exponentiation.threshold 1024", ""]
    for d, r, x in records:
        name = f"example_{d}_{r}"
        values = dp.iterate(x, 11*r)
        check(len(x) == 2*d+4*r-(25 if d == 54 else 3) and
              all(y != y[::-1] for y in values), "extremal example")
        text += [f"theorem {name} : Example {d} {len(x)} {r} {x} := by",
                 f"  exact certify {list(map(len, values))}",
                 "    (by decide) (by decide) (by decide +kernel)", "", f"#print axioms {name}", ""]
    return "\n".join(text+["end DecimalWatch", ""])


def prove(write):
    from scripts import proof_replay
    mods = (*proof_replay.replay.MODULES, "EndAgreement", "DecimalWatch", "DecimalWatchExamples")
    names = ["DecimalWatch."+a for a in [
        "example_54_14", "example_55_1", "example_55_2", "example_55_3",
        "example_56_1", "example_56_2", "example_57_1", "certify", "test_ok", "frame_ok"]]
    with TemporaryDirectory() as tmp:
        report = proof_replay.verify(Path(tmp), mods, names)
    statements = "\n".join(report.pop("statements"))
    check("DecimalWatch.Example" in statements, "example predicates")
    report["inputs"] = {"formal/"+m+".lean": proof_replay.replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in mods}
    report["theorems"] = names
    store(PROOF, report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", action="store_true")
    ap.add_argument("--history", action="store_true", help="also check the inverse histories in C++")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.write and not (args.native or args.lean):
        ap.error("use --write with --native or --lean")
    stats, examples, hard = classify()
    text = replay_hard(hard, args.bin_dir, args.cache) if args.native else DATA.read_text()
    folder = args.bin_dir if args.native or args.history else None
    record, first = verify(text, hard, folder, args.cache)
    examples.insert(0, first)
    table = example_table([(v["depth"], v["rounds"], v["least_digits"]) for v in examples])
    update = args.native and args.write
    if update:
        DATA.write_text(text)
        LEAN.write_text(table)
    else:
        check(text == DATA.read_text() and table == LEAN.read_text(), "saved computations")
    data = dict(data_sha256=sha256(text.encode()).hexdigest(), exterior=stats, equality=examples,
                depth54=record)
    store(REPORT, data, update)
    print("Extremal starts", first["digits"], first["sums"])
    if args.lean:
        prove(args.write)


if __name__ == "__main__":
    main()
