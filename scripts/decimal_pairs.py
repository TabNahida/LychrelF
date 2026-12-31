"""Classify decimal width periods of deficit two and their possible visits.

The finite part uses two independent transfer programs. For unbounded
periods both also check that a full sweep can copy sixteen time rows.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_deficit as deficit, decimal_periods as periods  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

PLAN = ROOT/"results/decimal_pairs_windows.json"
REPORT = ROOT/"results/decimal_pairs.json"
CORE = {k: "0"+"01"*(k//2)+"00" for k in (3, 19, 21)}
SPOTS = (-6, -2, 3)
CAPS = (470_000, 5_500_000, 60_000_000)
LEAN = ROOT/"results/decimal_pairs_lean.json"
MODULES = deficit.MODULES + (
    "DeficitPair", "DeficitFar", "DeficitEnds", "DeficitTwo", "DeficitInsert", "DeficitScreen",
)
KEYS = tuple("DecimalRead.Deficit."+name for name in (
    "PaidTwice.chop", "PaidTwice.turn", "alignPair", "PaidTwice.shorter",
    "PaidTwice.eachHalf", "PaidTwice.far", "PaidTwice.quiet", "checkEnds", "soundEnds",
    "PaidTwice.taxWithin", "PaidTwice.near", "pairOfTurns", "pairBound", "Sweep.thenPass",
    "Sweep.reversePass", "Sweep.loop", "Sweep.insertion", "Sweep.reject", "roomForTwo",
    "fewHits", "coldTail", "clusters", "spanHits",
))


def replay(folder, write):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def next_face(a):
    """All possibilities at the outer pair. Count each growth and tax once."""
    for r in range(2):
        high = str(a+r)
        b = a%10+int(high[0])
        bit = len(high)-1
        yield b, str(bit), 1-2*bit+deficit.PRICE[a]-deficit.PRICE[b]


def short_cores():
    """Two payments at distance at most 12. Start twelve steps before
    the first one and stop at the first 8 after the second one.
    """
    rows = set()

    def walk(a, time, bits):
        if time > 12:
            return
        for b, g, tax in set(next_face(a)):
            if time < 0 and tax or time == 0 and not tax:
                continue
            w = bits+g
            if time > 0 and tax:
                if (a, b) != (4, 8):
                    continue
                w += "01"
                same = [i for i in range(len(w)-1) if w[i] == w[i+1]]
                check(same and same[-1] == len(w)-3, "last defect")
                rows.add((w[same[0]:same[-1]+2], time, same[0]-12))
            else:
                walk(b, time+1, w)

    walk(8, -12, "")
    walk(17, -12, "")
    check(len(rows) == 12 and len({r[0] for r in rows}) == len(rows), "short shapes")
    check((CORE[3], 5, 2) in rows, "payment offset")
    return {word: (gap, position) for word, gap, position in sorted(rows)}


def cores():
    table = short_cores()
    for gap in range(13, 132, 2):
        table["0"+"01"*(gap//2)+"00"] = (gap, 0)
    check(len(table) == 72 and max(map(len, table)) == 133, "defect list")
    return table


def periodic(s, n):
    """Alternate from the last equal pair back to the first."""
    check(len(s) < n and n%2 == 0, "period")
    w = s+("10"*(n//2))[:n-len(s)]
    check(len(w) == n and w[-1] != w[0] and n-2*w.count("1") == 2, "wrong turn")
    return w


def wings(s, count):
    def side(bit):
        return ("10" if bit == "0" else "01")*(count//2)
    check(count > 0 and count%2 == 0, "even wings")
    return side(s[0])[::-1]+s+side(s[-1])


def positions(k):
    """Within eleven steps before either payment, including its own step."""
    start = -2 if k == 3 else 0
    return set(range(start-11, start+1)) | set(range(k-11, k+1))


def windows(plan):
    plain, singles, pairs = {}, {}, {}
    check(set(plan) == {"closed", "marked", "pairs", "eighteen"}, "plan fields")
    check(set(plan["closed"]) == set(cores())-set(CORE.values()), "plain cases")
    check(set(plan["marked"]) == set(CORE.values()), "marked cases")

    def entry(w, t, row):
        depth, *cuts = row
        return periods.one_window(t, t, len(w)-t-1, depth, cuts)

    for s, row in plan["closed"].items():
        w = wings(s, 120)
        plain[w] = [entry(w, len(w)//2, row)]
    for k, s in CORE.items():
        rows = plan["marked"][s]
        want = positions(k)-(set(SPOTS) if k == 3 else set())
        check(set(rows) == {str(t) for t in want}, "missing marked phase")
        w = wings(s, 90)
        singles[w] = [entry(w, 90+int(t), row) for t, row in rows.items()]
    w = wings(CORE[3], 90)
    check(set(plan["pairs"]) == {str(b-a) for a in SPOTS for b in SPOTS if a < b},
          "two-mark windows")
    for a in SPOTS:
        for b in SPOTS:
            if a < b:
                gap = b-a
                pairs[gap] = {w: [entry(w, 90+a, plan["pairs"][str(gap)])]}
    return plain, singles, pairs


def eighteen(plan):
    """All gaps below 288 for the remaining two phases of the 18-bit turn."""
    w = periodic(CORE[3], 18)
    entries = plan["eighteen"]
    check(set(entries) == {str(g) for g in range(9, 288, 9)}, "gap coverage")
    for k, rows in entries.items():
        g = int(k)
        check(set(rows) == {"3", "12"}, "source phases")
        jobs = []
        for h in (3, 12):
            n, depth, *cuts = rows[str(h)]
            check(n <= 750 and (h+g)%18 in (3, 12), "wrong second phase")
            jobs.append(periods.one_window(h, n, n+g, depth, cuts))
        yield g, {w: jobs}


def replay_gaps(threads):
    checks = []
    for gap, jobs in eighteen(json.loads(PLAN.read_text())):
        size, dig = periods.open_checks(jobs, threads, True, gap)
        check(size == 2, "incomplete gap check")
        checks.append(f"{gap} {dig}\n")
    print("Checked", 2*len(checks), "short-period pairs.", flush=True)
    return dict(minimum=288, tests=2*len(checks), layers_sha256=periods.digest("".join(checks)))


def replay_windows(threads):
    plain, singles, pairs = windows(json.loads(PLAN.read_text()))
    out = {}
    for name, cases, mark, gap in [("closed", plain, False, 0), ("marked", singles, True, 0)]+[
            (str(gap), tbl, True, gap) for gap, tbl in pairs.items()]:
        count, digest = periods.open_checks(cases, threads, mark, gap)
        out[name] = [count, digest]
        print("Checked", count, name if not gap else "gap-"+name, "windows.", flush=True)
    out["eighteen"] = replay_gaps(threads)
    return out


def allowed(k, n):
    if k == 3:
        return n in (64, 88) or n >= 96 and n%8 == 0
    if k == 19:
        return n >= 256 and n%8 == 0
    if k == 21:
        return n >= 162 and n%8 == 2
    raise ValueError("unexpected distance")


def finite():
    """Check every turn not already covered by a local window, including
    the two surviving short turns for which a mark needs ruling out.
    """
    todo = set()
    for s, (gap, _) in cores().items():
        k = len(s)-2
        for n in range(54, 256, 2):
            if 2*gap > n:
                continue
            if s in CORE.values():
                if n not in (64, 88) and allowed(k, n):
                    continue
            elif n-len(s) >= 120:
                continue
            todo.add(periodic(s, n))
    return sorted(todo)


def insertion_cases():
    cases = []
    for k, s in CORE.items():
        for n in range(256, 272, 2):
            if not allowed(k, n):
                w = periodic(s, n)
                longer = w[:120]+w[120:136]+w[120:]
                check(longer == periodic(s, n+16), "insertion position")
                cases.append((k, n, w))
    return cases


def insertions():
    cases = insertion_cases()
    request = "".join(f"{w} 120 16\n" for _, _, w in cases)
    a, b = (periods.native(tool, "insert", stdin=request) for tool in periods.ENGINES)
    check(a == b and len(cases) == 18, "insertion disagreement")
    result = []
    for (k, n, _), row in zip(cases, a.splitlines(), strict=True):
        depth, last = map(int, row.split())
        check(1 <= depth <= 9 and last > 0, "insertion layer")
        result.append([k, n, depth, last])
    return result


def census(threads):
    todo, out = finite(), []
    for cap in CAPS:
        req = "".join(w+"\n" for w in todo)
        raw = [periods.native(t, "long", cap, threads, stdin=req, threads=threads)
               for t in periods.ENGINES]
        # In long mode the fourth column says whether any phase is marked.
        rows = [periods.rows(data, todo, cap) for data in raw]
        for w in todo:
            check(rows[0][w][:3] == rows[1][w][:3] and rows[0][w][2] <= 1, "cycle mismatch")
        kept = [w for w in todo if rows[0][w][1]]
        out.append(dict(cap=cap, tested=len(todo), kept=len(kept),
                        hashes=[periods.digest(data) for data in raw]))
        print("Cyclic check", len(todo), "to", len(kept), flush=True)
        todo = kept
    check(todo == [periodic(CORE[3], n) for n in (64, 88)], "short remainders")
    check(all(table[w][3] <= 16000 for table in rows for w in todo), "past margin")
    check(all(not table[w][2] for table in rows for w in todo), "short mark")
    return out


def small():
    """The word can be nonprimitive only as a doubled one-payment word."""
    found = {}
    for row in periods.WORDS.read_text().splitlines():
        w, _, mask, *_ = row.split()
        if len(w)-2*w.count("1") == 2:
            found[w] = [i for i in range(len(w)) if int(mask) >> i & 1]
    check(found == {"0001": [2], periodic(CORE[3], 14): [0, 8],
                    periodic(CORE[3], 18): [3, 12]}, "short periods")
    return found


def compute(threads, rerun):
    plan = json.loads(PLAN.read_text())
    windows(plan)
    check(len(list(eighteen(plan))) == 31, "gap pairs")
    prior = {} if rerun else json.loads(REPORT.read_text())
    results = replay_windows(threads) if rerun else prior["windows"]
    table = census(threads) if rerun else prior["cyclic"]
    ins = insertions() if rerun else prior["insertions"]
    check([x[:2] for x in ins] == [[k, n] for k, n, _ in insertion_cases()], "insertion list")
    check(len(finite()) == table[0]["tested"] == 2083 and
          [x["kept"] for x in table] == [19, 7, 2], "finite list")
    return dict(short_primitive=small(), short_cores={s: list(v) for s, v in short_cores().items()},
                cores=len(cores()), spots=list(SPOTS), plan_sha256=sha256(PLAN.read_bytes()).hexdigest(),
                windows=results, cyclic=table, cut=120, block=16,
                columns=["distance", "period", "first_empty", "previous_vertices"], insertions=ins)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=3)
    parser.add_argument("--native", action="store_true", help="rebuild all graphs twice")
    parser.add_argument("--lean", action="store_true", help="rebuild and replay the Lean theorems")
    parser.add_argument("--write", action="store_true", help="refresh the report after a full replay")
    args = parser.parse_args()
    check(1 <= args.threads <= 32, "thread count")
    data = compute(args.threads, args.native or args.write)
    if args.lean or args.write:
        with TemporaryDirectory() as tmp:
            replay(Path(tmp), args.write)
    store(REPORT, data, args.write)
    if not (args.native or args.write):
        print("Used saved layer checks. Pass --native for both graph replays.")
    print(data["cores"], "cores,", len(data["insertions"]), "unbounded exclusions.")


if __name__ == "__main__":
    main()
