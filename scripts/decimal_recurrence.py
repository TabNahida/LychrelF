"""Verify spacing between repeated palindrome visits on periodic decimal growth intervals."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_exclusion as exc, decimal_periods as periods  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

PLAN = ROOT/"results/decimal_recurrence_windows.json"
REPORT = ROOT/"results/decimal_recurrence.json"


def validate(job):
    """Return sufficient margins measured from the two *outermost* marks."""
    w, phase, marks, rows = job
    check(w in periods.OPEN and type(phase) is int and 0 <= phase < len(w), "word or phase")
    check(marks and marks[0] == 0 and sorted(set(marks)) == marks
          and all(type(t) is int and 0 <= t < 2000 and t % len(w) == 0 for t in marks),
          "marks must be distinct and equally phased")
    check((len(marks) == 1) == (phase != periods.OPEN[w]), "wrong visit phase")
    check(1 <= len(rows) <= 100 and (len(marks) > 1 or len(rows) == 1), "round count")
    check(len({r[0] for r in rows}) == 1 or len(marks) == 2, "only a pair can change anchors")
    left = right = 0
    previous = [0]*len(marks)
    for i, (side, l, r, keep, segments) in enumerate(rows):
        check(all(type(v) is int for v in [side, l, r, keep]) and 0 <= side < len(marks),
              "marked row")
        a = marks[side]
        check(a <= l <= 2048 and marks[-1]-a <= r <= 2048, "missing mark")
        left, right = max(left, l-a), max(right, r+a-marks[-1])
        depth = 0
        for stop, u, v in segments:
            check(all(type(x) is int for x in (stop, u, v))
                  and depth < stop <= 500 and 0 <= u <= l and 0 <= v <= r,
                  "invalid column cut")
            l, r, depth = u, v, stop
        if i+1 == len(rows):
            check(keep == 0, "must end with an empty layer")
        else:
            check(max(previous[side], 1) <= keep <= depth, "projection length")
            previous[side] = keep
    return left, right


def request(job):
    """Recenter open intervals without changing the absolute locations of the marks."""
    validate(job)
    w, phase, marks, rows = job
    a = marks[rows[0][0]]
    switch = any(i != rows[0][0] for i, *_ in rows)
    cases = [phase, 0, 0, [[k, seg] for _, _, _, k, seg in rows]]
    lines = [w, "1", f"{phase} {len(rows)}"]
    for side, l, r, k, seg in rows:
        cols = list(exc.intervals(seg))
        lines.append((f"{side} " if switch else "")+f"{-l} {r+1} {len(cols)} {k}")
        lines.extend(f"{u} {v}" for _, u, v in cols)
    offsets = [t-a for t in marks if t != a]
    if switch:
        first = second = ["anchors", marks[-1]]
    elif offsets:
        first, second = ["marks", *offsets], ["feedback", *offsets]
    else:
        first, second = [], ["windows"]
    return [cases], first, second, "\n".join(lines)+"\n"


def verify(job, threads):
    plans, first, second, data = request(job)
    signed = periods.native("decimal_exclusion", *first, stdin=data, threads=threads)
    result = exc.consume(plans, signed)[0]
    w, p, marks, rows = job
    if len(marks) == 1:
        _, l, r, k, seg = rows[0]
        periods.open_checks({w: [(p, l, r, [(k, seg)])]}, threads, True)
        return result
    ordinary = periods.native("audit_decimal_periods", *second, stdin=data)
    # Compare every layer, projection (including both extrema) and final rejection.
    expected = []
    for line in signed.splitlines():
        t = line.split()
        expected.append(" ".join(t[0:2]+[t[4], t[6]]) if len(t) == 8 else line)
    check(expected == ordinary.splitlines(), "ordinary carry replay differs")
    return result


LEAN = ROOT/"results/decimal_recurrence_lean.json"
KEYS = tuple("DecimalRead.Quarter.Band."+k for k in (
    "checked", "actual", "arrive", "leave", "center", "zero", "protectedFour",
    "protectedStripe", "padding", "pack", "segment", "threshold", "bound", "slope", "density",
))


def replay(folder, write):
    from scripts import decimal_deficit as deficit, proof_replay as pr
    modules = deficit.MODULES[:deficit.MODULES.index("DeficitCost")+1] + (
        "QuarterCost", "QuarterData", "QuarterCheck", "QuarterTable", "QuarterFlow",
        "QuarterLimit", "QuarterStripe", "TradeCheck", "TradeLocal", "TradeValue", "TradeBounds",
        "QuarterCount",
    )
    data = pr.verify(folder, modules, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in modules}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def phase_checks():
    """Reuse the original one-mark plans for the two longer words."""
    data = json.loads(periods.PLAN.read_text())
    check((data["left"], data["right"]) == (118, 236), "phase margins")
    cuts = {(w, p): seq for w, p, seq in data["cuts"]}
    jobs = []
    for w in sorted(periods.OPEN, key=len):
        if len(w) == 4:
            continue
        for p, d in enumerate(data["depths"][w]):
            if d is not None:
                _, l, r, steps = periods.one_window(p, 118, 236, d, cuts.get((w, p), []))
                jobs.append([w, p, [0], [[0, l, r, k, list(map(list, seg))] for k, seg in steps]])
    return jobs


def schedules():
    jobs = json.loads(PLAN.read_text())+phase_checks()
    seen = set()
    for job in jobs:
        validate(job)
        w, p, marks, _ = job
        sig = w, p, tuple(marks)
        check(sig not in seen, "duplicate mark test")
        seen.add(sig)
    return sorted(jobs, key=lambda item: (len(item[0]), len(item[2]), item[1], item[2]))


def minimum_span(patterns, count):
    """All offsets are in turns. Hits in the forbidden subset need not be consecutive."""
    from itertools import combinations
    for end in range(count-1, 100):
        for inner in combinations(range(1, end), count-2):
            points = (0, *inner, end)
            if not any(origin+pattern[-1] <= end and all(origin+j in points for j in pattern)
                       for origin in points for pattern in patterns):
                return end
    raise ValueError("increase counting horizon")


def spacing(jobs, w, left, right, count):
    patterns = []
    removed = set()
    for job in jobs:
        if job[0] != w:
            continue
        l, r = validate(job)
        if l > left or r > right:
            continue
        if len(job[2]) == 1:
            removed.add(job[1])
        else:
            patterns.append(tuple(t//len(w) for t in job[2]))
    check(set(range(len(w)))-removed == {periods.OPEN[w]}, "missing phase test")
    bounds = [len(w)*minimum_span(patterns, k) for k in range(2, count+1)]
    return dict(word=w, phase=periods.OPEN[w], earlier=left, later=right,
                tests=len(patterns)+len(removed), span_lower_bounds_from_two_visits=bounds)


def heights():
    """Independent two-sum reachability with budgets zero through two."""
    from scripts.decimal_quarter import image
    from itertools import product
    import re
    states = list(product(range(1, 19), range(19)))
    edges = [(s, v, d) for s in states for h in (0, 1) for v, _, d in [image(s, h)]]

    def layers(moves, depth):
        dist = dict.fromkeys(states, 0)
        out = {s: [0, 0, 0] for s in states}
        for j in range(1, depth+1):
            nxt = dict.fromkeys(states, 3)
            for s, v, d in moves:
                nxt[v] = min(nxt[v], dist[s]+d)
            for s in states:
                for i in range(nxt[s], 3):
                    out[s][i] = j
            dist = nxt
        return out

    past = layers(edges, 6)
    future = layers([(v, s, d) for s, v, d in edges], 12)
    path = ROOT/"formal/QuarterStripe.lean"
    words = re.findall(r"^  \| (\d+) => (0x[0-9a-f]+)$", path.read_text(), re.M)
    check([int(i) for i, _ in words] == list(range(1, 19)), "height rows")
    for a, digits in words:
        packed = 0
        for b in range(19):
            s = int(a), b
            for j, h in enumerate(past[s]+future[s]):
                packed += h << (24*b+4*j)
            if s[0] not in (1, 2, 5, 10):
                check(all(past[s][i] < 6 or future[s][2-i] < 12 for i in range(3)),
                      "unexpected leading sum")
        check(packed == int(digits, 16), "incorrect height certificate")
    return dict(states=len(states), moves=len(edges), maximum_cost=2, trim_left=6, trim_right=12,
                source_sha256=sha256(path.read_bytes()).hexdigest())


def catalog(jobs, answers):
    entries = []
    for job, ans in zip(jobs, answers, strict=True):
        w, p, marks, rows = job
        last = rows[-1][-1]
        check(ans["phase"] == p and ans["last_column"] == (last[-1][0] if last else 0)+1,
              "empty layer number")
        check(len(ans["projected_sets"]) == len(rows)-1 and all(t > 0 for t in ans["projected_sets"]),
              "projection counts")
        check(0 <= ans["peak_vertices"] <= ans["vertices"] and 0 <= ans["peak_arcs"] <= ans["arcs"],
              "layer sizes")
        check(len(bytes.fromhex(ans["sha256"])) == 32, "invalid transcript digest")
        entries.append(dict(period=len(w), marks=marks, **ans))
    groups = [spacing(jobs, "0001", 78, 90, 2), spacing(jobs, "0001", 195, 189, 2),
              spacing(jobs, "000100011", 205, 242, 4),
              spacing(jobs, "00001110001", 290, 345, 3)]
    check(groups[0]["span_lower_bounds_from_two_visits"] == [48]
          and groups[1]["span_lower_bounds_from_two_visits"] == [156], "spacing for the Lean bound")
    return dict(plan_sha256=sha256(PLAN.read_bytes()).hexdigest(),
                phases_sha256=sha256(periods.PLAN.read_bytes()).hexdigest(),
                heights=heights(), bounds=groups, tests=len(entries),
                rounds=sum(len(t[3]) for t in jobs), vertices=sum(a["vertices"] for a in answers),
                arcs=sum(a["arcs"] for a in answers), cases=entries)


def main():
    from tempfile import TemporaryDirectory
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=2)
    parser.add_argument("--search", action="store_true", help="recompute all layers in both engines")
    parser.add_argument("--lean", action="store_true", help="replay the exported Lean declarations")
    parser.add_argument("--write", action="store_true", help="replace reports after full checks")
    args = parser.parse_args()
    check(1 <= args.threads <= 64, "thread count")
    check(not args.write or args.search and args.lean, "use --search --lean to rewrite results")
    jobs = schedules()
    if args.search:
        check(sorted(tuple(map(int, line.split()))
                     for line in periods.native("decimal_exclusion", "rules").splitlines())
              == exc.rules(), "local rules")
        answers = [verify(job, args.threads) for job in jobs]
    else:
        saved = json.loads(REPORT.read_text())
        answers = [{k: v for k, v in row.items() if k not in ("period", "marks")}
                   for row in saved["cases"]]
    result = catalog(jobs, answers)
    if args.lean:
        with TemporaryDirectory() as tmp:
            replay(Path(tmp), args.write)
    store(REPORT, result, args.write)
    print("Replayed" if args.search else "Read", result["tests"], "exclusion tests.")
    for row in result["bounds"]:
        print(row["word"], row["earlier"], row["later"], row["span_lower_bounds_from_two_visits"])


if __name__ == "__main__":
    main()
