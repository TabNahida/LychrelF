"""Replay palindromic output exclusions for a cyclic decimal growth record.

The compact plan stores time intervals only. Source and target masks and the
prefix sets passed from one round to the next must all be reconstructed.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_laps as laps, decimal_reset as reset, decimal_signal as signal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

PLAN = ROOT/"results/decimal_exclusion_plan.json"
REPORT = ROOT/"results/decimal_exclusion.json"
LEAN = ROOT/"results/decimal_exclusion_lean.json"
MODULES = reset.MODULES[:reset.MODULES.index("ResetEvent")+1]+(
    "SignalMirror", "StripPadded", "RunCertificate", "PowerBases", "PowerAncestors",
    "PowerCount", "EvenEntrance", "PositiveSteps", "MarkCell", "MarkLayers",
    "MarkFeedback", "MarkTail", "MarkCount", "MarkTable",
)
KEYS = tuple("DecimalMark."+s for s in (
    "infinite_tail", "visits", "costs", "peak", "radii", "cleared", "windows",
    "original", "tail", "safe", "defect", "bound_visits", "charged",
    "start", "unrestricted", "advance", "save", "reject",
    "forward", "backward", "retain", "exclusion", "beginAt", "local_step", "digit",
)) + ("DecimalStrip.full_cell", "VanLandingham.strict_iff")


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)

W = signal.W
P = len(W)
B = 472
NATIVE = ROOT/"build/native"
LARGE = {10, 13, 17, 23, 27}
SMALL = set(range(P))-LARGE
MASK = (1 << 19)-1
GATES = [(d, a, c) for d in (1, 10) for a in range(-1, d) for c in (0, 1)]


def intervals(segments):
    previous = 0
    for endpoint, left, right in segments:
        for j in range(previous+1, endpoint+1):
            yield j, -left, right+1
        previous = endpoint


def validate(obj):
    """Check the shape, all 53 phases and all cuts, before starting a replay."""
    check(obj["word"] == W and P == 53, "unexpected schedule")
    plans = obj["phases"]
    check([p for p, *_ in plans] == list(range(P)), "phases missing or out of order")
    for p, l, r, rounds in plans:
        check(0 <= l <= B and 0 <= r <= B and rounds, "invalid margin")
        check(len(rounds) == 1 or W[p] == "0", "feedback at a growing step")
        old = 0
        for number, (project, segments) in enumerate(rounds):
            x, y, width = l, r, 0
            for stop, a, b in segments:
                check(0 <= a <= x and 0 <= b <= y, "time interval expanded")
                check(width < stop <= 500, "unsorted columns")
                x, y, width = a, b, stop
            if number+1 == len(rounds):
                check(project == 0, "no final rejection")
            else:
                check(0 < project <= width and project >= old, "invalid projection")
                old = project
    return plans


def plans():
    return validate(json.loads(PLAN.read_text()))


def encode(selection, word=W):
    lines = [word, str(len(selection))]
    for p, l, r, rounds in selection:
        lines.append(f"{p} {len(rounds)}")
        for project, segments in rounds:
            widths = list(intervals(segments))
            lines.append(f"{-l} {r+1} {len(widths)} {project}")
            lines.append(" ".join(f"{a} {b}" for _, a, b in widths))
    return "\n".join(lines)+"\n"


@cache
def moves(gate, flags):
    """Solve for the new high offset, checking divisibility at each value."""
    d, a, c = gate
    choices = []
    for q in range(19):
        e, low = divmod(q+c, 10)
        options = []
        for b in range(-1, d):
            high, rem = divmod(q+10*a-b, d)
            if rem or not 0 <= high <= 9:
                continue
            if flags & 1 and high != low:
                continue
            if flags & 2 and min(q, high) == 0:
                continue
            options.append((high+low, (d, b, e)))
        choices.append(tuple(options))
    return tuple(choices)


def rules():
    rows = []
    for flags in range(4):
        for g, gate in enumerate(GATES):
            for q, options in enumerate(moves(gate, flags)):
                for s, new in options:
                    rows.append((flags, g, q, s, GATES.index(new)))
    return sorted(rows)


@cache
def parents(gate, flags, target):
    return sum(1 << q for q, steps in enumerate(moves(gate, flags))
               if any(target >> s & 1 for s, _ in steps))


def lift(graph, start, j, lo, hi, feedback):
    """A small-window verifier. Vertex names are whole base-19 numbers.

    Go backward first. The forward traversal emits only arcs of complete
    paths. Forget columns of time outside the plan after checking support.
    """
    n = len(graph)
    end = start+n
    marked = -start
    base = 2*int(j == 1)
    supported = [None]*n+[{y: MASK for _, y, _ in graph[-1]}]
    for i in reversed(range(n)):
        flags = base+int(i == marked)
        prior = defaultdict(int)
        after = supported[i+1]
        for a, b, z in graph[i]:
            if target := after.get(b, 0):
                prior[a] |= parents(z, flags, target)
        if i == marked and j in feedback:
            for a in prior:
                prior[a] &= feedback[j].get(a, 0)
        if not any(prior.values()):
            return None
        supported[i] = prior
    here = supported[0]
    result = []
    sizes = []
    marked_inputs = None
    check(start <= lo <= 0 < hi <= end, "columns out of order")
    for i in range(hi-start):
        flags = base+int(i == marked)
        after = supported[i+1]
        keep = i+start >= lo
        if keep:
            sizes.append(sum(m.bit_count() for m in here.values()))
        if i == marked:
            marked_inputs = here
        there = defaultdict(int)
        edges = []
        for a, b, z in graph[i]:
            left, right = here.get(a, 0), after.get(b, 0)
            if not left or not right:
                continue
            options = moves(z, flags)
            while left:
                bit = left & -left
                q = bit.bit_length()-1
                left -= bit
                for s, new in options[q]:
                    if right >> s & 1:
                        there[b] |= 1 << s
                        if keep:
                            edges.append((19*a+q, 19*b+s, new))
        if keep:
            result.append(edges)
        here = there
    sizes.append(sum(m.bit_count() for m in here.values()))
    check(min(sizes) > 0, "empty supported layer")
    return result, sizes, marked_inputs


def project(here, width, k):
    """Project a set of base-19 words to k columns. Keep leading zeros."""
    words = {(19*v+q)//19**(width-k) for v, mask in here.items()
             for q in range(19) if mask >> q & 1}
    allowed = {j: defaultdict(int) for j in range(1, k+1)}
    for x in words:
        for j in reversed(range(1, k+1)):
            x, q = divmod(x, 19)
            check(q <= 9, "non-digit sum at a flat mark")
            allowed[j][x] |= 1 << q
    def decimal(x):
        return "".join(str(x//19**a % 19) for a in reversed(range(k)))
    return allowed, f"keep {k} {len(words)} {decimal(min(words))} {decimal(max(words))}"


def plain(plan):
    p, left, right, rounds = plan
    feedback = {}
    for k, segments in rounds:
        start, j = -left, 0
        graph = [[(0, 0, (10**int(W[(p+t) % P]), 0, 0))] for t in range(start, right+1)]
        for j, lo, hi in intervals(segments):
            step = lift(graph, start, j, lo, hi, feedback)
            check(step is not None, "unexpected early exclusion")
            graph, sizes, center = step
            yield (f"{p} {j} {lo} {hi} {sizes[-lo]} {len(graph[-lo])} "
                   f"{sum(sizes)} {sum(map(len, graph))}")
            start = lo
            del step
        if k:
            feedback, line = project(center, j, k)
            yield line
        else:
            check(lift(graph, start, j+1, 0, 1, feedback) is None, "a path survived")
            yield f"{p} {j+1} empty"

def costs(schedule):
    """Count affected centers around a single error by two different sums."""
    bounds = [(l, r) for _, l, r, _ in schedule]
    values = []
    for d in range(P):
        # Affected offsets h satisfy -r[p] <= h <= l[p], h == p-d mod P.
        a = sum((d+l-p)//P-(d-r-1-p)//P for p, (l, r) in enumerate(bounds))
        b = 0
        for h in range(-B, B+1):
            l, r = bounds[(d+h) % P]
            b += -r <= h <= l
        check(a == b, "error incidence count")
        values.append(a)
    check(sum(values) == sum(l+r+1 for l, r in bounds), "double count")
    return values


def margins(schedule):
    """Compare the numbers in the Lean corollary directly with the replay plan."""
    lean = (ROOT/"formal/MarkTable.lean").read_text()
    for name, index in (("left", 1), ("right", 2)):
        table = lean.split(f"def {name} (p : Nat) : Nat :=", 1)[1].split("[p]?.getD", 1)[0]
        check(json.loads(table) == [row[index] for row in schedule], "different margins")
    block = (ROOT/"formal/SignalBlock.lean").read_text().split(
        "def block : List Int :=", 1)[1].split("]", 1)[0]+"]"
    check(json.loads(block) == [10**int(x) for x in W], "different Lean cycle")


def concrete():
    """An ordinary scalar witness contains complete windows for all phases."""
    raw = (ROOT/"results/decimal_55143.txt").read_text().strip()
    x = raw[:180]+raw[-180:]
    for t in range(1081):
        y = str(int(x)+int(x[::-1]))
        check(y.encode() == laps.add(x.encode()), "decimal addition disagrees")
        if t < 1080:
            check(len(y)-len(x) == int(W[(6+t) % P]), "witness lost the schedule")
            if B <= t < 1080-B:
                check(y != y[::-1], "palindrome in a covered output")
        else:
            check(len(y)-len(x) != int(W[(6+t) % P]), "first mismatch")
        x = y
    return {"digits_at_each_end": 180, "phase": 6, "matching_steps": 1080,
            "first_covered_output": B+1, "last_covered_output": 1080-B}


def analyze(plan, rows):
    """Collect counts from one successful replay. Reject an incomplete transcript."""
    p, _, _, rounds = plan
    transcript = []
    vertices = edges = max_vertices = max_edges = 0
    sizes = []
    def read():
        line = next(rows, "")
        check(line, f"missing output for phase {p}")
        transcript.append(line+"\n")
        return line.split()

    for k, segments in rounds:
        j = 0
        for j, lo, hi in intervals(segments):
            a, b, u, v, m, n, nv, ne = map(int, read())
            check((a, b, u, v) == (p, j, lo, hi), "unexpected interval")
            check(0 < m <= nv and 0 < n <= ne, "vertex and arc counts")
            vertices += nv
            edges += ne
            max_vertices = max(nv, max_vertices)
            max_edges = max(ne, max_edges)
        if k:
            tag, width, count, first, last = read()
            check(tag == "keep" and int(width) == k and int(count) > 0, "projection")
            check(first <= last and first.isdigit() and last.isdigit()
                  and len(first) == len(last) == k, "prefix extent")
            sizes.append(int(count))
        else:
            check(read() == [str(p), str(j+1), "empty"], "no exclusion")
    return {"phase": p, "last_column": j+1, "projected_sets": sizes,
            "vertices": vertices, "arcs": edges, "peak_vertices": max_vertices,
            "peak_arcs": max_edges,
            "sha256": hashlib.sha256("".join(transcript).encode()).hexdigest()}


def consume(selection, output):
    rows = iter(output.splitlines())
    cases = [analyze(plan, rows) for plan in selection]
    check(next(rows, None) is None, "trailing output")
    return cases


def report(schedule, cases):
    check([c["phase"] for c in cases] == list(range(P)), "incomplete computation")
    weights = costs(schedule)
    return {
        "word": W,
        "plan_sha256": hashlib.sha256(PLAN.read_bytes()).hexdigest(),
        "radius": B, "number_of_additions": 2*B+1,
        "phase_count_one_column": sum(c["last_column"] == 1 for c in cases),
        "affected_centers_by_error_phase": weights, "max_affected_centers": max(weights),
        "witness": concrete(), "case_counts": cases,
    }


def native(selection, cuda=False, threads=6):
    if cuda:
        command = [NATIVE/"cuda_exclusion", "463000000"]
    else:
        exe = NATIVE/"decimal_exclusion"
        library = subprocess.check_output([exe, "rules"], text=True)
        check(sorted(tuple(map(int, line.split())) for line in library.splitlines()) ==
              rules(), "different carry transitions")
        command = [exe]
    output = subprocess.check_output(command, text=True, input=encode(selection),
                                     env=dict(os.environ, OMP_NUM_THREADS=str(threads),
                                              OMP_WAIT_POLICY="PASSIVE", MALLOC_ARENA_MAX="3"))
    return consume(selection, output)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", action="store_true", help="replay on the CPU")
    ap.add_argument("--cuda", action="store_true", help="replay on a CUDA device")
    ap.add_argument("--threads", type=int, default=6, help="CPU reconstruction threads")
    ap.add_argument("--small", action="store_true", help="independent Python replay of 48 phases")
    ap.add_argument("--phase", type=int, choices=range(P), help="replay one zero-based phase")
    ap.add_argument("--lean", action="store_true", help="replay the general proofs")
    ap.add_argument("--write", action="store_true", help="replace the report after a full replay")
    args = ap.parse_args()
    check(args.threads >= 1, "thread count")
    schedule = plans()
    margins(schedule)
    if args.lean:
        with TemporaryDirectory() as d:
            replay(args.write, Path(d))
        if not (args.native or args.cuda or args.small or args.phase is not None):
            return
    check(not args.write or (args.phase is None and (args.cuda or args.native)),
          "writing requires a full native or GPU replay")
    cases = None if args.write else json.loads(REPORT.read_text())["case_counts"]
    selection = schedule if args.phase is None else [schedule[args.phase]]
    for label, enabled in [("CPU", args.native), ("CUDA", args.cuda)]:
        if not enabled:
            continue
        data = native(selection, label == "CUDA", args.threads)
        if cases is None:
            cases = data
        else:
            check(data == [cases[p] for p, *_ in selection], label+" transcript")
        print(label, "excluded", len(data), "phases.", flush=True)
    if args.small or not (args.native or args.cuda):
        subset = SMALL if args.small else {p for p, _, _, a in schedule if not a[-1][1]}
        if args.phase is not None:
            check(args.phase in SMALL, "use --native or --cuda for a large phase")
            subset = {args.phase}
        for p in sorted(subset):
            check(analyze(schedule[p], iter(plain(schedule[p]))) == cases[p], "Python replay")
        print("Python excluded", len(subset), "phases.", flush=True)
    result = report(schedule, cases)
    store(REPORT, result, args.write)
    print("Window", result["number_of_additions"], "additions, maximum error cost",
          result["max_affected_centers"])


if __name__ == "__main__":
    main()
