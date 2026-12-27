"""Check ring extinction for the first seven affine tests in every power-of-two base."""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, slow_graph as graph, slow_returns  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT/"results/slow_rings_lean.json"
REPORT = ROOT/"results/slow_rings.json"
MODULES = (*slow_returns.MODULES, "SlowPeriod", "SlowRing")
KEYS = ["Slow."+s for s in ("Test.primitive", "Test.gcd", "Test.transfer", "Test.sub", "Test.scale",
        "scaling", "Test.circuit", "Test.contract", "layer")]
LIMIT = 7


def templates():
    states, edges, stops = graph.concrete(4)
    check(len(states) == 44, "live states")
    graph.universal(states, edges, stops)
    return states


def states_text(states):
    def pack(row):
        return sum(c << i for i, c in enumerate(row))

    lines = [str(len(states))]
    for x in states:
        v = [*graph.letters(x, 0), graph.letters(x, 1)[1]]
        lines.append(" ".join(map(str, map(pack, v))))
    return "\n".join(lines)+"\n"


def parse(text, h):
    rows = []
    for i, line in enumerate(text.splitlines(), 1):
        a, j, vertices, edges, stops = map(int, line.split())
        check((a, j) == (h, i), "wrong layer")
        check(not rows or rows[-1][-1] > 0, "extra row after extinction")
        check((vertices, edges, stops) == (0, 0, 0)
              or 0 < stops < vertices <= edges+1, "invalid automaton size")
        rows.append([vertices, edges, stops])
    check(rows and rows[-1] == [0, 0, 0], "incomplete extinction")
    return rows


def native(engine, states, h, symmetry=True):
    data = f"{h} {int(symmetry)}\n"+states_text(states)
    return parse(subprocess.check_output([engine], text=True, input=data), h)


def concrete(states, b, h):
    """Use ordinary digit carries and full Cartesian products at a fixed radix."""
    @lru_cache(None)
    def options(x):
        return tuple(graph.successors(b, x))

    @lru_cache(None)
    def closes(x):
        high, low, t, w = x
        stop = (low, high, w, graph.reflected(t))
        return w == graph.reflected(w) and stop in options(x)

    same = {(graph.lift(x, b),)*h for x in states}
    current, counts = same, []
    while current:
        check(len(counts) < 36, "unresolved word")
        new = set()
        for x in current:
            for z in product(*map(options, x)):
                # (Y_i, E_{i+1}, waiting_i, new cut_{i+1})
                y = tuple((p[0], q[1], p[2], q[3]) for p, q in zip(z, z[1:]+z[:1]))
                if all(map(options, y)):
                    new.add(y)
        if not counts:
            new -= same
        check(not new & same, "reentry")
        check(not any(all(map(closes, x)) for x in new), "extra center")
        counts.append(len(new))
        current = new
    return counts


def coordinate(pair, k, center):
    """Independent NFA calculation. No quotient, next-step filters or symmetry."""
    net, ends = pair
    result, accepting = defaultdict(list), set()
    ids, queue = {(0, ()): 0}, [(0, ())]
    for i, (v, ctrl) in enumerate(queue):
        if v in ends and graph.final(ctrl):
            accepting.add(i)
        for row, w in net.get(v, ()):
            moves = graph.heads(row[k]) if i == 0 else graph.trans(ctrl, row[k])
            for new, state, ok in moves:
                if center and not ok:
                    continue
                u = w, state
                if u not in ids:
                    ids[u] = len(queue)
                    queue.append(u)
                result[i].append((row[:k]+(new,)+row[k+1:], ids[u]))
    return graph.trim(result, accepting)


def twist(row):
    def combine(a, b):
        if len(a) == 4:
            return a[:2]+b[2:]
        return (a[0], b[1], *a[2:4], *b[4:])
    return tuple(map(combine, row, row[1:]+row[:1]))


def outside(pair, states):
    net, ends = pair
    result, accepting = defaultdict(list), set()
    root = 0, 0, tuple(range(len(states)))
    queue, ids = [root], {root: 0}
    for i, (s, pos, possible) in enumerate(queue):
        if s in ends and not possible:
            accepting.add(i)
        for row, w in net.get(s, ()):
            remain = ()
            if len(set(row)) == 1:
                remain = tuple(j for j in possible
                               if row[0] == graph.letters(states[j], max(0, pos-1))[int(pos > 0)])
            u = w, min(2, pos+1), remain
            if u not in ids:
                ids[u] = len(queue)
                queue.append(u)
            result[i].append((row, ids[u]))
    return graph.trim(result, accepting)


def symbolic(states, h):
    """All exponents r>=2. Keep even cuts with no successor for one more layer."""
    first, ends = graph.templates(states)
    net = {i: [((a,)*h, v) for a, v in row] for i, row in first.items()}
    rows = []
    while ends:
        check(len(rows) < 36, "unresolved symbolic layer")
        if rows:
            center = net, ends
            for k in range(h):
                center = coordinate(center, k, True)
                if not center[1]:
                    break
            check(not center[1], "extra symbolic stop")
        for k in range(h):
            net, ends = coordinate((net, ends), k, False)
        net = {u: [(twist(a), v) for a, v in row] for u, row in net.items()}
        if not rows:
            net, ends = outside((net, ends), states)
        rows.append([len(net), sum(map(len, net.values())), len(ends)])
    return rows


def report(states, layers):
    check(len(layers) == LIMIT-1, "wrong number of rings")
    comparisons = []
    for h, rings in enumerate(layers, 2):
        if h <= 3:
            direct = symbolic(states, h)
            check(len(direct) == 1+len(rings), "extra unfiltered layer")
            comparisons.append(direct)
    digits = []
    for b, h in [(4, 2), (8, 2), (16, 2), (4, 3), (8, 3), (16, 3), (4, 4)]:
        counts = concrete(states, b, h)
        check(len(counts) <= len(layers[h-2]), "premature extinction")
        digits.append([b, h, counts])
    return dict(first_index=2, last_index=LIMIT, minimum_exponent=2,
                columns=["states", "arcs", "accepting_states"], layers=layers,
                independent_python_columns=["states_with_rows", "arcs", "accepting_states"],
                independent_python=comparisons, concrete_columns=["base", "index", "counts"],
                concrete=digits)


def main():
    import json

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--audit", action="store_true", help="also check h=4 symbolically in Python")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    states = templates()
    if args.search:
        layers = [native(args.native/"slow_rings", states, h) for h in range(2, LIMIT+1)]
    else:
        layers = json.loads(REPORT.read_text())["layers"]
    result = report(states, layers)
    store(REPORT, result, args.search and args.write)
    print("Extinction layers", [len(v) for v in layers], flush=True)
    if args.audit:
        direct = symbolic(states, 4)
        check(len(direct) == len(layers[2])+1, "h=4 symbolic audit")
        print("Python audit extinction layer", len(direct), flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
