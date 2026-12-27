"""Bound waiting times in the minimum binary phase by paths through carry panels."""
from __future__ import annotations

import argparse
from collections import defaultdict
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import half_cycles, half_panels, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

DATA = ROOT/"formal/HalfPlans.lean"
REPORT = ROOT/"results/half_limits.json"
LEAN = ROOT/"results/half_limits_lean.json"
MODULES = (*half_cycles.MODULES, "HalfPlan", "HalfPlans", "HalfOrder", "HalfLimit", "HalfRatio")
KEYS = ["Half.Time."+s for s in ("horizon", "criterion", "align", "reach", "increasing",
        "monotone", "safe", "covered", "example44", "geometric", "ratio")]
NUM, DEN = 170617, 100000
START = 34


def plan(panel):
    """Path keys start at 1. A transient component has key 0 and costs one."""
    rows, hops, _, _ = panel
    end = list(half_panels.finish(rows))
    order = half_panels.ranks(end)
    term = defaultdict(int)
    for u, v, _ in sorted(end, key=lambda e: order[e[0]]):
        term[v] = max(term[v], term[u]+int(u != v))
    check(all(a == b or term[a] < term[b] for a, b, _ in end), "terminal cycle")
    base = max(term.values(), default=0)+1
    scores = half_panels.dense({3*(3*u+s)+d+1: z for (u, s, d), z in term.items()}, 0)
    key, pred = {}, defaultdict(set)
    for (u, s), (v, t), _ in half_panels.lift(rows):
        a, child, _ = hops[3*u+s]
        b, child2, _ = hops[3*v+t]
        if a == b:
            check(child == child2 and key.setdefault(a, child+1) == child+1, "child")
        else:
            check(a < b, "component order")
            pred[b].add(a)
    slots, ends, tops = [], [], set()
    for i in range(max(r for r, _, _ in hops)+1):
        before = set().union(*(ends[j] for j in pred[i]))
        tag = key.get(i, 0)
        slots.append((tag, sorted(before)))
        ends.append({(tag,)} | {(tag, *p) for p in before})
        tops.update(ends[-1])
    return base, scores, slots, sorted(tops)


def budgets(plans, limit):
    """Evaluate the path lists sent to Lean, bottom up."""
    values = [[base for base, *_ in plans]]
    for _ in range(limit):
        w = [1, *values[-1]]
        values.append([max([1]+[sum(w[j] for j in p) for p in tops])
                       for *_, tops in plans])
    return values


def lean(plans):
    def paths(ps):
        return str(list(map(list, ps))).replace(" ", "")

    def group(lo, hi):
        if hi-lo == 1:
            return f"c{lo}"
        mid = (lo+hi)//2
        return f"(if i<{mid} then {group(lo, mid)} else {group(mid, hi)})"

    n = len(plans)
    out = ["import HalfData", "import HalfPlan", "", "namespace Half.Time",
           "open Half.Data", "set_option maxRecDepth 50000", "set_option maxHeartbeats 60000000"]
    for i, (base, scores, slots, tops) in enumerate(plans):
        entries = ",\n   ".join(f"⟨{key},{paths(ps)}⟩" for key, ps in slots)
        out.extend([f"def c{i} : Plan := ⟨{base},{scores},", "  ["+entries+"],",
                    "  "+paths(tops)+"⟩"])
    out.append(f"def plans (i : Nat) : Plan := if i<{n} then {group(0, n)} else ⟨1,[],[],[]⟩")
    for i in range(n):
        out.append(f"theorem safe{i} : legal board plans {i} := by decide +kernel")
    out.append("theorem safe : ∀ i, legal board plans i")
    for i in range(n):
        out.append(f"  | {i} => safe{i}")
    out.extend([f"  | i+{n} => by", "    unfold legal",
                f"    rw [show board (i+{n})=⟨[],[],[],[]⟩ by unfold board;rw [ite_eq_right (by omega)]]",
                "    simp", "#print axioms safe", "end Half.Time"])
    return "\n".join(out)+"\n"


def dag(panel):
    """Extract the weighted component graph directly from the carry table."""
    rows, hops, *_ = panel
    arcs = half_panels.lift(rows)
    pred, child = defaultdict(set), {}
    for (u, s), (v, t), _ in arcs:
        a, c, _ = hops[3*u+s]
        b, _, _ = hops[3*v+t]
        if a == b:
            child[a] = c
        else:
            pred[b].add(a)
    return [(sorted(pred[i]), child.get(i)) for i in range(max(h[0] for h in hops)+1)]


def longest(graph, previous):
    lengths = []
    for sources, sub in graph:
        lengths.append(max((lengths[r] for r in sources), default=0)
                       + (1 if sub is None else previous[sub]))
    return max(lengths, default=1)


def report(data, plans):
    graphs = list(map(dag, data))
    values = budgets(plans, 98)
    for x, y in zip(values, values[1:]):
        check([longest(graph, x) for graph in graphs] == y, "DAG and path lists disagree")
    check(all(DEN*b <= NUM*a for a, b in zip(values[START], values[START+1])), "ratio")
    rows = []
    for d in (4, 5, 6, 8, 12, 16, 20, 24, 32, 44, 64, 72, 100, 128, 200):
        bound = values[(d-4)//2][0]
        rows.append([d, bound, 2*bound+5, (1 << (d-2))+5])
    for d, _, _, hit, _, _, fail, _ in half_cycles.report(half_cycles.TRACES.read_text())["rows"]:
        steps = 2*values[(d-4)//2][0]
        check((hit or 0) <= steps and (fail or 0) < steps+5, "observed decision time")
    return dict(components=sum(map(len, graphs)), path_lists=sum(len(p[3]) for p in plans),
                numerator=NUM, denominator=DEN, from_depth=START,
                vector=values[START], next_vector=values[START+1],
                columns=["bits", "root_budget", "sufficient_pairs", "old_sufficient_pairs"],
                rows=rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = half_panels.panels()
    plans = list(map(plan, data))
    text = lean(plans)
    result = report(data, plans)
    if args.write:
        DATA.write_text(text)
    check(DATA.read_text() == text, "generated plans")
    store(REPORT, result, args.write)
    print("Verified", result["components"], "components and", result["path_lists"], "paths")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)
        print("Replayed", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
