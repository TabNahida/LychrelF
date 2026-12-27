"""Build the finite induction table for binary rings of any circumference.

The table is a proof hint. HalfBoard.lean recomputes all local transitions
and checks the ranks, inverse vertex names, membership and terminal loops.
"""
from __future__ import annotations

from collections import defaultdict
from functools import lru_cache

from scripts.return_seeds import check

ROOT_GATE = (1, 0, 0, 1, 1)


@lru_cache(None)
def moves(gate, s):
    """Two additions, the second with a buffered leading bit."""
    a, f, c, d, z = gate
    steps = []
    for k in (0, 1):
        high = s+k-2*a
        if high not in (0, 1):
            continue
        low, digit = divmod(s+f, 2)
        t = high+digit
        for m in (0, 1):
            y = t+m-2*c
            if y in (0, 1):
                tail, last = divmod(t+d, 2)
                steps.append((z+last, (k, low, m, tail, y)))
    return tuple(steps)


@lru_cache(None)
def windows(p, q, s):
    return [(t, a, b) for r, a in moves(p, s) for t, b in moves(q, r)]


def closing(gate, middle):
    """A center is empty (-1), zero, or one."""
    a, f, c, d, z = gate
    if middle < 0:
        return [z] if (a, c) == (f, d) else []
    return [z+d] if (a, c) == (middle, f) else []


def start():
    return tuple(sorted((0, 0, (s, a, b)) for s in range(3)
                        for t, a, b in windows(ROOT_GATE, ROOT_GATE, s) if t == 1))


def lift(rows):
    return [((u, s), (v, t), (x, a, b)) for u, v, (s, p, q) in rows
            for x in range(3) for t, a, b in windows(p, q, x)]


def finish(rows):
    for u, v, (s, p, q) in rows:
        for d in (-1, 0, 1):
            for z in closing(p, d):
                if d < 0:
                    for t in closing(q, z):
                        yield (u, s, d), (v, t, d), None
                else:
                    for t, gate in moves(q, z):
                        for e in closing(gate, -1):
                            yield (u, s, d), (v, t, e), None


def ranks(arcs):
    """Kosaraju ordering. Arcs between distinct components go forward."""
    adj, rev = defaultdict(list), defaultdict(list)
    for u, v, _ in arcs:
        adj[u].append(v)
        rev[v].append(u)
    queue, seen, rank = [], set(), {}

    def visit(u):
        if u in seen:
            return
        seen.add(u)
        for v in adj[u]:
            visit(v)
        queue.append(u)

    def assign(u, index):
        if u in rank:
            return
        rank[u] = index
        for v in rev[u]:
            assign(v, index)

    for u in list(adj):
        visit(u)
    index = 0
    for u in reversed(queue):
        if u not in rank:
            assign(u, index)
            index += 1
    return rank


def children(arcs, rank):
    adj = defaultdict(list)
    for u, v, label in arcs:
        if rank[u] == rank[v]:
            adj[u].append((v, label))
    seen = set()
    for first in adj:
        if first in seen:
            continue
        names, queue, rows = {first: 0}, [first], []
        for u in queue:
            for v, label in adj[u]:
                if v not in names:
                    names[v] = len(queue)
                    queue.append(v)
                rows.append((names[u], names[v], label))
        seen.update(queue)
        yield names, tuple(sorted(set(rows)))


def dense(mapping, default):
    return [mapping.get(i, default) for i in range(max(mapping, default=-1)+1)]


def panels():
    todo = [start()]
    ids = {todo[0]: 0}
    data = []
    for rows in todo:
        arcs = lift(rows)
        rank = ranks(arcs)
        hop = {u: (r, 0, 0) for u, r in rank.items()}
        back = {}
        for names, child in children(arcs, rank):
            if child not in ids:
                ids[child] = len(todo)
                todo.append(child)
            for u, i in names.items():
                check(i < 8, "vertex slot")
                hop[u] = rank[u], ids[child], i
                back[8*rank[u]+i] = u
        end = list(finish(rows))
        score = ranks(end)
        check(all(u == v or score[u] < score[v] for u, v, _ in end), "terminal cycle")
        data.append((rows, dense({3*u+s: v for (u, s), v in hop.items()}, (0, 0, 0)),
                     dense(back, (0, 0)),
                     dense({3*(3*u+s)+d+1: v for (u, s, d), v in score.items()}, 0)))
    return data


def census(data):
    rows = [r for r, *_ in data]
    end = [list(finish(r)) for r in rows]
    return dict(panels=len(rows), rows=sum(map(len, rows)), largest=max(map(len, rows)),
                lifted=sum(len(lift(r)) for r in rows),
                terminal=sum(map(len, end)), loops=sum(a == b for c in end for a, b, _ in c))


def lean(data):
    def show(parts):
        return "⟨"+",".join(map(str, parts))+"⟩"

    def array(parts):
        return "["+",".join(parts)+"]"

    def group(lo, hi):
        if hi-lo == 1:
            return f"p{lo}"
        mid = (lo+hi)//2
        return f"(if i<{mid} then {group(lo, mid)} else {group(mid, hi)})"

    size = len(data)
    out = ["import HalfBoard", "", "namespace Half.Data", "set_option maxRecDepth 50000",
           "set_option maxHeartbeats 30000000"]
    for idx, (net, hops, back, scores) in enumerate(data):
        rows = [show([u, v, s, show(p), show(q)]) for u, v, (s, p, q) in net]
        out.extend([f"def p{idx} : Panel := ⟨", "  ["+",\n   ".join(rows)+"],",
                    "  "+array(map(show, hops))+",", "  "+array(map(str, back))+",",
                    "  "+str(scores)+"⟩"])
    out.append(f"def board (i : Nat) : Panel := if i<{size} then {group(0, size)} else ⟨[],[],[],[]⟩")
    out.append("theorem start : initial board := by decide +kernel")
    for i in range(size):
        out.append(f"theorem safe{i} : verified board {i} := by decide +kernel")
    out.append("theorem safe : ∀ i, verified board i")
    for i in range(size):
        out.append(f"  | {i} => safe{i}")
    out.extend([f"  | i+{size} => by", "    unfold verified",
                f"    rw [show board (i+{size})=⟨[],[],[],[]⟩ by unfold board;rw [ite_eq_right (by omega)]]",
                "    simp", "theorem good : Good board := ⟨start,safe⟩", "#print axioms good",
                "end Half.Data"])
    return "\n".join(out)+"\n"
