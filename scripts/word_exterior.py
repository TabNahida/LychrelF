"""Raw cut graphs for several growing blocks. Verify against temporal sum matching."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from itertools import product
import json
from math import lcm
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.paired import (  # noqa: E402
    carry_word, exterior_steps, modes, neutral, schedules, segment,
)
from scripts.decimal_ends import canonical  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.verify_temporal_center import cyclic_edges  # noqa: E402

REPORT = ROOT / "results/word_exterior.json"
LIMITS = {3: 29, 4: 5, 5: 21, 6: 11, 7: 21, 8: 7, 9: 11, 11: 5,
          12: 13, 13: 9, 14: 15, 15: 21, 16: 9}


def eligible(width):
    """One block, or two outside blocks whose widths sum to at most width."""
    widths = {width} | {lcm(i, j) for i in range(1, width) for j in range(1, width+1-i)}
    return {i for n in widths for i in range(1, n+1) if n % i == 0}


def least(path):
    return min(path[i:]+path[:i] for i in range(len(path)))


def parse(data, p):
    tag, v, e, n = next(data).split()
    check(tag == "G", "graph header")
    cycles = set()
    for _ in range(int(n)):
        r, *fields = map(int, next(data).split())
        check(r > 0 and len(fields) == 2*p*r, "closed walk")
        it = iter(fields)
        cycles.add(least(tuple(tuple((next(it), next(it)) for _ in range(p)) for _ in range(r))))
    check(len(cycles) == int(n), "duplicate walk")
    return int(v), int(e), cycles


def native(folder, cases):
    request = "".join(f"{b} {s} {c} {g} 0\n" for b, s, c, g in cases)
    rows = subprocess.check_output([folder/"word_exterior"], input=request, text=True).splitlines()
    it = iter(rows)
    tables = [parse(it, len(s)) for b, s, c, g in cases]
    check(next(it, None) is None, "extra result")
    return tables


def graph(b, s, c="-"):
    """Meet in the time direction on four segments, with no quotient of states."""
    root = () if c == "-" else neutral(b, s, c)
    ids = {root: 0}
    states, adj = [root], []
    for u in states:
        row = []
        for w in exterior_steps(b, s, u):
            v = ids.get(w)
            if v is None:
                v = len(states)
                ids[w] = v
                states.append(w)
            row.append(v)
        adj.append(row)
    return states, adj


def audit(states, adj, width):
    """Remove vertices of indegree zero, take SCCs, then test all short closed walks."""
    incoming = [0]*len(states)
    for row in adj:
        for v in row:
            incoming[v] += 1
    queue = [i for i, n in enumerate(incoming) if n == 0]
    for u in queue:
        for v in adj[u]:
            incoming[v] -= 1
            if not incoming[v]:
                queue.append(v)
    left = [i for i, n in enumerate(incoming) if n]
    index = {v: i for i, v in enumerate(left)}
    reduced = [[index[v] for v in adj[u]] for u in left]
    edges = defaultdict(list)
    for i, j in cyclic_edges(reduced):
        edges[left[i]].append(left[j])
    possible = eligible(width)
    cap = max(possible)
    walks = set()

    def explore(path):
        for v in edges[path[-1]]:
            if v < path[0]:
                continue
            r = len(path)
            if v == path[0] and r in possible and all(
                    r % d or path[:d]*(r//d) != path for d in range(1, r)):
                walks.add(least(tuple(states[j] for j in path)))
            if r < cap:
                explore(path+(v,))

    for i in edges:
        check(len(edges[i]) == len(set(edges[i])), "ambiguous cyclic edge")
        explore((i,))
    return len(states), sum(map(len, adj)), walks


def verified(case, primary):
    b, s, c, width = case
    states, adj = graph(b, s, c)
    check(audit(states, adj, width) == primary, f"graph mismatch {case}")
    # Clear the bounded temporal cache between exceptionally large jobs.
    if len(states) > 400000:
        segment.cache_clear()


def tasks(b, limit):
    for p in range(3, limit+1):
        for g in range(1, (2*p//3 if b < 5 else p//2)+1):
            if b.bit_length()*g < p:
                continue
            for bits in schedules(b, p, g):
                if b in (5, 7) and bits == "01"*g:
                    continue  # all-period exclusion in alternating-strips.md
                yield b, modes(bits), "-", g


def exterior(folder, b, limit):
    cases = list(tasks(b, limit))
    schedules_checked(folder, b, limit, cases)
    tables = native(folder, cases)
    stationary, moving = set(), set()
    totals = {}
    for job, main in zip(cases, tables, strict=True):
        _, s, _, growth = job
        verified(job, main)
        bits = s.replace("O", "0").replace("H", "1")
        p = len(s)
        stats = totals.setdefault(p, dict(period=p, schedules=0, vertices=0, edges=0))
        stats["schedules"] += 1
        stats["vertices"] += main[0]
        stats["edges"] += main[1]
        for path in main[2]:
            if len(path) > 1:
                check(b == 9 and bits == "0001100011" and len(path) == 4, "new moving cycle")
                moving.add(path)
            else:
                c = carry_word(b, s, path[0])
                check(c is not None, f"nonneutral stationary cut {job}")
                stationary.add(canonical(bits, c))
    segment.cache_clear()
    return dict(base=b, through=limit, totals=list(totals.values()),
                alternating_handled_separately=b in (5, 7),
                stationary=sorted(stationary), moving=sorted(moving))


def schedules_checked(folder, b, limit, cases):
    raw = subprocess.check_output([folder/"word_exterior", "--schedules", str(b), str(limit)],
                                  text=True).splitlines()
    expected = [modes(bits) for bits in raw
                if not (b in (5, 7) and bits == "01"*bits.count("1"))]
    check(sorted(s for _, s, _, _ in cases) == sorted(expected), f"endpoint coverage in base {b}")
def seam_pattern(bits, j, spaced):
    which = set(range(0, 2*j, 2)) if spaced else set(range(j))
    out = list(modes(bits))
    for k, i in enumerate(i for i, ch in enumerate(bits) if ch == "1"):
        if k in which:
            out[i] = "L"
    check(out.count("L") == j, "invalid seam")
    return "".join(out)


def depth_profile(b, pattern, c, size, depth):
    """Unfold every path, with the sole exception of the root's own self-loop."""
    s = pattern.index("L")
    pattern, c = pattern[s:]+pattern[:s], c[s:]+c[:s]
    root = neutral(b, pattern, c)
    levels, loops = Counter(), 0
    stack = [(root, 0)]
    while stack:
        u, r = stack.pop()
        check(r <= depth, "unbounded seam")
        levels[r] += 1
        for v in exterior_steps(b, pattern, u):
            if v == root and r == 0:
                loops += 1
            else:
                stack.append((v, r+1))
    check(loops == 1 and sum(levels.values()) == size and max(levels) == depth,
          "independent seam tree")
    return [levels[i] for i in range(depth+1)]


def seams(folder, b, stationary):
    cases = [(bits, c, j) for bits, c in stationary
             for j in range(1, (bits.count("1")+1)//2)
             if not (b == 3 and j > 5 or b == 6 and len(bits) == 10)]
    request = "".join(f"{s} {c} {j}\n" for s, c, j in cases)
    output = subprocess.check_output([folder/"decimal_layers", str(b)], input=request, text=True)
    results = []
    for (bits, c, j), line in zip(cases, output.splitlines(), strict=True):
        s, k, size, depth = line.split()
        check((s, int(k)) == (bits, j), "layer key")
        pattern = seam_pattern(bits, j, b == 3)
        levels = depth_profile(b, pattern, c, int(size), int(depth))
        results.append(dict(schedule=bits, carries=c, slope=j, modes=pattern, levels=levels))
    segment.cache_clear()
    return results


def centers(folder, b, stationary):
    # The positive ternary witness is reachable in the opposite orientation.
    # The two center equations are related by digitwise complementation.
    cases = [(s, "11010"*4 if b == 3 and c == "00101"*4 else c, e)
             for s, c in stationary if s.count("1") % 2 == 0 for e in (0, 1)]
    request = "".join(f"C {b} {s} {c} {e} 0\n" for s, c, e in cases)
    data = subprocess.check_output([folder/"audit_paired_periods"], input=request, text=True)
    primary = subprocess.check_output([folder/"paired_periods"], input=request, text=True)
    rows = iter(primary.splitlines())
    results = []
    for (s, c, odd), line in zip(cases, data.splitlines(), strict=True):
        fields = line.split()
        check(fields[:5] == ["C", str(b), s, c, str(odd)], "center key")
        row = next(rows).split()
        check(row[:5] == fields[:5] and row[5] == "0" and row[9:] == fields[6:],
              "independent interior counts")
        levels = list(map(int, fields[6::2]))
        caps = {i: n for i, n in enumerate(map(int, fields[7::2])) if n}
        report = dict(schedule=s, carries=c, odd=odd, levels=levels, caps=caps)
        if caps:
            check(next(rows).startswith("O ") and next(rows).startswith("P "), "witness")
        else:
            check(row[6] == fields[5], "interior edges")
            report.update(vertices=sum(levels), edges=int(fields[5]))
        results.append(report)
    check(next(rows, None) is None, "extra center data")
    return results


def six(folder):
    """The one seam allowing multiple constant loops. Only three digits remain."""
    case = (6, "OL"+"OH"*4, "01"*5, 3)
    main, = native(folder, [case])
    verified(case, main)
    loops = []
    for w in main[2]:
        check(len(w) == 1, "nonconstant seam")
        c = carry_word(6, case[1], w[0])
        check(c is not None, "nonneutral seam")
        loops.append(c)
    return dict(pattern=case[1], carries=case[2], vertices=main[0], edges=main[1],
                possible_lengths=sorted(eligible(3)), loops=sorted(loops))


def triples(bits):
    """Ternary periodic digits spanning the gap of residual width three."""
    check(bits.count("1") == 15, "width")
    total = 0
    for s in sorted({bits[i:]+bits[:i] for i in range(len(bits))}):
        for start in range(3):
            for digits in product(range(3), repeat=3):
                if len(set(digits)) == 1:
                    continue
                a, u = start, digits
                for h in s:
                    sums = [u[i]+u[(a-1-i) % 3] for i in range(3)]
                    if all(q == 2 for q in sums):
                        break  # only constant outputs
                    successors = set()
                    for first in (0, 1):
                        carry, v = first, []
                        for q in sums:
                            carry, x = divmod(q+carry, 3)
                            v.append(x)
                        if carry == first:
                            successors.add(tuple(v))
                    check(len(successors) == 1, "interior carry")
                    u, = successors
                    a += int(h)
                else:
                    check(a % 3 == start and u != digits, "nonconstant period-three center")
                total += 1
    return total
def finish(row, detail):
    b = row["base"]
    row.update(detail)
    active = {len(c["schedule"]) for c in row["centers"] if c["caps"]}
    if row["moving"]:
        check(b == 9 and len(row["moving"]) == 2, "moving cycles")
        active.add(10)
    check(active == {3: {20}, 9: {10}}.get(b, set()), "attainable periods")
    row["attainable"] = sorted(active)
    return row


def verify(folder):
    rows = []
    for b, limit in LIMITS.items():
        row = exterior(folder, b, limit)
        stationary = row["stationary"]
        detail = dict(centers=centers(folder, b, stationary))
        if b == 6:
            detail["second_strip"] = six(folder)
        if b == 3:
            detail["triples"] = {s: triples(s) for s, c in stationary if s.count("1") == 15}
        detail["seams"] = seams(folder, b, stationary)
        rows.append(finish(row, detail))
        print("Base", b, "through", limit, "returns", row["attainable"], flush=True)
    return summary(rows)


def summary(rows):
    check({row["base"]: row["through"] for row in rows} == LIMITS, "missing base")
    return dict(scope="Any number of nonempty growing words with arbitrary finite separators",
                schedules=sum(x["schedules"] for row in rows for x in row["totals"]),
                vertices=sum(x["vertices"] for row in rows for x in row["totals"]),
                edges=sum(x["edges"] for row in rows for x in row["totals"]),
                tree_checks=sum(len(row["seams"]) for row in rows),
                tree_vertices=sum(sum(x["levels"]) for row in rows for x in row["seams"]),
                bases=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = verify(args.bin_dir)
    store(REPORT, data, args.write)
    print("Verified", data["vertices"], "raw cuts and", data["tree_checks"], "seam trees")


if __name__ == "__main__":
    main()
