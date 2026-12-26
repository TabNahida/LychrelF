#!/usr/bin/env python3
"""Audit all-winding invariants directly from carry bits and raw digit choices."""
import argparse
from collections import defaultdict
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402

REPORT = ROOT / "results/temporal_center.json"
CASES = (
    (5, "00011100110010011", "11010101101010010"),
    (7, "001001", "100100"),
    (7, "001001"*3, "100110110100110110"),
    (10, "00001110001", "00111010011"),
    (10, "0001"*6, "010100101011"*2),
    (14, "0101", "0101"),
    (14, "0010100101", "0001011101"),
)
# Ordinary and overflow entries in radial order along the exterior cycle.
STRIPS = {
    5: ((-1, 0, 2, 1), (-1, 1, 3, 0), (-1, 1, 2, 0), (-1, 1, 4, 0),
        (0, 1, 1, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 0, -1, 1)),
    7: ((-1, 0, 4, 1), (-1, 1, 3, 0), (-1, 1, 6, 0),
        (0, 1, 1, 0), (0, 0, 2, 1), (0, 0, -1, 1)),
    13: ((-1, 0, 10, 1), (0, 1, 4, 0), (0, 0, 2, 1), (0, 0, 5, 1), (0, 0, -1, 1)),
}


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def groups(b, bits, carries, parity):
    check(b >= 2 and len(bits) == len(carries) and set(bits+carries) <= {"0", "1"}
          and parity in (0, 1) and bits.count("1") > 0 and bits.count("1") % 2 == 0,
          "invalid schedule")
    # Use 0 and 1 for the two constant-width modes, 2 for H and 3 for L.
    steps = []
    for bit, c in zip(map(int, bits), map(int, carries), strict=True):
        mode = 2*bit+parity
        steps.append((mode, ((b if mode == 2 else 1)*c-1, 1-(b if mode == 3 else 1)*(1-c))))
        parity ^= bit
    anchor = next(i for i, (m, _) in enumerate(steps) if m == 3)
    order, neutral = [], []
    for m, pair in steps[anchor:]+steps[:anchor]:
        if m == 3:
            order.append([])
            neutral.append([])
        order[-1].append(m)
        neutral[-1].append(pair)
    return tuple(map(tuple, order)), tuple((i, tuple(v)) for i, v in enumerate(neutral))


def moves(b, modes, word):
    """Enumerate all next pairs from ordinary carry bits, with no packed keys."""
    check(len(word) == len(modes) and all(
        -1 <= a < (b if mode == 2 else 1) and (1-b if mode == 3 else 0) <= d <= 1
        for mode, (a, d) in zip(modes, word)), "bad group label")
    a, d = word[0]
    demands = [q for q in range(2*b-1) if q+d in (0, b)
               and any(0 <= q+b*a+h < b for h in (0, 1))]
    check(len(demands) == 1, "low shift has no unique demand")
    q0, = demands
    caps = []
    for z in range(b):
        if 2*z+b*a+d:
            continue
        digit = 0
        for mode, (u, v) in zip(modes[1:], word[1:]):
            if mode == 0:
                if u+v:
                    break
            elif mode == 2:
                digit = u+v
            else:
                digit = 2*digit+v+b*u
            if not 0 <= digit < b:
                break
        else:
            check(2*z == q0, "center sum mismatch")
            caps.append(2*digit)
    cap = caps[0] if caps else None
    partial = [(q0, ())]
    for mode, (u, v) in zip(modes, word):
        deeper = []
        for q, label in partial:
            carry, low = divmod(q+v, b)
            for bit in (0, 1):
                if mode == 2:
                    high, new = u+bit, q-b*bit
                else:
                    high, new = q+b*u+bit, -bit
                if not 0 <= high < b or not -1 <= new < b:
                    continue
                if mode == 3:
                    check(low == 0, "invalid low shift")
                    for x in range(b):
                        deeper.append((high+x, label+((new, carry-x),)))
                else:
                    deeper.append((high+low, label+((new, carry),)))
        partial = deeper
    by_sum = defaultdict(set)
    for s, key in partial:
        by_sum[s].add(key)
    ready = set(by_sum)
    if cap is not None:
        ready.add(cap)
    return q0, cap, dict(by_sum), ready


def cyclic_edges(graph):
    """Kosaraju passes, including singleton components with a loop."""
    back = [[] for _ in graph]
    for i, row in enumerate(graph):
        for j in row:
            back[j].append(i)
    seen, finish = bytearray(len(graph)), []
    for root in range(len(graph)):
        if seen[root]:
            continue
        stack = [root]
        while stack:
            i = stack.pop()
            if i < 0:
                finish.append(~i)
            elif not seen[i]:
                seen[i] = 1
                stack.append(~i)
                stack.extend(graph[i])
    comp = [-1]*len(graph)
    for root in reversed(finish):
        if comp[root] != -1:
            continue
        comp[root] = root
        stack = [root]
        while stack:
            for i in back[stack.pop()]:
                if comp[i] == -1:
                    comp[i] = root
                    stack.append(i)
    for i, row in enumerate(graph):
        for j in row:
            if comp[i] == comp[j]:
                yield i, j


def exterior(b, state):
    """All temporal edges across O followed by H at one exterior depth."""
    a, d, z, c = state or (0, 0, 0, 0)
    first = int(state is None)
    edges = []
    for q in range(first, 2*b-1):
        low_carry, low = divmod(q+d, b)
        for h in (0, 1):
            high = q+b*a+h
            if not first <= high < b:
                continue
            s = low+high
            carry, x = divmod(s+c, b)
            for k in (0, 1):
                y, deferred = z+k, s-b*k
                if first <= y < b and -1 <= deferred < b:
                    edges.append((q, x+y, (-h, low_carry, deferred, carry), (high, low, y, x)))
    return edges


def strip_roots(b):
    ring = STRIPS[b]
    check(any(q == t and u == ring[0] for q, t, u, _ in exterior(b, None)), "unreachable strip")
    labels, digits = [], []
    for state, target in zip(ring, ring[1:]+ring[:1]):
        row, = [row for q, t, u, row in exterior(b, state) if q == t and u == target]
        digits.append(row)
        _, _, y, x = row
        first = (state[2]-y, state[3]-x)
        labels.append((0, (first, target[:2], target[2:], target[:2])))
    return tuple(labels), digits


def seven_exterior():
    """Every cyclic continuation at any winding is constant in time."""
    states = [None]
    graph, log = [], []
    for state in states:
        candidates = exterior(7, state)
        sums = [[] for _ in range(13)]
        for i, j, _, _ in candidates:
            sums[i].append(j)
        edges = set(cyclic_edges(sums))
        row, record = [], []
        for i, j in sorted(edges):
            check(i == j, "nonconstant temporal walk")
            label, = [key for q, t, key, _ in candidates if (q, t) == (i, j)]
            if label not in states:
                states.append(label)
            row.append(states.index(label))
            record.append([i, row[-1]])
        graph.append(row)
        log.append(dict(cut=state, sum_and_destination=record))
    ring = STRIPS[7]
    check({(states[i], states[j]) for i, j in cyclic_edges(graph)}
          == set(zip(ring, ring[1:]+ring[:1])), "unexpected radial cycle")
    return log


def read_graph(data):
    lines = iter(data.splitlines())
    tag, d, n, e = next(lines).split()
    check(tag == "G" and int(n) > 0, "bad header")
    vertices, graph = [], []
    for _ in range(int(n)):
        label, adj = next(lines).split("/")
        phase, *row = map(int, label.split())
        vertices.append((phase, tuple(zip(row[::2], row[1::2], strict=True))))
        edges = tuple(map(int, adj.split()))
        check(edges and len(edges) == len(set(edges)) and min(edges) >= 0 and max(edges) < int(n),
              "adjacency")
        graph.append(edges)
    check(sum(map(len, graph)) == int(e), "edge count")
    project = {}
    for line in lines:
        if line == "END":
            check(next(lines, None) is None, "trailing output")
            return int(d), vertices, graph, project
        i, j = map(int, line.split())
        check(0 <= i < int(n) and 0 <= j < int(n), "map index")
        key = i, vertices[j]
        check(key not in project and vertices[i][0] == vertices[j][0], "map does not preserve phase")
        project[key] = j
    raise ValueError("incomplete graph")


def verify(case, data):
    b, bits, carries, parity = case
    strip = carries == "strip"
    if strip:
        order, _ = groups(b, "0101", "0000", 0)
        roots, digits = strip_roots(b)
    else:
        order, roots = groups(*case)
    depth, vertices, graph, project = read_graph(data)
    check(all(0 <= i < len(order) for i, _ in vertices), "group index")
    check(all((vertices[i][0]+1) % len(order) == vertices[j][0]
              for i, row in enumerate(graph) for j in row), "temporal order")

    @cache
    def summary(label):
        return moves(b, order[label[0]], label[1])

    # The product with the input ring allows a walk of any positive winding.
    product = [(i, t) for i, v in enumerate(vertices) for t, root in enumerate(roots) if v == root]
    index = {pair: i for i, pair in enumerate(product)}
    seed_edges = [[index[key] for j in graph[i] if (key := (j, (t+1) % len(roots))) in index]
                  for i, t in product]
    check(next(cyclic_edges(seed_edges), None) is not None, "no initial walk")
    summaries = list(map(summary, vertices))
    end = [tuple(j for j in row if summaries[i][1] == summaries[j][0])
           for i, row in enumerate(graph)]
    check(next(cyclic_edges(end), None) is None, "terminal cycle")

    # A child is (source vertex, new label). Build it anew even if it has
    # no image in the proposed certificate. Every child on a closed walk
    # must be covered, and every edge on that walk must be preserved.
    raw, options, followers = [], [], []
    for i, row in enumerate(graph):
        phase = vertices[i][0]
        allowed = defaultdict(list)
        for j in row:
            for word in summaries[i][2].get(summaries[j][0], ()):
                label = phase, word
                if summary(label)[3]:
                    allowed[label].append(j)
        options.append(range(len(raw), len(raw)+len(allowed)))
        for label, succ in allowed.items():
            raw.append((i, label))
            followers.append(succ)
    needed = [summary(label)[0] for _, label in raw]
    expanded = []
    for (_, label), follow in zip(raw, followers, strict=True):
        viable = summary(label)[3]
        expanded.append([h for j in follow for h in options[j] if needed[h] in viable])
    covered, kept = set(), 0
    for i, j in cyclic_edges(expanded):
        check(raw[i] in project and raw[j] in project, "uncovered child")
        check(project[raw[j]] in graph[project[raw[i]]], "uncovered edge")
        covered.add(raw[i])
        kept += 1
    check(covered == project.keys(), "extraneous child")
    summary.cache_clear()
    identity = (dict(base=b, overflow="01", exterior_cycle=STRIPS[b], output_digits=digits)
                if strip else dict(base=b, overflow=bits, carries=carries, parity=parity))
    return dict(**identity, discovery_depth=depth,
                vertices=len(graph), edges=sum(map(len, graph)), terminal_edges=sum(map(len, end)),
                expanded_vertices=len(raw), expanded_edges=sum(map(len, expanded)),
                cyclic_vertices=len(covered), cyclic_edges=kept,
                graph_sha256=sha256(data.encode()).hexdigest())


def reproduce(bin_dir=None, keep=None, read=None):
    if keep is not None:
        keep.mkdir(exist_ok=True, parents=True)
    rows = []

    def audit(binary):
        cases = [(*params, parity) for params in CASES for parity in range(2)]
        for case in cases + [(b, "0101", "strip", 0) for b in STRIPS]:
            line = " ".join(map(str, case))
            name = line.replace(" ", "-")+".graph"
            if read is None:
                request = line+"\n"
                if case[2] == "strip":
                    roots, _ = strip_roots(case[0])
                    request += str(len(roots))+"\n"
                    for _, group in roots:
                        request += " ".join(str(v) for pair in group for v in pair)+"\n"
                data = subprocess.check_output([binary], text=True, input=request)
            else:
                data = (read/name).read_text()
            result = verify(case, data)
            if keep is not None:
                (keep/name).write_text(data)
            print(line, "verified", result["vertices"], result["edges"], flush=True)
            rows.append(result)

    if read is not None:
        audit(None)
    else:
        with executable("temporal_center", bin_dir=bin_dir) as binary:
            audit(binary)
    return dict(scope="No center at any finite radius or positive joint winding", cases=rows,
                base_seven_alternating_exterior=seven_exterior(),
                sources={p.name: sha256(p.read_bytes()).hexdigest() for p in
                         (Path(__file__), ROOT/"scripts/temporal_center.cpp",
                          ROOT/"scripts/paired_graph.hpp")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--keep", type=Path, help="save raw graph certificates")
    source.add_argument("--read", type=Path, help="check saved graphs without a C++ compiler")
    args = parser.parse_args()
    result = json.dumps(reproduce(args.bin_dir, args.keep, args.read), indent=2, sort_keys=True)+"\n"
    if args.write:
        REPORT.write_text(result)
    else:
        check(result == REPORT.read_text(), "saved temporal report differs")
    print("Verified all temporal invariants")
