#!/usr/bin/env python3
"""Standalone integer proof, plus optional uncompressed language comparison."""
import argparse
from collections import defaultdict
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "results/base13_one_run.json"
ALPHABET = "0123456789ABC"
ROUTES = {"AX": ("ROA", "BCDA", "BX"), "AY": ("ROA", "BCDA", "BCDY"),
          "CX": ("ROC", "DABC", "DABX"), "CY": ("ROC", "DABC", "DY")}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def phases(data, name, loops, k):
    start, repeat, end = ROUTES[name]
    path = start + repeat*loops + end
    edges = [data["arcs"][a+b] for a, b in zip(path, path[1:])]
    digit = 8 if name[1] == "X" else 4
    for i, bit in enumerate("0010000101"):
        left = "".join(edge[i][0] for edge in edges)
        right = "".join(edge[i][1] for edge in reversed(edges))
        yield left + str(digit)*k + right
        digit = 12 - digit
        k += int(bit)


def integer_proof(data):
    """For each identity the degrees in 13**(86*loops), 13**k are at most 2,1."""
    arcs = data["arcs"]
    lengths = dict(RO=5, OA=5, OC=27, AB=29, BC=16, CD=27, DA=14, BX=16, DY=16,
                   XX=1, YY=1)
    require(set(arcs) == set(lengths), "grammar")
    for key, labels in arcs.items():
        require(len(labels) == 10, key)
        for pair in labels:
            require(len(pair) == 2 and all(len(w) == lengths[key] and
                    set(w) <= set(ALPHABET) for w in pair), (key, pair))
    for key, d in (("XX", 8), ("YY", 4)):
        require(arcs[key] == [[str(d if i%2 == 0 else 12-d)]*2 for i in range(10)], key)
    require(data["routes"] == {k: list(v) for k, v in ROUTES.items()}, "routes")
    mismatches = []
    for left, right in arcs["RO"]:
        require(left[0] != "0", "leading zero")
        mismatch = next(i for i in range(5) if left[i] != right[-1-i])
        mismatches.append(mismatch)
    for name in ROUTES:
        for loops, k in product(range(3), range(2)):
            words = list(phases(data, name, loops, k))
            if loops == k == 0:
                require(words[0] == data["seeds"][name], "seed")
            words.append(next(phases(data, name, loops, k+3)))
            for i, (x, y) in enumerate(zip(words, words[1:])):
                require(int(x, 13)+int(x[::-1], 13) == int(y, 13), (name, loops, k, i))
    return mismatches


def raw_language(pattern):
    """Use the older two-carry algorithm without any deferred digits."""
    sys.path.insert(0, str(ROOT))
    from lychrelf.one_run_periods import boundary_edges
    n = len(pattern)
    initial = (0,)*n + pattern + (1,)*3
    q = [None]
    ids, parents = {}, defaultdict(list)
    for source, state in enumerate(q):
        for edge in boundary_edges(13, pattern, state or initial, first_layer=state is None):
            target = edge["target_state"]
            if target not in ids:
                ids[target] = len(q)
                q.append(target)
            parents[ids[target]].append(source)
    ends = {}
    for d in (4, 8):
        digits = (d, 12-d)*(n//2)
        carries = tuple(int(x == 8) for x in digits)
        terminal = carries*2 + tuple(digits[i] for i in range(n) if pattern[i-1])
        if terminal in ids:
            ends[ids[terminal]] = d
    live = set(ends)
    queue = list(ends)
    for v in queue:
        for u in parents[v]:
            if u not in live:
                live.add(u)
                queue.append(u)
    graph = defaultdict(lambda: defaultdict(set))
    for u in live:
        for edge in boundary_edges(13, pattern, q[u] or initial, first_layer=u == 0):
            v = ids[edge["target_state"]]
            if v in live:
                graph[u][edge["low_digits"], edge["high_digits"]].add(v)
    return graph, ends, len(q), sum(map(len, parents.values())), len(live)


def expand(arcs):
    graph = defaultdict(lambda: defaultdict(set))
    for key, labels in arcs.items():
        u, dest = key
        for i in range(len(labels[0][0])):
            v = dest if i+1 == len(labels[0][0]) else (key, i)
            low = tuple(int(right[-1-i], 13) for left, right in labels)
            high = tuple(int(left[i], 13) for left, right in labels)
            graph[u][low, high].add(v)
            u = v
    return graph


def moves(graph, vertices):
    result = defaultdict(set)
    for u in vertices:
        for label, targets in graph[u].items():
            result[label].update(targets)
    return {k: frozenset(v) for k, v in result.items()}


def compare_languages(graph, ends, arcs):
    """Exact equivalence on finite paths, including repeated cycles."""
    other = expand(arcs)
    accepting = {"X": 8, "Y": 4}
    pairs = [(frozenset([0]), frozenset(["R"]))]
    seen = set(pairs)
    for left, right in pairs:
        require({ends[u] for u in left if u in ends} ==
                {accepting[v] for v in right if v in accepting}, "terminal")
        a, b = moves(graph, left), moves(other, right)
        require(a.keys() == b.keys(), "radial labels")
        for lab in a:
            pair = a[lab], b[lab]
            if pair not in seen:
                pairs.append(pair)
                seen.add(pair)
    return len(seen)


def audit(data):
    rows = []
    for p in (6, 8, 10):
        for bits in product(range(2), repeat=p):
            if sum(bits) != 3 or any(bits[::-1] < (bits[i:]+bits[:i])[::-1]
                                     for i in range(p)):
                continue
            pattern = "".join(map(str, bits))
            graph, ends, size, count, live = raw_language(bits)
            require(bool(ends) == (pattern == "0010000101"), pattern)
            checked = compare_languages(graph, ends, data["arcs"]) if ends else 0
            rows.append(dict(pattern=pattern, raw_vertices=size, raw_edges=count,
                             raw_useful_vertices=live, subset_pairs=checked))
    require(len(rows) == 23, "pattern count")
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit", action="store_true", help="also prove language completeness")
    data = json.loads(DATA.read_text())
    print("240 interpolation checks, mismatch depths", integer_proof(data), flush=True)
    if parser.parse_args().audit:
        rows = audit(data)
        (ROOT / "results/base13_one_run_audit.json").write_text(json.dumps(rows, indent=2)+"\n")
        print([r for r in rows if r["subset_pairs"]])
