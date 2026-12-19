#!/usr/bin/env python3
"""Check the base-197 grammar locally, then optionally compare raw languages."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def check(test, message):
    if not test:
        raise ValueError(message)


def expand(data):
    graph = defaultdict(dict)
    classes = data["classes"]
    ends = {int(k): v for k, v in data["terminal_digits"].items()}
    groups = data["counting_graph"]
    for source, arcs in data["arcs"].items():
        u = int(source)
        row = groups[classes[source]]
        check(row["accept"] == (u in ends), "acceptance class")
        check(row["transitions"] == sorted([len(path), classes[str(v)]] for v, path in arcs),
              "counting quotient")
        for index, (dest, path) in enumerate(arcs):
            v = u
            for j, label in enumerate(path):
                check(len(label) == 12 and all(type(x) is int and 0 <= x < 197 for x in label),
                      "digit range")
                w = dest if j+1 == len(path) else (u, index, j)
                check(tuple(label) not in graph[v], "duplicate label")
                graph[v][tuple(label)] = w
                v = w
        if u in ends:
            check(len(arcs) == 1 and arcs[0][0] == u and len(arcs[0][1]) == 1, "padding")
    for row in graph.values():
        check(len({(a[0], a[6]) for a in row}) == len(row), "phase-zero ambiguity")
    return graph, ends


def check_columns(graph, ends):
    # Recover a unique cut after every label. On overflow, the high digit
    # comes from the preceding layer. Its carry is chosen by this label.
    cuts = {0: None}
    queue = [0]
    for u in queue:
        state = cuts[u]
        for a, v in graph[u].items():
            result = []
            for i in range(6):
                j = (i+1)%6
                q = a[i]+a[i+6]
                c, h = state[i] if state else (0, i%2)
                C, x = divmod(q+c, 197)
                check(x == a[j], "low equation")
                if not state:
                    check(a[6+i] and a[6+i] != a[i], "positive unequal endpoints")
                if i%2:
                    if state:
                        h = a[j+6]-h
                        check(h in (0, 1), "buffer carry")
                    else:
                        check(a[j+6] == 1, "inserted one")
                    z = q-197*h
                    check(-1 <= z < 197, "buffer offset")
                    result.append((C, z))
                else:
                    H = a[j+6]+197*h-q
                    check(H in (0, 1), "high equation")
                    result.append((C, H))
            if v not in cuts:
                queue.append(v)
                cuts[v] = result
            check(cuts[v] == result, "inconsistent cut")
    check(len(cuts) == len(graph), "unreachable vertex")
    for v, d in ends.items():
        bulk = []
        for i, (c, h) in enumerate(cuts[v]):
            bulk.append(d)
            C, r = divmod(2*d+c, 197)
            check(C == c and h == (r-c if i%2 else c), "bulk interface")
            d = r
        check(d == ends[v] and tuple(bulk*2) in graph[v], "bulk cycle")


def words(path, digit, k):
    for i in range(6):
        yield [a[i+6] for a in path]+[digit]*(k+i//2)+[a[i] for a in reversed(path)]
        digit = 2*digit % 196


def value(digits):
    result = 0
    for x in digits:
        result = result*197+x
    return result


def examples(graph, ends):
    queue = [0]
    parents = {0: None}
    rows = []
    for u in queue:
        if u in ends:
            v, path = u, []
            while v:
                v, label = parents[v]
                path.append(label)
            path.reverse()
            for k in (0, 1):
                terms = list(words(path, ends[u], k))
                terms.append(next(words(path, ends[u], k+3)))
                for a, b in zip(terms, terms[1:]):
                    check(value(a)+value(reversed(a)) == value(b), "integer identity")
            seed = next(words(path, ends[u], 0))
            rows.append(dict(bulk=ends[u], width=len(path), digits=seed, integer=value(seed)))
        for label, v in graph[u].items():
            if v not in parents:
                parents[v] = u, label
                queue.append(v)
    return sorted(rows, key=lambda r: r["bulk"])


def verify_series(groups):
    # Truncate at degree sum(max arc length in each row) + deg(claim).
    # Cramer's rule bounds the cross-multiplied polynomial by this sum.
    numerator = {109+i: 3*s for i, s in [(80,1),(89,1),(123,1),(217,-1),(223,-1),(328,1)]}
    factor = {0:1, 107:-1, 128:-1, 143:-1, 150:-1, 250:1, 271:1, 355:-1}
    denominator = defaultdict(int)
    for i, c in factor.items():
        denominator[i] += c
        denominator[i+100] -= c
    limit = sum(max(w for w, _ in row["transitions"]) for row in groups)+max(denominator)
    counts = [[int(row["accept"])] for row in groups]
    for n in range(1, limit+1):
        for arr, row in zip(counts, groups):
            arr.append(0 if row["accept"] else sum(counts[j][n-w]
                       for w, j in row["transitions"] if w <= n))
    for n in range(limit+1):
        check(sum(c*counts[0][n-i] for i, c in denominator.items() if i <= n)
              == numerator.get(n, 0), "count series")
    return limit


def raw_audit(graph, ends):
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "raw"
        subprocess.run(["g++", "-O3", "-std=c++20", "-Wall", "-Wextra",
                        ROOT / "scripts/base197_raw_graph.cpp", "-o", exe], check=True)
        lines = subprocess.check_output([exe], text=True).splitlines()
    summary, raw_ends = {}, {}
    raw = defaultdict(lambda: defaultdict(set))
    for line in lines:
        kind, *args = line.split()
        if kind == "graph":
            pattern, size, edges = args
            summary[pattern] = dict(vertices=int(size), edges=int(edges))
        elif kind == "live":
            summary[pattern]["live"] = int(args[0])
        else:
            check(pattern == "010101", "unexpected successful pattern")
            a, b, *label = map(int, args)
            if kind == "end":
                raw_ends[a] = b
            else:
                check(kind == "edge", "raw format")
                raw[a][tuple(label)].add(b)
    check(len(summary) == 9, "raw schedule count")
    queue = [(0, frozenset([0]))]
    seen = set(queue)
    for u, subset in queue:
        check(({ends[u]} if u in ends else set()) ==
              {raw_ends[w] for w in subset if w in raw_ends}, "acceptance")
        dest = defaultdict(set)
        for w in subset:
            for label, targets in raw[w].items():
                dest[label].update(targets)
        check(dest.keys() == graph[u].keys(), "different useful labels")
        for label, v in graph[u].items():
            pair = v, frozenset(dest[label])
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    return dict(graphs=summary, subset_pairs=len(seen))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--audit", action="store_true")
    data = json.loads((ROOT / "results/base197_one_run.json").read_text())
    graph, ends = expand(data)
    check_columns(graph, ends)
    limit = verify_series(data["counting_graph"])
    seeds = examples(graph, ends)
    print(len(graph), "vertices,", len(seeds), "seeds, series verified through", limit)
    if parser.parse_args().audit:
        report = dict(**raw_audit(graph, ends), series_degree_bound=limit, seeds=seeds)
        (ROOT / "results/base197_one_run_audit.json").write_text(json.dumps(report, indent=2)+"\n")
        print(report["subset_pairs"], "equivalent subset pairs")
