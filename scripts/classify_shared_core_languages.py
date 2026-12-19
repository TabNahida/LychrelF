"""Complete core languages sharing x^ell/(1-x-x^(2*ell+3)).

The rational functions are discovered from coefficients, then certified by
exact polynomial identities at every state. Finite coefficient agreement
alone is never used to infer a generating function.
"""

from collections import Counter, deque
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.core_return_recurrence import initial_states, inward_edges, odd_center
from validate_core_return_automaton import direct_return


def build_graph(base):
    found = set(initial_states(base))
    queue = deque(sorted(found))
    graph = {}
    incoming = {s: [] for s in found}
    while queue:
        state = queue.popleft()
        edges = sorted(inward_edges(base, state))
        graph[state] = edges
        for target, _, _, _ in edges:
            incoming.setdefault(target, []).append(state)
            if target not in found:
                found.add(target)
                queue.append(target)
    accepting = {s for s, edges in graph.items()
                 if odd_center(base, s) or any(e[3] for e in edges)}
    useful = set(accepting)
    queue = deque(sorted(accepting))
    while queue:
        for source in incoming[queue.popleft()]:
            if source not in useful:
                useful.add(source)
                queue.append(source)
    return graph, useful


def add_polys(*polys):
    total = Counter()
    for poly in polys:
        for exponent, coefficient in poly.items():
            total[exponent] += coefficient
    return {e: c for e, c in total.items() if c}


def shift(poly, degree):
    return {e+degree: c for e, c in poly.items()}


def count_series(base, graph, useful, bound):
    counts = {s: [0]*(bound+1) for s in useful}
    for length in range(bound+1):
        for s in useful:
            counts[s][length] = int(length == 0 and odd_center(base, s))
            counts[s][length] += sum(int(length == 1 and e[3]) for e in graph[s])
            if length >= 2:
                counts[s][length] += sum(counts[e[0]][length-2] for e in graph[s] if e[0] in useful)
    total = [0]+[sum(counts[s][w-1] for s in initial_states(base) if s in useful)
                 for w in range(1, bound+1)]
    return counts, total


def words_at_width(base, graph, useful, width):
    @lru_cache(None)
    def inner(s, length):
        if length < 0:
            return ()
        words = [()] if length == 0 and odd_center(base, s) else []
        for target, low, high, even in graph[s]:
            if length == 1 and even:
                words.append((high,))
            if length >= 2 and target in useful:
                words.extend((high,)+w+(low,) for w in inner(target, length-2))
        assert len(words) == len(set(words))
        return tuple(words)
    words = [w+(s[0],) for s in sorted(initial_states(base)&useful) for w in inner(s, width-1)]
    assert len(words) == len(set(words))
    for word in words:
        value = 0
        for digit in word:
            value = value*base+digit
        assert direct_return(value, base, width)
    return sorted(words)


def analyze(base, certify_formula):
    graph, useful = build_graph(base)
    bound = 4*len(useful)+10
    counts, totals = count_series(base, graph, useful, bound)
    ell = next(w for w, count in enumerate(totals) if count)
    gap = 2*ell+3
    denominator = {0: 1, 1: -1, gap: -1}
    numerators = {s: {n: counts[s][n]-(counts[s][n-1] if n else 0)
                           -(counts[s][n-gap] if n >= gap else 0)
                      for n in range(bound+1)} for s in useful}
    numerators = {s: {n: c for n, c in row.items() if c} for s, row in numerators.items()}
    checks = 0
    if certify_formula:
        for s in useful:
            terms = [denominator] if odd_center(base, s) else []
            for edge in graph[s]:
                if edge[3]:
                    terms.append(shift(denominator, 1))
                if edge[0] in useful:
                    terms.append(shift(numerators[edge[0]], 2))
            assert numerators[s] == add_polys(*terms), (base, s)
            checks += 1
        assert add_polys(*(shift(numerators[s], 1) for s in initial_states(base)&useful)) == {ell: 1}
    expected = [0]*(bound+1)
    for width in range(1, bound+1):
        expected[width] = int(width == ell)+expected[width-1]+(expected[width-gap] if width >= gap else 0)
    mismatch = next((w for w in range(bound+1) if totals[w] != expected[w]), None)
    assert (mismatch is None) == certify_formula
    example_width = ell+gap if certify_formula else mismatch
    examples = words_at_width(base, graph, useful, example_width)
    assert len(examples) == totals[example_width]
    states = sorted(graph)
    index = {s: i for i, s in enumerate(states)}
    return {
        "base": base, "complete_reachable_graph": True,
        "reachable_states": len(graph), "reachable_edges": sum(map(len, graph.values())),
        "useful_states": len(useful),
        "useful_edges": sum(e[0] in useful for s in useful for e in graph[s]),
        "minimum_core_width": ell, "gap": gap,
        "initial_states": [index[s] for s in sorted(initial_states(base))],
        "states": [{"state": s, "odd": odd_center(base, s), "useful": s in useful,
                    "edges": [[index[t], low, high, even] for t, low, high, even in graph[s]],
                    "inner_numerator": numerators[s] if certify_formula and s in useful else None}
                   for s in states],
        "formula_certified": certify_formula,
        "common_denominator": denominator if certify_formula else None,
        "core_numerator": {ell: 1} if certify_formula else None,
        "state_polynomial_identities": checks,
        "coefficient_discovery_bound": bound,
        "width_counts": totals[:max(101, example_width+1)],
        "first_failure_of_proposed_shared_formula": mismatch,
        "literal_word_examples": {"width": example_width, "words": examples,
                                  "all_original_core_equations_checked": True},
    }


def main():
    rows = [analyze(base, base in (26, 1010, 1106)) for base in (26, 50, 1010, 1106, 1286)]
    report = {
        "status": "complete_selected_core_languages_and_shared_rational_counts_certified",
        "proof_document": "docs/shared-core-language.md",
        "sources_sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                           for path in (Path(__file__), ROOT/"lychrelf/core_return_recurrence.py")},
        "rows": rows,
        "scope": "Complete exact two-core-map core languages in the five recorded bases, with formula certificates in three.",
        "limitations": ["The shared denominator is not universal across all accepting bases.",
                        "Distinct cores are not asserted to have disjoint ordinary numerical trajectories."],
    }
    path = ROOT/"results/shared_core_languages.json.gz"
    with path.open("wb") as stream:
        with gzip.GzipFile(filename="", fileobj=stream, mode="wb", mtime=0) as compressed:
            compressed.write((json.dumps(report, separators=(",", ":"))+"\n").encode())
    print(json.dumps([{k: r[k] for k in ("base", "reachable_states", "useful_states", "useful_edges",
                                       "minimum_core_width", "formula_certified",
                                       "first_failure_of_proposed_shared_formula")}
                      for r in rows]))


if __name__ == "__main__":
    main()
