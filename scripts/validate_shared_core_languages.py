"""Independently verify complete core graphs and rational-function certificates.

Reconstructs each edge by enumerating all 256 next-carry assignments.
The generator's recurrence and polynomial routines are not imported.
"""

from collections import Counter, deque
import gzip
from hashlib import sha256
import json
from math import comb
from pathlib import Path

from validate_core_return_automaton import (
    direct_return, independent_edges, initial_states, odd_center,
)

ROOT = Path(__file__).resolve().parents[1]


def polynomial(raw):
    return {int(k): v for k, v in raw.items() if v}


def add_scaled(target, source, shift=0, factor=1):
    for degree, coefficient in source.items():
        target[degree + shift] += factor * coefficient


def check_row(row):
    base = row["base"]
    states = [tuple(item["state"]) for item in row["states"]]
    assert len(set(states)) == len(states) == row["reachable_states"]
    index = {s: i for i, s in enumerate(states)}
    starts = {index[s] for s in initial_states(base)}
    assert starts == set(row["initial_states"])
    graph, reverse, odd = {}, [[] for _ in states], []
    for i, (state, item) in enumerate(zip(states, row["states"])):
        edges = {(index[t], lo, hi, even)
                 for t, lo, hi, even in independent_edges(base, state)}
        assert edges == set(map(tuple, item["edges"]))
        assert len(edges) == len(item["edges"])
        assert odd_center(base, state) == item["odd"]
        odd.append(item["odd"])
        graph[i] = edges
        for target, _, _, _ in edges:
            reverse[target].append(i)
    assert sum(map(len, graph.values())) == row["reachable_edges"]
    reached = set(starts)
    queue = deque(starts)
    while queue:
        for target, _, _, _ in graph[queue.popleft()]:
            if target not in reached:
                reached.add(target)
                queue.append(target)
    assert reached == set(range(len(states)))
    useful = {i for i in graph if odd[i] or any(e[3] for e in graph[i])}
    queue = deque(useful)
    while queue:
        for source in reverse[queue.popleft()]:
            if source not in useful:
                useful.add(source)
                queue.append(source)
    assert useful == {i for i, item in enumerate(row["states"]) if item["useful"]}
    assert len(useful) == row["useful_states"]
    assert sum(t in useful for i in useful for t, *_ in graph[i]) == row["useful_edges"]

    # Count from the outside inward, rather than solving inside languages.
    limit = len(row["width_counts"])
    counts = [0] * limit
    frontier = Counter({i: 1 for i in starts})
    for depth in range(limit // 2 + 1):
        if 2*depth + 1 < limit:
            counts[2*depth + 1] = sum(n for i, n in frontier.items() if odd[i])
        if 2*depth + 2 < limit:
            counts[2*depth + 2] = sum(n for i, n in frontier.items()
                                       for edge in graph[i] if edge[3])
        next_frontier = Counter()
        for i, n in frontier.items():
            for target, _, _, _ in graph[i]:
                next_frontier[target] += n
        frontier = next_frontier
    assert counts == row["width_counts"]
    ell = next(w for w, count in enumerate(counts) if count)
    gap = 2*ell + 3
    assert ell == row["minimum_core_width"] and gap == row["gap"]
    predicted = [sum(comb(n-ell-(gap-1)*j, j)
                     for j in range((n-ell)//gap + 1)) if n >= ell else 0
                 for n in range(limit)]
    failure = next((n for n in range(limit) if predicted[n] != counts[n]), None)
    assert failure == row["first_failure_of_proposed_shared_formula"]
    identities = 0
    if row["formula_certified"]:
        assert failure is None
        denominator = polynomial(row["common_denominator"])
        assert denominator == {0: 1, 1: -1, gap: -1}
        nums = {i: polynomial(row["states"][i]["inner_numerator"]) for i in useful}
        for i in useful:
            difference = Counter()
            add_scaled(difference, nums[i])
            if odd[i]:
                add_scaled(difference, denominator, factor=-1)
            for target, _, _, even in graph[i]:
                if even:
                    add_scaled(difference, denominator, shift=1, factor=-1)
                if target in useful:
                    add_scaled(difference, nums[target], shift=2, factor=-1)
            assert not any(difference.values()), (base, i)
            identities += 1
        total = Counter()
        for i in starts & useful:
            add_scaled(total, nums[i], shift=1)
        assert {e: c for e, c in total.items() if c} == {ell: 1}
        assert polynomial(row["core_numerator"]) == {ell: 1}
    else:
        assert failure is not None
    assert identities == row["state_polynomial_identities"]

    examples = row["literal_word_examples"]
    words = examples["words"]
    assert len(words) == len(set(map(tuple, words))) == counts[examples["width"]]
    for word in words:
        assert len(word) == examples["width"] and all(0 <= d < base for d in word)
        n = sum(d*base**i for i, d in enumerate(reversed(word)))
        assert direct_return(n, base, len(word))
    return {"base": base, "states_checked": len(states),
            "edges_checked": sum(map(len, graph.values())),
            "count_coefficients_checked": limit,
            "polynomial_identities_checked": identities,
            "literal_core_words_checked": len(words),
            "minimum_core_width": ell,
            "first_shared_formula_failure": failure}


def main():
    source = ROOT / "results/shared_core_languages.json.gz"
    data = json.loads(gzip.decompress(source.read_bytes()))
    for path, expected in data["sources_sha256"].items():
        assert sha256((ROOT / path).read_bytes()).hexdigest() == expected
    summaries = [check_row(row) for row in data["rows"]]
    assert [r["base"] for r in summaries] == [26, 50, 1010, 1106, 1286]
    report = {"status": "independently_verified",
              "source": str(source.relative_to(ROOT)),
              "source_sha256": sha256(source.read_bytes()).hexdigest(),
              "validator_sources_sha256": {
                  str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                  for p in (Path(__file__), ROOT / "scripts/validate_core_return_automaton.py")},
              "summaries": summaries,
              "totals": {key: sum(r[key] for r in summaries) for key in
                         ("states_checked", "edges_checked", "count_coefficients_checked",
                          "polynomial_identities_checked", "literal_core_words_checked")},
              "method": "Independent 256-carry transitions, complete graph reconstruction, outside-in counts, exact polynomial balances, and integer word equations."}
    (ROOT / "results/shared_core_language_validation.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report["totals"]))


if __name__ == "__main__":
    main()
