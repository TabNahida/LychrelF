"""Independent graph audits and complete small-state inverse checks."""

from collections import Counter, defaultdict, deque
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from core_return_automaton import initial_states
from palindromic_core_inverse import palindromic_predecessors
from parametric_core_bases import starts
from probe_outer_bases import scalar_criterion
from scan_palindromic_core_bases import inspect_base, nonzero_initial_states
from validate_core_return_automaton import direct_return, independent_edges
from validate_palindromic_core_bases import odd_center


def main():
    data = json.loads(Path("results/palindromic_core_scan_10000000.json").read_text())
    inverse_rows = []
    for base in range(2, 11):
        states = [(p, t) + carries + h
                  for p, t in product(range(base), repeat=2)
                  for carries in product((0, 1), repeat=6)
                  for h in ((1, 0), (0, 1))]
        expected = defaultdict(set)
        for source in states:
            for target, _, high, _ in independent_edges(base, source):
                if high == source[0]:
                    expected[target].add(source)
        histogram = Counter()
        for target in states:
            actual = palindromic_predecessors(base, target)
            assert actual == expected[target], (base, target, actual, expected[target])
            histogram[len(actual)] += 1
        inverse_rows.append({"base": base, "states": len(states),
                             "indegree_histogram": dict(sorted(histogram.items()))})

    boundary_checks = 0
    for base in range(2, 203, 4):
        numeric = set(initial_states(base))
        zero = (0, base - 1, 0, 1, 1, 0, 0, 1, 1, 0)
        assert set(nonzero_initial_states(base)) == numeric - {zero}
        assert all(not palindromic_predecessors(base, state)
                   for state in nonzero_initial_states(base))
        boundary_checks += 1

    sample_bases = set(range(2, 203, 12)) | set(data["accepting_bases"])
    sample_bases.update(row["base"] for row in data["successive_state_count_records"])
    sample_bases.update(row["last_base"] for row in data["completed_blocks"][::4])
    symbol_starts = starts()[1:]
    graph_rows = []
    for base in sorted(sample_bases):
        expected_initial = {tuple(digit.value(base) if index < 2 else digit
                                  for index, digit in enumerate(state)) for state in symbol_starts}
        assert set(nonzero_initial_states(base)) == expected_initial
        fast = inspect_base(base, retain_graph=True)
        assert fast["complete"]
        found = set(expected_initial)
        queue = deque(expected_initial)
        graph = {}
        accepted = []
        while queue:
            state = queue.popleft()
            edges = {edge for edge in independent_edges(base, state) if edge[2] == state[0]}
            assert edges == fast["graph"][state]
            graph[state] = edges
            if odd_center(base, state):
                accepted.append(state)
            for target, _, _, _ in edges:
                assert state in palindromic_predecessors(base, target)
                if target not in found:
                    found.add(target)
                    queue.append(target)
        assert set(graph) == set(fast["graph"])
        assert len(accepted) == fast["accepting_states"]
        graph_rows.append({"base": base, "states": len(graph),
                           "edges": sum(map(len, graph.values())),
                           "accepting_states": len(accepted)})

    for row in data["positive_graphs"]:
        base, core = row["base"], row["shortest_core"]
        assert core["digits_most_first"] == core["digits_most_first"][::-1]
        assert direct_return(int(core["value"]), base, core["width"])
        outer = scalar_criterion(base)
        assert outer["outer_shell_exists"] == row["outer_criterion"]["outer_shell_exists"]
        if outer["outer_shell_exists"]:
            assert outer["minimum_prefix_width"] == row["outer_criterion"]["minimum_prefix_width"]

    cycle = [
        (2, 5, 0, 0, 0, 1, 1, 1, 1, 0),
        (1, 1, 0, 1, 1, 0, 1, 0, 0, 1),
        (5, 1, 1, 1, 0, 0, 0, 0, 1, 0),
        (1, 2, 1, 0, 0, 1, 0, 0, 0, 1),
        (2, 1, 0, 0, 1, 0, 0, 1, 1, 0),
        (0, 4, 0, 0, 0, 0, 1, 1, 0, 1),
    ]
    for source, target in zip(cycle, cycle[1:] + cycle[:1]):
        assert target in {edge[0] for edge in independent_edges(6, source) if edge[2] == source[0]}
        assert source in palindromic_predecessors(6, target)
    assert set(cycle).isdisjoint(inspect_base(6, retain_graph=True)["graph"])

    report = {
        "status": "palindromic_inverse_and_positive_search_independent_checks_passed",
        "sources_sha256": {name: sha256(Path(name).read_bytes()).hexdigest() for name in (
            "results/palindromic_core_scan_10000000.json",
            "scripts/scan_palindromic_core_bases.py",
            "scripts/palindromic_core_recurrence.py",
            "scripts/palindromic_core_inverse.py",
            "scripts/validate_palindromic_core_positive_search.py")},
        "proof_document": "docs/palindromic-core-positive-search.md",
        "search_source": "results/palindromic_core_scan_10000000.json",
        "all_small_state_inverse_checks": sum(row["states"] for row in inverse_rows),
        "inverse_rows": inverse_rows,
        "initial_state_formula_comparisons": boundary_checks,
        "sampled_complete_graphs": graph_rows,
        "sampled_complete_graph_count": len(graph_rows),
        "sampled_graph_states": sum(row["states"] for row in graph_rows),
        "sampled_graph_edges": sum(row["edges"] for row in graph_rows),
        "direct_positive_core_checks": len(data["positive_graphs"]),
        "independent_outer_scalar_checks": len(data["positive_graphs"]),
        "unreachable_cycle_counterexample": {
            "base": 6, "cycle_states_in_order": cycle,
            "cycle_length": len(cycle),
            "disjoint_from_valid_boundary_reachable_graph": True,
            "scope": "Acyclicity on all admissible states is false; acyclicity on valid-boundary reachable states remains a different question.",
        },
        "scope": "All arbitrary small-base states validate the inverse relation. Independent complete graph reconstruction audits a fixed selection from the large finite-base scan; the full scan is reproducible but is not independently rerun here.",
    }
    Path("results/palindromic_core_positive_search_validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items()
                      if key not in ("inverse_rows", "sampled_complete_graphs")}))


if __name__ == "__main__":
    main()
