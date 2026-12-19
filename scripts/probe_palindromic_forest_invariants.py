"""Audit local separation and two failed forest-proof hypotheses.

The universal boundary-reachable forest conjecture remains open. This
script records a two-step separation theorem's small-state controls,
an unreachable five-step merger, and a reachable-only obstruction to
carry-dependent translation into the fixed quadratic rotation.
"""

from collections import defaultdict, deque
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from validate_core_return_automaton import independent_edges, initial_states


A = ((Fraction(-3, 4), Fraction(-1, 2)),
     (Fraction(1, 2), Fraction(-1)))


def matrix_vector(matrix, vector):
    return tuple(sum(row[j] * vector[j] for j in range(2)) for row in matrix)


def add(left, right):
    return tuple(x + y for x, y in zip(left, right))


def q(vector):
    p, t = vector
    return 4 * p * p - 2 * p * t + 4 * t * t


def signature(state):
    return state[2], state[5]


def reduced_coordinate(state):
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    return p, t + dl - dr, cl, cr, el, er, hl, hr


def edges(base, state):
    return {edge[0] for edge in independent_edges(base, state) if edge[2] == state[0]}


def reachable_graph(base):
    parents = {state: None for state in initial_states(base)}
    pending = deque(parents)
    graph = {}
    while pending:
        source = pending.popleft()
        graph[source] = edges(base, source)
        for target in sorted(graph[source]):
            if target not in parents:
                parents[target] = source
                pending.append(target)
    return graph, parents


def path_to(state, parents):
    result = [state]
    while parents[result[-1]] is not None:
        result.append(parents[result[-1]])
    return result[::-1]


def main():
    # Checking the quadratic on this basis and its sum verifies all
    # coefficients of the homogeneous quadratic identity.
    assert all(q(matrix_vector(A, v)) == q(v) for v in ((1, 0), (0, 1), (1, 1)))
    small_rows = []
    for base in (2, 4, 6, 8, 10):
        states = [(p, t) + carries + h
                  for p, t in product(range(base), repeat=2)
                  for carries in product((0, 1), repeat=6)
                  for h in ((1, 0), (0, 1))]
        graph = {state: edges(base, state) for state in states}
        incoming = defaultdict(set)
        forks = 0
        for source, targets in graph.items():
            assert len(targets) <= 2
            for target in targets:
                incoming[target].add(source)
            if len(targets) == 2:
                left, right = sorted(targets)
                assert signature(left) != signature(right)
                assert graph[left].isdisjoint(graph[right])
                forks += 1
        incoming_pairs = 0
        for target, sources in incoming.items():
            assert len(sources) <= 2
            assert len({signature(source) for source in sources}) == 1
            incoming_pairs += len(sources) == 2
        small_rows.append({"base": base, "arbitrary_states": len(states),
                           "edges": sum(map(len, graph.values())),
                           "two_successor_pairs_separated": forks,
                           "two_predecessor_pairs_with_equal_signature": incoming_pairs})

    merger_paths = [
        [
            (1, 1, 0, 1, 1, 0, 1, 0, 0, 1),
            (5, 1, 1, 1, 0, 0, 0, 0, 1, 0),
            (1, 2, 1, 0, 0, 1, 0, 0, 0, 1),
            (2, 1, 0, 0, 1, 0, 0, 1, 1, 0),
            (0, 4, 0, 0, 0, 0, 1, 1, 0, 1),
            (2, 4, 0, 0, 0, 0, 1, 1, 1, 0),
        ],
        [
            (1, 1, 0, 1, 1, 0, 1, 0, 0, 1),
            (5, 2, 1, 1, 0, 1, 0, 0, 1, 0),
            (3, 0, 1, 1, 1, 0, 0, 0, 0, 1),
            (4, 4, 1, 0, 0, 1, 0, 1, 1, 0),
            (0, 3, 0, 0, 1, 0, 1, 1, 0, 1),
            (2, 4, 0, 0, 0, 0, 1, 1, 1, 0),
        ],
    ]
    for path in merger_paths:
        for source, target in zip(path, path[1:]):
            assert target in edges(6, source)
    assert merger_paths[0][0] == merger_paths[1][0]
    assert merger_paths[0][-1] == merger_paths[1][-1]
    assert set(merger_paths[0][1:-1]).isdisjoint(merger_paths[1][1:-1])
    graph6, _ = reachable_graph(6)
    merger_vertices = {state for path in merger_paths for state in path}
    assert merger_vertices.isdisjoint(graph6)

    # These paths concatenate in carry space. Each edge itself is
    # boundary-reachable; the second chain is not a single state path.
    carry_chains = [
        [
            ((13, 24, 1, 0, 0, 0, 1, 1, 1, 0), (2, 31, 0, 0, 0, 0, 1, 1, 0, 1)),
            ((2, 31, 0, 0, 0, 0, 1, 1, 0, 1), (20, 45, 0, 0, 0, 1, 1, 1, 1, 0)),
            ((20, 45, 0, 0, 0, 1, 1, 1, 1, 0), (12, 14, 0, 0, 1, 0, 1, 0, 0, 1)),
        ],
        [
            ((13, 24, 1, 0, 0, 0, 1, 1, 1, 0), (2, 32, 0, 0, 0, 1, 1, 1, 0, 1)),
            ((2, 45, 0, 0, 0, 1, 1, 1, 0, 1), (38, 31, 0, 0, 1, 1, 1, 1, 1, 0)),
            ((38, 31, 0, 0, 1, 1, 1, 1, 1, 0), (5, 36, 0, 0, 1, 0, 1, 0, 0, 1)),
        ],
    ]
    graph50, parents = reachable_graph(50)
    reduced_sources = (
        (2, 31, 0, 0, 0, 0, 1, 1, 0, 1),
        (2, 32, 0, 0, 0, 1, 1, 1, 0, 1),
    )
    assert reduced_coordinate(reduced_sources[0]) == reduced_coordinate(reduced_sources[1])
    reduced_targets = []
    for source in reduced_sources:
        assert source in graph50
        assert all(target[2] == source[3] and target[4] == source[5]
                   for target in graph50[source])
        reduced_targets.append(sorted({reduced_coordinate(target) for target in graph50[source]}))
    assert reduced_targets == [[(20, 44, 0, 0, 1, 1, 1, 0)],
                               [(44, 44, 0, 1, 1, 1, 1, 0)]]
    chain_records, totals = [], []
    for chain in carry_chains:
        total = (Fraction(0), Fraction(0))
        records = []
        for index, (source, target) in enumerate(chain):
            assert source in graph50 and target in graph50[source]
            if index:
                assert chain[index - 1][1][2:] == source[2:]
            delta = add(target[:2], tuple(-value for value in matrix_vector(A, source[:2])))
            total = add(matrix_vector(A, total), delta)
            records.append({"source": source, "target": target,
                            "translation": list(map(str, delta)),
                            "source_boundary_reachability_path": path_to(source, parents)})
        totals.append(total)
        chain_records.append({"edges": records, "composed_translation": list(map(str, total))})
    assert carry_chains[0][0][0][2:] == carry_chains[1][0][0][2:]
    assert carry_chains[0][-1][1][2:] == carry_chains[1][-1][1][2:]
    difference = add(totals[0], tuple(-value for value in totals[1]))
    assert difference == (Fraction(147, 8), Fraction(-49, 4))

    sources = (
        "scripts/probe_palindromic_forest_invariants.py",
        "scripts/validate_core_return_automaton.py",
        "scripts/palindromic_core_recurrence.py",
        "scripts/palindromic_core_inverse.py",
    )
    report = {
        "status": "local_separation_and_reachable_centering_obstruction_verified",
        "proof_document": "docs/palindromic-forest-obstructions.md",
        "sources_sha256": {name: sha256(Path(name).read_bytes()).hexdigest() for name in sources},
        "small_state_controls": small_rows,
        "arbitrary_states_checked": sum(row["arbitrary_states"] for row in small_rows),
        "two_successor_pairs_separated": sum(row["two_successor_pairs_separated"] for row in small_rows),
        "two_predecessor_pairs_with_equal_signature": sum(row["two_predecessor_pairs_with_equal_signature"] for row in small_rows),
        "no_two_step_merger_theorem_scope": "Every admissible palindromic folded state in every even base; boundary reachability is not required.",
        "five_step_merger_counterexample": {"base": 6, "paths": merger_paths,
                                            "all_vertices_outside_valid_boundary_reachable_graph": True},
        "d_carry_removal_counterexample": {
            "base": 50, "sources": reduced_sources,
            "shared_projected_source": reduced_coordinate(reduced_sources[0]),
            "projected_successor_sets": reduced_targets,
            "source_boundary_reachability_paths": [path_to(source, parents) for source in reduced_sources],
            "projection": "(p,t+d_L-d_R,c_L,c_R,e_L,e_R,h_L,h_R)",
            "all_edges_have_ordinary_c_and_d_carries": True,
            "scope": "The r coordinate cancels d carries from its own update, but omitting both d bits does not give a closed projected recurrence, even on reachable ordinary states.",
        },
        "reachable_only_centering_counterexample": {
            "base": 50, "matrix": [[str(value) for value in row] for row in A],
            "carry_chains": chain_records,
            "composed_translation_difference": list(map(str, difference)),
            "hypothesis_rejected": "There exists any function q of the eight carries, at fixed base 50, such that every boundary-reachable edge obeys v_target+q(c_target)=A*(v_source+q(c_source)).",
            "important_scope": "Both chains concatenate in carry space; every edge is individually boundary-reachable. No actual numerical merger of these two carry chains is asserted.",
        },
        "open_question": "Whether every valid-boundary reachable palindromic graph is a forest, for all bases b = 2 modulo 4.",
        "limitations": [
            "No new base-range scan was performed for this artifact.",
            "A two-step separation theorem does not exclude longer mergers or cycles.",
            "The centering counterexample does not exclude nonlinear invariants, additional memory, or another linear part.",
        ],
        "novelty_claimed": False,
    }
    Path("results/palindromic_forest_invariants.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({key: report[key] for key in
                      ("status", "arbitrary_states_checked", "two_successor_pairs_separated",
                       "two_predecessor_pairs_with_equal_signature", "open_question")}))


if __name__ == "__main__":
    main()
