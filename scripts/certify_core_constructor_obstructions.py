"""Complete selected core graphs and a finite-source obstruction in base 146.

The five named bases are a targeted comparison, not a new interval scan.
The all-width theorem uses exact graph compression, polynomial balances,
and a literal infinite family; bounded word counts only audit transcription.
"""

from collections import Counter, deque
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_return_recurrence import initial_states, inward_edges, odd_center
from certify_shared_core_grammar import core_image, graph_words

W146 = (36, 10, 92, 9, 37)
L146 = (36, 82, 112, 49, 55, 72)
R146 = (72, 55, 50, 111, 81, 37)


def build_complete_graph(base, maximum_states=50000, maximum_seconds=20):
    started = time.monotonic()
    starts = set(initial_states(base))
    found, pending, graph = set(starts), deque(sorted(starts)), {}
    while pending:
        if len(found) > maximum_states or time.monotonic() - started > maximum_seconds:
            raise RuntimeError(f"base {base}: complete graph cap reached; no theorem emitted")
        source = pending.popleft()
        graph[source] = sorted(inward_edges(base, source))
        for target, *_ in graph[source]:
            if target not in found:
                found.add(target)
                pending.append(target)
    incoming = {state: [] for state in graph}
    for source, edges in graph.items():
        for target, *_ in edges:
            incoming[target].append(source)
    useful = {state for state, edges in graph.items()
              if odd_center(base, state) or any(edge[3] for edge in edges)}
    pending = deque(useful)
    while pending:
        for source in incoming[pending.popleft()]:
            if source not in useful:
                useful.add(source)
                pending.append(source)
    states = sorted(graph)
    index = {state: i for i, state in enumerate(states)}
    return {"base": base, "complete": True, "reachable_states": len(states),
            "reachable_edges": sum(map(len, graph.values())),
            "useful_states": len(useful),
            "useful_edges": sum(edge[0] in useful for state in useful for edge in graph[state]),
            "initial_states": sorted(index[state] for state in starts),
            "states": [{"state": state, "odd": odd_center(base, state), "useful": state in useful,
                        "edges": [[index[target], low, high, even] for target, low, high, even in graph[state]]}
                       for state in states],
            "exploration": {"maximum_states": maximum_states, "maximum_seconds": maximum_seconds,
                            "elapsed_seconds": time.monotonic() - started,
                            "budget_scope": "checked between complete state expansions"}}


def width_counts(row, bound):
    states = row["states"]
    useful = {i for i, state in enumerate(states) if state["useful"]}
    counts = {i: [0] * bound for i in useful}
    whole = [0] * (bound + 1)
    for width in range(bound):
        for i in useful:
            counts[i][width] = int(width == 0 and states[i]["odd"])
            counts[i][width] += sum(int(width == 1 and edge[3]) for edge in states[i]["edges"])
            if width >= 2:
                counts[i][width] += sum(counts[edge[0]][width - 2] for edge in states[i]["edges"]
                                       if edge[0] in useful)
        whole[width + 1] = sum(counts[i][width] for i in row["initial_states"] if i in useful)
    return counts, whole


def compress(row):
    states = row["states"]
    useful = {i for i, state in enumerate(states) if state["useful"]}
    outgoing = {i: [edge for edge in states[i]["edges"] if edge[0] in useful] for i in useful}
    incoming = Counter(edge[0] for edges in outgoing.values() for edge in edges)
    junctions = {i for i in useful if len(outgoing[i]) != 1 or incoming[i] != 1}
    junctions |= set(row["initial_states"]) & useful
    roles = {name: index for name, index in zip(("D", "P", "X", "Q", "U", "Y", "R", "E"), sorted(junctions))}
    assert len(junctions) == len(roles) == 8
    reverse_roles = {index: name for name, index in roles.items()}
    covered, interiors, paths = set(), [], []
    for role, source in roles.items():
        for first in outgoing[source]:
            vertices, edges = [source], [first]
            while edges[-1][0] not in junctions:
                vertex = edges[-1][0]
                assert vertex not in vertices
                vertices.append(vertex)
                edges.append(outgoing[vertex][0])
            vertices.append(edges[-1][0])
            left, right, terminals = (), (), []
            for vertex, edge in zip(vertices, edges):
                if states[vertex]["odd"]:
                    terminals.append(left + right)
                if edge[3]:
                    terminals.append(left + (edge[2],) + right)
                left, right = left + (edge[2],), (edge[1],) + right
                covered.add((vertex, tuple(edge)))
            interiors.extend(vertices[1:-1])
            paths.append({"source": role, "target": reverse_roles[vertices[-1]],
                          "vertices": vertices, "edges": edges, "left": left, "right": right,
                          "terminals": terminals})
    assert len(interiors) == len(set(interiors))
    assert set(interiors) == useful - junctions
    assert covered == {(i, tuple(edge)) for i in useful for edge in outgoing[i]}
    assert all(not states[i]["odd"] for i in junctions)
    assert all(edge[0] in useful for state in states for edge in state["edges"] if edge[3])
    assert len(paths) == 18
    return {"roles": roles, "paths": paths, "useful_vertices_covered": len(useful),
            "useful_edges_covered": len(covered)}


def polynomial_certificate(row):
    bound, denominator = 202, {0: 1, 1: -1, 13: -1, 14: -1}
    counts, _ = width_counts(row, bound + 1)
    numerators = {i: {n: sum(c * values[n - d] for d, c in denominator.items() if n >= d)
                      for n in range(bound + 1)} for i, values in counts.items()}
    numerators = {i: {d: c for d, c in poly.items() if c} for i, poly in numerators.items()}
    for i, numerator in numerators.items():
        rhs = Counter()
        if row["states"][i]["odd"]:
            rhs.update(denominator)
        for target, _, _, even in row["states"][i]["edges"]:
            if even:
                for degree, coefficient in denominator.items():
                    rhs[degree + 1] += coefficient
            if target in numerators:
                for degree, coefficient in numerators[target].items():
                    rhs[degree + 2] += coefficient
        assert numerator == {d: c for d, c in rhs.items() if c}
    total = Counter()
    for i in row["initial_states"]:
        for degree, coefficient in numerators.get(i, {}).items():
            total[degree + 1] += coefficient
    assert {d: c for d, c in total.items() if c} == {5: 1}
    return {"denominator": denominator, "core_numerator": {5: 1},
            "discovery_bound": bound, "identities_checked": len(numerators),
            "state_numerators": numerators,
            "maximum_numerator_degree": max(max(poly, default=0) for poly in numerators.values())}


def border_lengths(word):
    return [width for width in range(1, len(word)) if word[:width] == word[-width:]]


def family_word(repetitions):
    return L146 + (145,) * (repetitions + 1) + W146 + (0,) * (repetitions + 1) + R146


def main():
    bounds = {2: 4, 50: 17, 98: 36, 146: 19, 1286: 33}
    rows = []
    for base, bound in bounds.items():
        row = build_complete_graph(base)
        _, counts = width_counts(row, max(bound, 40 if base == 146 else bound))
        ell = next(width for width, count in enumerate(counts) if count)
        predicted = [0] * len(counts)
        gap = 2 * ell + 3
        for width in range(len(counts)):
            predicted[width] = int(width == ell) + (predicted[width - 1] if width else 0)
            predicted[width] += predicted[width - gap] if width >= gap else 0
        first = next(width for width in range(len(counts)) if counts[width] != predicted[width])
        assert first == bound
        words = graph_words(row, first)
        previous_images = {core_image(word, base) for word in graph_words(row, first - 1)}
        shortest = graph_words(row, ell)
        assert len(shortest) == 1
        new_roots = [word for word in words if word not in previous_images]
        row.update({"width_counts": counts, "minimum_core_width": ell, "shortest_core": shortest[0],
                    "first_single_seed_count_failure": {"width": first, "actual": counts[first],
                                                        "proposed": predicted[first], "all_words": words,
                                                        "primitive_words": new_roots}})
        if base == 146:
            assert tuple(shortest[0]) == W146
            row["compressed_grammar"] = compress(row)
            row["polynomial_certificate"] = polynomial_certificate(row)
            samples = []
            for repetitions in range(21):
                word = family_word(repetitions)
                assert not border_lengths(word)
                assert core_image(core_image(word, base), base) == (145,) + word + (0,)
                samples.append({"repetitions": repetitions, "word": word, "width": len(word)})
            row["infinite_unbordered_family"] = {"left": L146, "middle": W146, "right": R146,
                                                   "width": "19+2r", "samples": samples}
        rows.append(row)
    sources = ("scripts/certify_core_constructor_obstructions.py", "lychrelf/core_return_recurrence.py",
               "scripts/certify_shared_core_grammar.py", "lychrelf/core_wrappers.py",
               "lychrelf/run_core_lifts.py", "results/core_base_arithmetic_bases2_150.json",
               "results/shared_core_languages.json.gz", "results/shared_core_language_validation.json")
    report = {"status": "complete_selected_graphs_and_base146_finite_source_obstruction_certified",
              "sources_sha256": {path: sha256((ROOT / path).read_bytes()).hexdigest() for path in sources},
              "scope": "Five specified bases only. All-width base-146 language and rational count certificate; infinite unbordered primitive family excludes completeness of any finite seed set under the documented universal constructors, even with phase/padding normalization.",
              "rows": rows}
    path = ROOT / "results/core_constructor_obstructions.json.gz"
    path.write_bytes(gzip.compress((json.dumps(report, separators=(",", ":")) + "\n").encode(), mtime=0))
    print(json.dumps([{key: row[key] for key in ("base", "reachable_states", "useful_states", "useful_edges", "minimum_core_width")}
                      for row in rows]))


if __name__ == "__main__":
    main()
