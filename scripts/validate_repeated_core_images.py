"""Audit repeated image transducers against scalar F and forward columns."""

from collections import deque
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.repeated_core_images import (
    ExactCoreImageLanguage, NextCoreImageLanguage, language_contains,
)
from probe_repeated_core_images import decode


def reverse_fixed(value, base, width):
    answer = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        answer = base*answer+digit
    assert value == 0
    return answer


def scalar_f(value, base, width):
    intermediate = value+base*reverse_fixed(value, base, width)+base-1-base**width
    if not 0 <= intermediate < base**(width+1):
        return None
    result = intermediate+reverse_fixed(intermediate, base, width+1)+1
    return result if result < base**(width+1) else None


def raw_contains(language, value, width):
    digits = []
    for _ in range(width):
        value, digit = divmod(value, language.base)
        digits.append(digit)
    state = (1, 0, frozenset({None}))
    for depth in range(width//2):
        state = language.step(digits[depth], digits[-1-depth], state)
        if state is None:
            return False
    return language.center(digits[width//2] if width % 2 else None, state)


def forward_raw_targets(language, pair_sum, source):
    """Enumerate forward digit columns, without the optimized inverse formula."""
    base = language.base
    result = set()
    if source is None:
        for digit in range(base):
            next_left, low_output = divmod(digit+base-1, base)
            for next_right in (0, 1):
                high_output = digit+next_right-1
                if 0 <= high_output < base and low_output+high_output == pair_sum:
                    result.add((digit, next_left, next_right, language.predecessor.initial))
        return result
    delayed, left, right, old_state = source
    for high in range(base):
        next_state = language.predecessor.step(delayed, high, old_state)
        if next_state is None:
            continue
        for low in range(base):
            next_left, low_output = divmod(low+high+left, base)
            for next_right in (0, 1):
                high_output = low+high+next_right-base*right
                if 0 <= high_output < base and low_output+high_output == pair_sum:
                    result.add((low, next_left, next_right, next_state))
    return result


def compare_all_raw_outputs(language, maximum_width, population_cap):
    comparisons = sources = 0
    scopes = []
    assert not raw_contains(language, 0, 0)
    for width in range(1, maximum_width+1):
        if language.base**width > population_cap:
            continue
        targets = set()
        for value in range(language.base**(width-1)):
            sources += 1
            if language_contains(language.predecessor, value, width-1):
                target = scalar_f(value, language.base, width-1)
                if target is not None:
                    targets.add(target)
        for value in range(language.base**width):
            assert raw_contains(language, value, width) == (value in targets), (
                language.base, language.depth, width, value)
            comparisons += 1
        scopes.append({"base": language.base, "depth": language.depth, "output_width": width,
                       "all_outputs": language.base**width, "raw_image_size": len(targets)})
    return comparisons, sources, scopes


def raw_scalar_checks():
    comparisons = sources = 0
    scopes = []
    for base in range(2, 11):
        language = NextCoreImageLanguage(ExactCoreImageLanguage(base))
        count, source_count, populations = compare_all_raw_outputs(language, 6, 150000)
        comparisons += count
        sources += source_count
        scopes.extend(populations)
    return {"complete_output_comparisons": comparisons, "source_words_checked": sources,
            "scopes": scopes}


def complete_graph_audit():
    with gzip.open(ROOT/"results/repeated_core_image_graphs.json.gz", "rt") as stream:
        graphs = json.load(stream)["graphs"]
    languages, audits = {}, []
    for graph in graphs:
        row = graph["summary"]
        base, depth = row["base"], row["predecessor_depth"]
        assert row["complete_padding_closure"]
        predecessor = ExactCoreImageLanguage(base) if depth == 2 else languages[base, depth-1]
        language = NextCoreImageLanguage.__new__(NextCoreImageLanguage)
        language.base, language.depth, language.predecessor = base, depth, predecessor
        language.complete = True
        states = [decode(state) for state in graph["raw_states"]]
        assert len(states) == len(set(states))
        assert states[graph["initial_raw_state"]] is None
        language.initial = (1, 0, frozenset(states))
        language.padding_depths = dict(zip(states, graph["shortest_depths"]))
        language.padding_bound = max(graph["shortest_depths"])
        indices = {state: index for index, state in enumerate(states)}
        state_set = set(indices)
        edges = {}
        assert len(graph["edges"]) == len(states)
        for index, source in enumerate(states):
            literal = forward_raw_targets(language, base-1, source)
            assert literal <= state_set
            expected = {indices[target] for target in literal}
            assert expected == set(graph["edges"][str(index)]), (base, depth, index)
            edges[index] = expected
        distances = {graph["initial_raw_state"]: 0}
        pending = deque(distances)
        while pending:
            source = pending.popleft()
            for target in edges[source]:
                if target not in distances:
                    distances[target] = distances[source]+1
                    pending.append(target)
        assert len(distances) == len(states)
        assert [distances[index] for index in range(len(states))] == graph["shortest_depths"]
        assert max(distances.values()) == row["maximum_shortest_padding_depth"]
        languages[base, depth] = language
        scalar_count, source_count, populations = (compare_all_raw_outputs(language, 3, 1500)
                                                   if depth == 3 else (0, 0, []))
        audits.append({"base": base, "depth": depth, "states": len(states),
                       "edges": sum(map(len, edges.values())), "padding_bound": max(distances.values()),
                       "extra_raw_scalar_comparisons": scalar_count,
                       "extra_scalar_sources": source_count, "raw_scopes": populations})
        print(f"audited base {base}, depth {depth}: {len(states)} complete padding states", flush=True)
    return {"complete_graphs": audits, "validation_method":
            "All forward column transitions are independently enumerated; depth-three edges use the previously audited depth-two recognizer. BFS reachability and all stored shortest depths are recomputed."}


def containment_padding_and_width_two():
    words = padding = classified = 0
    for base in range(2, 11):
        first = ExactCoreImageLanguage(base)
        second = NextCoreImageLanguage(first)
        for width in range(5):
            if base**width > 10000:
                continue
            for value in range(base**width):
                member = language_contains(second, value, width)
                assert not member or language_contains(first, value, width)
                padded = (base-1)*base**(width+1)+base*value
                assert language_contains(second, padded, width+2) == member
                words += 1
                padding += 1
    for base in range(2, 102, 2):
        second = NextCoreImageLanguage(ExactCoreImageLanguage(base))
        if base >= 4:
            q = base//2
            q0, q1 = (1, 0, 15), (0, 1, 15)
            a, b, c, d = (0, 0, 1, q0), (q, 1, 1, q0), (base-1, 1, 0, q1), (q-1, 0, 0, q1)
            expected = {None: {a, b}, a: {a, b}, b: {c}, c: {c, d}, d: {a}}
            assert {source: set(targets) for source, targets in second.padding_edges.items()} == expected
            outer = second.step(1, 1, second.initial)
            expected_outer = {(1, 1, 0, (1, 0, 15)), (q, 1, 1, (0, 0, 15)),
                              (q-1, 1, 1, (0, 1, 15))}
            assert outer == (0, 1, frozenset(expected_outer))
            inner = second.step(2, 3, outer)
            expected_inner = {(q, 0, 1, (0, 0, 11)), (q-1, 0, 1, (0, 1, 11)),
                              (base-1, 1, 1, (0, 1, 15))}
            assert inner == (1, 1, frozenset(expected_inner))
            witness = base**3+3*base**2+2*base+1
            assert language_contains(second.predecessor, witness, 4)
            assert not language_contains(second, witness, 4)
        for low in range(1, base):
            assert language_contains(second, (low-1)*base+low, 2) == (low % 4 != 0)
            classified += 1
    return {"complete_containment_comparisons": words, "E_invariance_comparisons": padding,
            "width_two_classifications": classified, "five_state_graph_bases": list(range(4, 102, 2)),
            "uniform_1321_obstruction_bases": list(range(4, 102, 2))}


def main():
    result = {"status": "repeated_core_image_audit_passed",
              "proof_document": "docs/repeated-core-image-languages.md",
              "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest()
                                for name in ("results/repeated_core_images.json",
                                             "results/repeated_core_image_graphs.json.gz")},
              "raw_scalar_images": raw_scalar_checks(),
              "complete_padding_graphs": complete_graph_audit(),
              "containment_padding_and_width_two": containment_padding_and_width_two(),
              "scope": "Scalar arithmetic audits raw image transducers. Complete padding graphs and the documented finite-closure proof justify normalized membership at each audited depth. No capped graph is used to decide membership."}
    (ROOT/"results/repeated_core_image_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "raw_scalar_comparisons":
                      result["raw_scalar_images"]["complete_output_comparisons"],
                      "containment_padding_and_width_two": result["containment_padding_and_width_two"]}))


if __name__ == "__main__":
    main()
