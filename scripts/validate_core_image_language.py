"""Independent preimage counts and complete image-filtered graph audit."""

from collections import Counter, deque
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))
from lychrelf.core_image_language import (
    allowed_image_high_digits, incremented_reverse_add_preimage_count,
)
from long_core_return_automaton import (
    transitions as original_edges, initial_states, finish_middle,
    even_center as original_even_center,
)
from validate_endpoint_pruned_graphs import (
    freeze, independent_front_filter, independent_arithmetic_continuation,
    scalar_phase_selected,
)
from image_filtered_core_returns import (
    initial_state, transitions as image_edges, odd_center, even_center,
)


def reverse(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base * result + digit
    assert value == 0
    return result


def literal_pair_options(base, low, high, left, right):
    """Enumerate all four inner carry pairs directly from column equations."""
    result = []
    for inner_left, inner_right in itertools.product((0, 1), repeat=2):
        pair_sum = low - left + base * inner_left
        if 0 <= pair_sum <= 2 * base - 2 and high == pair_sum + inner_right - base * right:
            result.append((inner_left, inner_right))
    return result


def literal_odd_center(base, radius, state):
    left, right, wrapped = state
    middle = wrapped[2][2][-1]
    twice_preimage_digit = middle - left + base * right
    return (twice_preimage_digit % 2 == 0 and 0 <= twice_preimage_digit <= 2 * base - 2
            and finish_middle(base, radius, wrapped[2]))


def literal_even_center(base, radius, source, edge):
    target, low, high = edge
    return (target[0] == target[1]
            and original_even_center(base, radius, source[2][2], (target[2][2], low, high)))


def preimage_count_audit():
    output_checks = preimages = 0
    scope = []
    for base in range(2, 13):
        for width in range(6):
            bound = base**width
            if bound > 100_000:
                continue
            scope.append({"base": base, "width": width, "values": bound})
            counts = Counter()
            for value in range(bound):
                output = value + reverse(value, base, width) + 1
                if output < bound:
                    counts[output] += 1
                preimages += 1
            for output in range(bound):
                actual = incremented_reverse_add_preimage_count(output, base, width)
                assert actual == counts[output], (base, width, output, actual, counts[output])
                output_checks += 1
    padding_checks = high_set_checks = 0
    for base in range(2, 17):
        for width in range(4):
            for value in range(base**width):
                padded = (base - 1) * base**(width + 1) + base * value
                assert incremented_reverse_add_preimage_count(padded, base, width + 2) == (
                    base * incremented_reverse_add_preimage_count(value, base, width))
                padding_checks += 1
        for low in range(base):
            for carries in itertools.product((0, 1), repeat=2):
                expected = {(high, inner) for high in range(base)
                            for inner in literal_pair_options(base, low, high, *carries)}
                actual = set(allowed_image_high_digits(base, low, carries))
                assert actual == expected and len(actual) <= 2
                high_set_checks += 1
    return {"complete_preimage_populations": preimages,
            "all_output_multiplicities_checked": output_checks,
            "padding_multiplicity_checks": padding_checks,
            "complete_high_digit_sets_checked": high_set_checks,
            "scope": scope}


def audit_graphs():
    path = ROOT / "results/image_filtered_radius4_graphs.json.gz"
    data = json.load(gzip.open(path, "rt", encoding="utf-8"))
    summary = json.loads((ROOT / "results/normalized_core_termination.json").read_text())
    old_audit = json.loads((ROOT / "results/normalized_core_termination_validation.json").read_text())
    digest = hashlib.sha256((ROOT / old_audit["source"]).read_bytes()).hexdigest()
    assert digest == old_audit["source_sha256"]
    assert old_audit["status"] == "independent_normalized_core_termination_audit_passed"
    summaries = []
    for row in data["rows"]:
        base, radius = row["base"], row["radius"]
        assert row["complete_graph"] and not row["witnesses"]
        assert row["short_core_dependency"]["complete_exclusion"]
        old_rows = {r["initial_width"]: r for r in summary["rows"] if r["base"] == base}
        assert all(old_rows[w]["status"] == "all_candidates_terminate"
                   for w in range(2 * radius - 1))
        states = [freeze(record["state"]) for record in row["states"]]
        assert states[0] == initial_state(base, radius)
        assert states[0][2][2] in set(initial_states(base, radius))
        rejected = filtered_edges = 0
        for index, record in enumerate(row["states"]):
            left, right, wrapped = source = states[index]
            assert record["expanded"] and not literal_odd_center(base, radius, source)
            assert odd_center(base, radius, source) == literal_odd_center(base, radius, source)
            expected = set()
            paired_low = wrapped[2][2][-1]
            for raw_edge in original_edges(base, radius, wrapped[2]):
                candidate = independent_front_filter(base, radius, wrapped, raw_edge)
                if candidate is None:
                    continue
                endpoint_target, low, high = candidate
                virtual = literal_pair_options(base, paired_low, high, left, right)
                assert len(virtual) <= 1
                for inner_left, inner_right in virtual:
                    expected.add(((inner_left, inner_right, endpoint_target), low, high))
            assert set(image_edges(base, radius, source)) == expected
            saved = {(states[e["target"]], e["low"], e["high"]) for e in record["edges"]}
            assert saved <= expected
            for edge in expected:
                assert not literal_even_center(base, radius, source, edge)
                assert even_center(base, radius, source, edge) == literal_even_center(base, radius, source, edge)
                if edge not in saved:
                    assert not literal_odd_center(base, radius, edge[0])
                    assert not independent_arithmetic_continuation(base, radius, edge[0][2])
                    rejected += 1
                filtered_edges += 1
        reached, pending = {0}, deque([0])
        while pending:
            source = pending.popleft()
            for edge in row["states"][source]["edges"]:
                target = edge["target"]
                if target not in reached:
                    reached.add(target)
                    pending.append(target)
        assert len(reached) == len(states)
        assert rejected == row["discarded_certified_dead_edges"]
        record = {"base": base, "radius": radius, "complete_transition_sets": len(states),
                  "all_filtered_edges_checked": filtered_edges,
                  "independent_dead_edge_certificates": rejected,
                  "short_width_dependency_verified": list(range(2 * radius - 1))}
        summaries.append(record)
        print(json.dumps(record), flush=True)
    return summaries


def positive_count_audit():
    comparisons = words = positives = 0
    for base, max_radius, max_width in ((2, 4, 8), (3, 2, 5), (4, 2, 5)):
        for radius in range(1, max_radius + 1):
            counts = Counter({initial_state(base, radius): 1})
            for depth in range((max_width + 1) // 2):
                cache = {state: list(image_edges(base, radius, state)) for state in counts}
                for even in (False, True):
                    width = 2 * depth + 1 + int(even)
                    if width < 2 * radius - 1 or width > max_width:
                        continue
                    actual = (sum(n * sum(even_center(base, radius, state, edge) for edge in cache[state])
                                  for state, n in counts.items()) if even else
                              sum(n for state, n in counts.items() if odd_center(base, radius, state)))
                    expected = sum(scalar_phase_selected(base, radius, word)
                                   for word in itertools.product(range(base), repeat=width))
                    assert actual == expected, (base, radius, width, actual, expected)
                    comparisons += 1
                    words += base**width
                    positives += expected
                following = Counter()
                for state, count in counts.items():
                    for edge in cache[state]:
                        following[edge[0]] += count
                counts = following
    return {"accepted_count_comparisons": comparisons, "direct_words_checked": words,
            "positive_accepted_words_preserved": positives}


def main():
    preimage = preimage_count_audit()
    graphs = audit_graphs()
    controls = positive_count_audit()
    report = {"status": "core_image_language_and_radius_four_audit_passed",
              "proof_document": "docs/core-image-language.md",
              "exact_preimage_validation": preimage,
              "complete_negative_graphs": graphs, "positive_count_validation": controls,
              "scope": "Universal language proof supported by exhaustive finite multiplicities; complete radius-four graph audit with an explicitly reused prior short-width theorem."}
    (ROOT / "results/core_image_language_validation.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"status": report["status"], "preimage_checks": preimage["all_output_multiplicities_checked"],
                      "positive_controls": controls}), flush=True)


if __name__ == "__main__":
    main()
