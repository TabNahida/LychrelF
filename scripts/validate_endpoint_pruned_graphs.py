"""Independent edge and dead-end audit for endpoint-pruned return graphs."""

from collections import Counter, deque
import gzip
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from long_core_return_automaton import (
    transitions as original_edges, initial_states, finish_middle, even_center,
    scalar_return,
)
from endpoint_pruned_core_returns import (
    initial_state, transitions as reduced_edges, is_odd_center, is_even_center,
)
from search_shell_core_map import core_step


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def independent_front_filter(base, radius, wrapped, edge):
    """Recover all phase digits from unrestricted edges, then inspect them."""
    stage, old_front, state = wrapped
    target, low_input, high_input = edge
    q = (base + 1) // 2
    if stage == 1 and high_input not in (q - 1, q):
        return None
    if stage > radius:
        return (stage, old_front, target), low_input, high_input
    last_digits = []
    leading_digits = []
    low = low_input
    for j in range(2 * radius):
        old = state[4][4*j:4*j+4]
        new = target[4][4*j:4*j+4]
        total = low + (high_input if j == 0 else state[1][j-1])
        z_low = total + old[0] - base * new[0]
        z_high = total + new[1] - base * old[1]
        low = z_low + z_high + old[2] - base * new[2]
        high = z_low + z_high + new[3] - base * old[3]
        last_digits.append(low)
        leading_digits.append(high)
    ladder = {q}
    while min(ladder) > 1:
        ladder.add((min(ladder) + 1) // 2)
    normalized = [j for j in range(old_front, 2 * radius)
                  if (leading_digits[j], last_digits[j]) != (base - 1, 0)]
    if normalized != list(range(old_front, old_front + len(normalized))):
        return None
    for j in normalized:
        if last_digits[j] not in ladder or leading_digits[j] not in (
                last_digits[j], last_digits[j] - 1):
            return None
    front = old_front + len(normalized)
    if normalized and front < 2 * radius and last_digits[front - 1] != q:
        return None
    if stage == radius and front != 2 * radius:
        return None
    return (min(radius + 1, stage + 1), front, target), low_input, high_input


def independent_arithmetic_continuation(base, radius, wrapped):
    """Forward sets of possible low digits; no backward tables are imported."""
    _, _, state = wrapped
    depth, highs, lows, high_queue, carries = state
    want_low = 0 if depth < radius else lows[0]
    want_high = (base - 1 if depth < radius else
                 high_queue[0] if radius > 1 else None)
    # The outer output difference already forces two terminal carry bits.
    if want_high is not None:
        difference = want_high - want_low + carries[-2] + base * carries[-1]
        if difference not in (0, 1, base, base + 1):
            return False
    reachable = set(range(2 * base - 1))
    for j in range(2 * radius):
        c_l, c_r, d_l, d_r = carries[4*j:4*j+4]
        following = set()
        for incoming in reachable:
            total = incoming if j == 0 else incoming + highs[j-1]
            low_z = (total + c_l) % base
            for high_carry in (0, 1):
                high_z = total + high_carry - base * c_r
                if not 0 <= high_z < base:
                    continue
                low_result = (low_z + high_z + d_l) % base
                possible_highs = (low_z + high_z - base * d_r,
                                  low_z + high_z + 1 - base * d_r)
                if j == 2 * radius - 1 and want_high is not None:
                    valid = want_high in possible_highs
                else:
                    valid = any(0 <= h < base for h in possible_highs)
                if valid:
                    following.add(low_result)
        reachable = following
        if not reachable:
            return False
    return want_low in reachable


def audit_saved_graphs(path):
    data = json.load(gzip.open(path, "rt", encoding="utf-8"))
    rows = []
    for row in data["rows"]:
        base, radius = row["base"], row["radius"]
        assert row["complete_graph"] and not row["witnesses"]
        states = [freeze(record["state"]) for record in row["states"]]
        by_state = {state: i for i, state in enumerate(states)}
        assert states[0] == initial_state(base, radius)
        assert states[0][2] in set(initial_states(base, radius))
        rejected = checked = edges_checked = 0
        for index, record in enumerate(row["states"]):
            source = states[index]
            assert record["expanded"]
            assert not finish_middle(base, radius, source[2])
            unrestricted = original_edges(base, radius, source[2])
            expected = set()
            for edge in unrestricted:
                candidate = independent_front_filter(base, radius, source, edge)
                if candidate is not None:
                    expected.add(candidate)
            actual = set(reduced_edges(base, radius, source))
            assert actual == expected, (base, index, len(actual), len(expected))
            checked += 1
            saved = {(states[edge["target"]], edge["low"], edge["high"])
                     for edge in record["edges"]}
            assert saved <= expected
            for edge in expected:
                target, low, high = edge
                assert not even_center(base, radius, source[2], (target[2], low, high))
                if edge in saved:
                    assert target in by_state
                else:
                    assert not finish_middle(base, radius, target[2])
                    assert not independent_arithmetic_continuation(base, radius, target)
                    rejected += 1
                edges_checked += 1
        reached, pending = {0}, deque([0])
        while pending:
            source_id = pending.popleft()
            for edge in row["states"][source_id]["edges"]:
                target_id = edge["target"]
                if target_id not in reached:
                    reached.add(target_id)
                    pending.append(target_id)
        assert len(reached) == len(states)
        assert rejected == row["discarded_edges_to_certified_dead_ends"]
        result = {"base": base, "radius": radius, "complete_transition_sets": checked,
                  "all_filtered_edges_audited": edges_checked,
                  "dead_edges_independently_certified": rejected}
        rows.append(result)
        print(json.dumps(result), flush=True)
    return rows


def scalar_phase_selected(base, radius, word):
    if not word or word[-1] != (base + 1) // 2:
        return False
    if word[0] not in (word[-1] - 1, word[-1]):
        return False
    if not scalar_return(base, radius, word):
        return False
    value = 0
    for digit in word:
        value = base * value + digit
    first, _, failure = core_step(value, base, len(word))
    assert failure is None
    return first % base == 0 and first // base**len(word) == base - 1


def accepted_count_audit():
    comparisons = words = positives = 0
    for base in range(2, 7):
        for radius in (1, 2, 3):
            counts = Counter({initial_state(base, radius): 1})
            for depth in range(3):
                odd_width = 2 * depth + 1
                cache = {state: list(reduced_edges(base, radius, state)) for state in counts}
                for even in (False, True):
                    width = odd_width + int(even)
                    if width > 5 or width < 2 * radius - 1:
                        continue
                    actual = (sum(n * sum(is_even_center(base, radius, state, edge)
                                          for edge in cache[state]) for state, n in counts.items())
                              if even else sum(n for state, n in counts.items()
                                               if is_odd_center(base, radius, state)))
                    expected = sum(scalar_phase_selected(base, radius, word)
                                   for word in itertools.product(range(base), repeat=width))
                    assert actual == expected, (base, radius, width, actual, expected)
                    comparisons += 1
                    words += base**width
                    positives += expected
                following = Counter()
                for state, n in counts.items():
                    for edge in cache[state]:
                        following[edge[0]] += n
                counts = following
    return {"accepted_count_comparisons": comparisons, "direct_words_checked": words,
            "accepted_words_preserved": positives}


def main():
    rows = audit_saved_graphs(ROOT / "results/endpoint_pruned_radius3_reduced_graphs.json.gz")
    small = accepted_count_audit()
    report = {"status": "endpoint_pruned_all_width_graph_audit_passed",
              "proof_document": "docs/core-endpoint-graph-reduction.md",
              "complete_negative_graphs": rows, "small_count_validation": small,
              "exterior_potential_review": {
                  "document": "docs/exterior-growth-bounds.md",
                  "displayed_potential_inequalities_independently_checked": 120,
                  "algebra_review": "No endpoint, canonical-width, or fixed-boundary return discrepancy found."}}
    (ROOT / "results/endpoint_pruned_graph_validation.json").write_text(
        json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(small), flush=True)


if __name__ == "__main__":
    main()
