#!/usr/bin/env python3
"""Independent full-exterior arithmetic audit of flexible visible returns.

No lychrelf implementation, producer boundary map, or SCC routine is imported.
"""
import gzip
import hashlib
import json
from functools import lru_cache
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]


@lru_cache(None)
def reversal(value, width):
    return sum(((value >> bit) & 1) << (width - bit - 1) for bit in range(width))


def reference_walk(gap):
    seed, middle, width, final_middle, final_width = {
        0: (25205638, 311, 11, 905472, 27),
        1: (25171462, 44, 11, 8118000, 28),
    }[gap]
    number = seed
    assert number == (96 << (width + 7)) + (middle << 7) + 6
    rows, carries = [], []
    for _ in range(24 + 2 * gap):
        length = number.bit_length()
        low, high = number % 128, number >> (length - 7)
        following = number + reversal(number, length)
        delta = following.bit_length() - length
        target = (following % 128, following >> (following.bit_length() - 7))
        rows.append(((low, high), target, delta))
        carries.append((following >> (length - 7)) - high - reversal(low, 7))
        assert following != reversal(following, following.bit_length())
        number = following
    assert rows[0][0] == rows[-1][1] == (6, 96)
    assert sum(row[2] for row in rows) == 16 + gap
    assert number == (96 << (final_width + 7)) + (final_middle << 7) + 6
    assert rows[19][1] == (0, 95)
    for i in range(gap):
        assert rows[20 + 2*i][:2] == ((0, 95), (125, 96))
        assert rows[21 + 2*i][:2] == ((125, 96), (0, 95))
    if gap == 0:
        assert [carries[i] for i in (0, 1, 3, 5)] == [1, 1, 1, 1]
    else:
        assert carries[17] == 0
    return tuple(rows)


@lru_cache(None)
def full_block_successors(width, state, row):
    scale, modulus = 1 << width, 1 << (width + 7)
    source, target, expected_overflow = row
    low, high = source[0] + 128 * state[0], source[1] * scale + state[1]
    low_sum = low + reversal(high, width + 7)
    answer = set()
    for central_carry in (0, 1):
        high_sum = high + reversal(low, width + 7) + central_carry
        overflow = int(high_sum >= modulus)
        next_low, next_high = low_sum % modulus, high_sum // (2 if overflow else 1)
        if overflow != expected_overflow or (next_low % 128, next_high // scale) != target:
            continue
        answer.add((next_low // 128, next_high % scale))
    return tuple(sorted(answer))


def independent_targets(width, source, rows):
    current, counts = {source}, [1]
    for row in rows:
        current = {target for state in current for target in full_block_successors(width, state, row)}
        counts.append(len(current))
    return current, counts


def check_components(states, edges, layer):
    count = len(states)
    components, ranks = layer["components"], layer["component_ranks"]
    assert sorted(vertex for component in components for vertex in component) == list(range(count))
    assert all(component for component in components)
    assert len(ranks) == len(components) and all(type(rank) is int and rank >= 0 for rank in ranks)
    membership = {vertex: component for component, vertices in enumerate(components)
                  for vertex in vertices}
    outgoing, incoming = [set() for _ in states], [set() for _ in states]
    for source, target in edges:
        outgoing[source].add(target)
        incoming[target].add(source)
    for index, vertices in enumerate(components):
        for adjacency in (outgoing, incoming):
            found, pending = {vertices[0]}, [vertices[0]]
            while pending:
                source = pending.pop()
                for target in adjacency[source]:
                    if membership[target] == index and target not in found:
                        found.add(target)
                        pending.append(target)
            assert found == set(vertices)
    internal = set()
    condensation = set()
    for source, target in edges:
        a, b = membership[source], membership[target]
        if a == b:
            internal.add((source, target))
        else:
            assert ranks[a] < ranks[b]
            condensation.add((a, b))
    retained = sorted({vertex for edge in internal for vertex in edge})
    assert retained == layer["retained_indices"]
    exact_ranks = [0] * len(components)
    for target in sorted(range(len(components)), key=lambda index: ranks[index]):
        exact_ranks[target] = max([0] + [exact_ranks[source] + 1
                                       for source, dest in condensation if dest == target])
    assert ranks == exact_ranks
    assert max(ranks, default=0) == layer["maximum_component_rank"]
    return membership, internal, condensation



def validate_batch(batch):
    gaps = batch["gaps"]
    assert gaps in ([0], [0, 1])
    final_width = 10 if gaps == [0] else 21
    assert batch["maximum_width"] == final_width and batch["candidate_cap"] == 1000
    assert batch["status"] == "empty_recurrent_core" and batch["frontier"] is None
    assert len(batch["layers"]) == final_width
    walks = [reference_walk(gap) for gap in gaps]
    prior_states, prior_edges = [(0, 0)], {((0, 0), (0, 0))}
    component_data, graph_counts = [], []
    total_candidates = total_edges = phase_states = 0
    for width, layer in enumerate(batch["layers"], 1):
        assert layer["width"] == width
        old_modulus = 1 << (width - 1)
        states = [tuple(state) for state in layer["states"]]
        assert states == sorted((u + a * old_modulus, 2 * v + z)
                               for u, v in prior_states for a in (0, 1) for z in (0, 1))
        assert len(states) <= batch["candidate_cap"]
        index = {state: i for i, state in enumerate(states)}
        expected_edges, counts = set(), []
        for source_index, source in enumerate(states):
            targets, by_gap = set(), []
            for rows in walks:
                reachable, phase_counts = independent_targets(width, source, rows)
                targets.update(reachable)
                by_gap.append(phase_counts)
            counts.append(by_gap)
            for target in targets:
                if target not in index:
                    continue
                projection = ((source[0] % old_modulus, source[1] // 2),
                              (target[0] % old_modulus, target[1] // 2))
                if projection in prior_edges:
                    expected_edges.add((source_index, index[target]))
        edges = [tuple(edge) for edge in layer["edges"]]
        assert len(edges) == len(set(edges)) and set(edges) == expected_edges
        assert counts == layer["phase_reachable_counts_by_gap"]
        membership, internal, condensation = check_components(states, edges, layer)
        component_data.append((membership, condensation))
        prior_states = [states[i] for i in layer["retained_indices"]]
        prior_edges = {(states[a], states[b]) for a, b in internal}
        graph_counts.append([width, len(states), len(edges), len(prior_states)])
        total_candidates += len(states)
        total_edges += len(edges)
        phase_states += sum(sum(row) for source in counts for row in source)
    assert not prior_states
    bound, bounds = 0, []
    for layer, (membership, condensation) in reversed(list(zip(batch["layers"], component_data))):
        assert layer["deeper_path_bound"] == bound
        cyclic = {membership[v] for v in layer["retained_indices"]}
        costs = [bound if i in cyclic else 0 for i in range(len(layer["components"]))]
        values = {}
        for target in sorted(range(len(costs)), key=lambda i: layer["component_ranks"][i]):
            values[target] = costs[target] + max([0] + [values[source] + 1
                for source, dest in condensation if dest == target])
        distances = [values[i] for i in range(len(costs))]
        bound = max(distances, default=0)
        assert distances == layer["condensation_weighted_distances"]
        assert bound == layer["supported_path_bound"]
        bounds.append(bound)
    assert bound == (29 if gaps == [0] else 469)
    initial = (2 * final_width + 15) // 16
    assert batch["uniform_bound"] == {
        "required_middle_width": 2 * final_width, "minimum_growth_per_return": 16,
        "initial_returns_for_disjointness": initial,
        "maximum_returns_after_disjointness": bound,
        "maximum_consecutive_visible_returns": initial + bound}
    return {"gaps": gaps, "graph_counts": graph_counts,
            "supported_bounds_outer_to_inner": list(reversed(bounds)),
            "candidate_states_checked": total_candidates, "return_edges_checked": total_edges,
            "phase_reachable_states_checked_with_multiplicity": phase_states,
            "uniform_bound": batch["uniform_bound"]}


def check_small_initial_controls(claimed):
    """Independent full integers; do not call either middle implementation."""
    walks = {gap: reference_walk(gap) for gap in (0, 1)}
    rows = []
    for width in range(11):
        accepted = {"0": [], "1": []}
        for middle in range(1 << width):
            for gap, walk in walks.items():
                number = (96 << (width + 7)) + (middle << 7) + 6
                for source, target, overflow in walk:
                    length = number.bit_length()
                    assert (number % 128, number >> (length - 7)) == source
                    following = number + reversal(number, length)
                    new_length = following.bit_length()
                    if new_length - length != overflow or (following % 128, following >> (new_length - 7)) != target:
                        break
                    number = following
                else:
                    accepted[str(gap)].append(middle)
        rows.append({"width": width, "accepted_by_gap": accepted})
    assert claimed == {"maximum_initial_width": 10, "initial_middles_checked": 2047,
                       "palindrome_filter_used": False, "rows": rows}
    assert all(not row["accepted_by_gap"]["0"] for row in rows)
    assert [(row["width"], row["accepted_by_gap"]["1"]) for row in rows
            if row["accepted_by_gap"]["1"]] == [(9, [28, 52, 88, 112])]
    return {"initial_middles_checked": 2047, "full_integer_walk_attempts": 4094,
            "zero_gap_successes": 0, "one_gap_successes": [[9, 28], [9, 52], [9, 88], [9, 112]]}


def validate(certificate, check_hashes=True):
    assert certificate["schema"] == "binary-flexible-returns-v1"
    assert certificate["exterior_width"] == 7
    assert not certificate["unbounded_gap_obstruction_asserted"]
    assert not certificate["nonpalindromicity_assumed"]
    if check_hashes:
        for name, expected in certificate["source_hashes"].items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    assert [batch["gaps"] for batch in certificate["batches"]] == [[0], [0, 1]]
    initial_controls = check_small_initial_controls(certificate["small_initial_controls"])
    batches = [validate_batch(batch) for batch in certificate["batches"]]
    for saved, verified, initial in zip(certificate["batches"], batches, (1, 2)):
        broad = verified["uniform_bound"]
        expected = {"initial_returns_for_disjointness": initial,
                    "maximum_returns_after_disjointness": broad["maximum_returns_after_disjointness"],
                    "maximum_consecutive_visible_returns": initial + broad["maximum_returns_after_disjointness"],
                    "uses_complete_initial_width_controls_through": 10}
        assert saved["refined_initial_width_bound"] == expected
        verified["refined_initial_width_bound"] = expected
    return {"status": "passed", "imports_owner_arithmetic": False,
            "batches": batches, "small_initial_controls": initial_controls,
            "actual_nonpalindromic_witness_additions": 50,
            "source_bindings_checked": len(certificate["source_hashes"])}


def main():
    path = ROOT / "results/binary_flexible_returns_certificate.json.gz"
    result = validate(json.loads(gzip.decompress(path.read_bytes())))
    result["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_flexible_returns_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "bounds": [b["refined_initial_width_bound"] for b in result["batches"]],
                      "source_bindings_checked": result["source_bindings_checked"]}))


if __name__ == "__main__":
    main()
