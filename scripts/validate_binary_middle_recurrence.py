#!/usr/bin/env python3
"""Independently check the fixed-return all-middle obstruction.

No lychrelf implementation or producer SCC routine is imported. Full
exterior blocks supply arithmetic; reachability and a condensation rank
verify the recorded components. A separate DAG recurrence verifies bounds.
"""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reversal(value, width):
    return sum(((value >> bit) & 1) << (width - bit - 1)
               for bit in range(width))


def reference_walk():
    old = json.loads((ROOT / "results/binary_return_compatibility_certificate.json").read_text())
    witness = old["whole_return"]
    number = int(witness["initial"])
    rows, controls = [], []
    assert number == 201487878
    for trace in witness["trace"]:
        length = number.bit_length()
        low, high = number % 128, number >> (length - 7)
        assert (low, high) == (trace["source"]["low"], trace["source"]["high"])
        result = number + reversal(number, length)
        total_low = low + reversal(high, 7)
        high_carry = ((result >> (length - 7)) - high - reversal(low, 7))
        overflow = result.bit_length() - length
        top = high + reversal(low, 7) + high_carry
        control = (total_low // 128, high_carry, overflow,
                   top % 2 if overflow else 0)
        assert all(bit in (0, 1) for bit in control)
        assert result == int(trace["number"])
        assert result != reversal(result, result.bit_length())
        target = (result % 128, result >> (result.bit_length() - 7))
        rows.append({"source": (low, high), "target": target,
                     "carry": high_carry, "overflow": overflow})
        controls.append(control)
        number = result
    assert len(rows) == 24 and rows[-1]["target"] == rows[0]["source"] == (6, 96)
    assert sum(row["overflow"] for row in rows) == 16
    assert number == 13194577772550
    return rows, controls


def full_block_successors(width, state, row):
    """Use exterior width 7+width instead of the inward recurrence."""
    scale, block_modulus = 1 << width, 1 << (7 + width)
    low = row["source"][0] + 128 * state[0]
    high = row["source"][1] * scale + state[1]
    low_total = low + reversal(high, 7 + width)
    for carry in (0, 1):
        high_total = high + reversal(low, 7 + width) + carry
        projected_carry = (high_total // scale - row["source"][1]
                           - reversal(row["source"][0], 7))
        if projected_carry != row["carry"]:
            continue
        overflow = int(high_total >= block_modulus)
        next_low = low_total % block_modulus
        next_high = high_total // (2 if overflow else 1)
        assert overflow == row["overflow"]
        assert (next_low % 128, next_high // scale) == row["target"]
        yield (next_low // 128, next_high % scale)


def independent_targets(width, source, rows):
    current, counts = {source}, [1]
    for row in rows:
        following = set()
        for state in current:
            following.update(full_block_successors(width, state, row))
        current = following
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


def check_certificate(certificate, check_hashes=True):
    assert certificate["schema"] == "binary-middle-recurrence-v1"
    assert certificate["exterior_width"] == 7 and certificate["raw_period"] == 24
    assert certificate["growth_per_return"] == 16
    assert certificate["pair_word"] == "DADADD A^6"
    assert certificate["status"] == "empty_recurrent_core" and certificate["frontier"] is None
    assert certificate["maximum_width"] == 10 and certificate["candidate_cap"] == 1000
    if check_hashes:
        for name, digest in certificate["source_hashes"].items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
    rows, controls = reference_walk()
    assert [tuple(control) for control in certificate["controls"]] == controls
    previous_states, previous_edges = [(0, 0)], {((0, 0), (0, 0))}
    component_data, graph_counts = [], []
    total_candidates = total_edges = phase_states = 0
    assert len(certificate["layers"]) == 10
    for width, layer in enumerate(certificate["layers"], 1):
        assert layer["width"] == width
        previous_modulus = 1 << (width - 1)
        expected_states = sorted((low + a * previous_modulus, 2 * high + z)
                                 for low, high in previous_states
                                 for a in (0, 1) for z in (0, 1))
        states = [tuple(state) for state in layer["states"]]
        assert states == expected_states
        index = {state: i for i, state in enumerate(states)}
        expected_edges, counts = set(), []
        for source_index, source in enumerate(states):
            targets, phase_counts = independent_targets(width, source, rows)
            counts.append(phase_counts)
            for target in targets:
                if target not in index:
                    continue
                projected = ((source[0] % previous_modulus, source[1] // 2),
                             (target[0] % previous_modulus, target[1] // 2))
                if projected in previous_edges:
                    expected_edges.add((source_index, index[target]))
        edges = [tuple(edge) for edge in layer["edges"]]
        assert len(edges) == len(set(edges))
        assert set(edges) == expected_edges
        assert counts == layer["phase_reachable_counts"]
        membership, internal, condensation = check_components(states, edges, layer)
        component_data.append((membership, condensation))
        previous_states = [states[i] for i in layer["retained_indices"]]
        previous_edges = {(states[a], states[b]) for a, b in internal}
        total_candidates += len(states)
        total_edges += len(edges)
        phase_states += sum(map(sum, counts))
        graph_counts.append([width, len(states), len(edges), len(previous_states)])
    assert not previous_states
    bound, product = 0, 1
    for layer, (membership, condensation) in reversed(list(zip(certificate["layers"], component_data))):
        assert layer["deeper_path_bound"] == bound
        cyclic = {membership[vertex] for vertex in layer["retained_indices"]}
        costs = [bound if index in cyclic else 0
                 for index in range(len(layer["components"]))]
        distances = []
        # Evaluate the incoming-edge recurrence in verified rank order.
        values = {}
        for target in sorted(range(len(costs)), key=lambda index: layer["component_ranks"][index]):
            values[target] = costs[target] + max(
                [0] + [values[source] + 1 for source, dest in condensation if dest == target])
        distances = [values[index] for index in range(len(costs))]
        bound = max(distances, default=0)
        assert distances == layer["condensation_weighted_distances"]
        assert bound == layer["supported_path_bound"]
        product *= layer["maximum_component_rank"] + 1
    assert certificate["uniform_bound"] == {
        "required_middle_width": 20, "initial_returns_for_disjointness": 2,
        "rank_product": product, "coarse_rank_product_bound": product - 1,
        "maximum_returns_after_disjointness": bound,
        "maximum_consecutive_prescribed_returns": 2 + bound,
    }
    assert bound == 27 and product == 2880
    return {"status": "passed", "graph_counts": graph_counts,
            "candidate_states_checked": total_candidates,
            "return_edges_checked": total_edges,
            "phase_reachable_states_checked_with_multiplicity": phase_states,
            "actual_witness_additions": 24,
            "maximum_returns_after_disjointness": bound,
            "maximum_consecutive_prescribed_returns": 2 + bound,
            "source_bindings_checked": len(certificate.get("source_hashes", {}))}


def main():
    path = ROOT / "results/binary_middle_recurrence_certificate.json"
    certificate = json.loads(path.read_text())
    report = check_certificate(certificate)
    report["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_middle_recurrence_validation.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
