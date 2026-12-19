"""Independent cyclic-carry enumeration and complete bulk graph audit."""

from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.periodic_bulk import periodic_carry_outputs


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def literal_outputs(base, sums):
    width = len(sums)
    left, right = [], []
    for carries in product((0, 1), repeat=width):
        low = tuple(sums[i]+carries[i]-base*carries[(i+1) % width] for i in range(width))
        if all(0 <= d < base for d in low):
            left.append((low, carries[0]))
        high = tuple(sums[i]+carries[(i+1) % width]-base*carries[i] for i in range(width))
        if all(0 <= d < base for d in high):
            right.append((high, carries[0]))
    return {(low, high, l, r) for low, l in left for high, r in right}


def recurrent_graph(edges):
    """Iterative Tarjan, independent of the generator's two-pass SCC code."""
    adjacency = {}
    for source, target, _, _ in edges:
        adjacency.setdefault(source, set()).add(target)
        adjacency.setdefault(target, set())
    index, low, stack, on_stack, component = {}, {}, [], set(), {}
    serial = component_number = 0
    for start in adjacency:
        if start in index:
            continue
        index[start] = low[start] = serial
        serial += 1
        stack.append(start)
        on_stack.add(start)
        frames = [(start, iter(adjacency[start]), None)]
        while frames:
            node, neighbors, parent = frames[-1]
            target = next(neighbors, None)
            if target is not None:
                if target not in index:
                    index[target] = low[target] = serial
                    serial += 1
                    stack.append(target)
                    on_stack.add(target)
                    frames.append((target, iter(adjacency[target]), node))
                elif target in on_stack:
                    low[node] = min(low[node], index[target])
                continue
            frames.pop()
            if low[node] == index[node]:
                while True:
                    member = stack.pop()
                    on_stack.remove(member)
                    component[member] = component_number
                    if member == node:
                        break
                component_number += 1
            if parent is not None:
                low[parent] = min(low[parent], low[node])
    retained = {edge for edge in edges if component[edge[0]] == component[edge[1]]}
    return {state for edge in retained for state in edge[:2]}, retained


def literal_graph(base, width):
    words = tuple(product(range(base), repeat=width))
    edges, cache = [], {}
    for low, high in product(words, repeat=2):
        sums = tuple(a+b for a, b in zip(low, high))
        if sums not in cache:
            cache[sums] = literal_outputs(base, sums)
        for left, right, c, d in cache[sums]:
            edges.append(((low, high), (left, right), 0, (c, d)))
            edges.append(((low, high), (left, (right[-1],)+right[:-1]), 1, (c, d)))
    return edges


def main():
    bulk_path = ROOT/"results/periodic_bulk_analysis.json"
    probe_path = ROOT/"results/three_digit_interior_probe.json"
    data, probe = json.loads(bulk_path.read_text()), json.loads(probe_path.read_text())
    assert probe["bulk_source_sha256"] == sha256(bulk_path.read_bytes()).hexdigest()
    carry_checks = 0
    for base in range(2, 13):
        for width in (1, 2, 3):
            for sums in product(range(2*base-1), repeat=width):
                assert literal_outputs(base, sums) == set(periodic_carry_outputs(base, sums))
                carry_checks += 1
    graph_states = graph_edges = 0
    for row in data["two_digit_scope"]:
        base = row["base"]
        edges = literal_graph(base, 2)
        states, recurrent = recurrent_graph(edges)
        modulus, scale = base*base-1, 1
        while modulus % 2 == 0:
            modulus //= 2
            scale *= 2
        constant_extremes = ((0, 0), (base-1, base-1))
        predicted = set(product(constant_extremes, repeat=2))
        for residue in range(scale, base*base-1, scale):
            word = residue % base, residue//base
            predicted.add((word, word))
        assert states == predicted and len(states) == row["recurrent_states"]
        assert len(recurrent) == row["recurrent_edges"] and len(edges) == row["complete_edges"]
        assert all(not delta for (low, high), _, delta, _ in recurrent if len(set(low+high)) > 1
                   and (len(set(low)) > 1 or len(set(high)) > 1))
        graph_states += base**4
        graph_edges += len(edges)
    three_digit = []
    selected_templates = set()
    for graph in data["three_digit_graphs"]:
        base = graph["base"]
        edges = literal_graph(base, 3)
        states, retained = recurrent_graph(edges)
        assert states == set(map(freeze, graph["recurrent_states"]))
        assert retained == set(map(freeze, graph["recurrent_edges"]))
        assert len(edges) == graph["complete_edge_count"]
        joint_edges = []
        for source, target, delta, carries in retained:
            for last, first, h in product(range(base), range(1, base), (0, 1)):
                total = last+first
                overflow = (total+h)//base
                if overflow == delta:
                    endpoint = (total % base, 1 if overflow else total+h)
                    joint_edges.append(((source, (last, first)), (target, endpoint), delta, (carries, h)))
        joint_states, joint_retained = recurrent_graph(joint_edges)
        summary = next(row for row in probe["summaries"] if row["base"] == base)
        assert len(joint_states) == summary["joint_recurrent_states"]
        assert len(joint_retained) == summary["joint_recurrent_edges"]
        for (low, high), (last, first) in joint_states:
            if (len(set(low)) == len(set(high)) == 1 or last not in (0, 1)
                    or first not in (1, base-1)):
                continue
            left, right = high[1:]+high[:1], low[:1]+low[:0:-1]
            for middle in {0, 1, base-2, base-1}:
                selected_templates.add((base, (first, left, middle, right, last)))
        cycle = graph["positive_nonconstant_cycle"]
        saved_cycle = list(map(freeze, cycle["edges"]))
        assert all(edge in retained for edge in saved_cycle)
        assert all(a[1] == b[0] for a, b in zip(saved_cycle, saved_cycle[1:]+saved_cycle[:1]))
        assert sum(e[2] for e in saved_cycle) == cycle["length_growth"] > 0
        three_digit.append({"base": base, "complete_states": base**6, "complete_edges": len(edges),
                            "recurrent_states": len(states), "joint_recurrent_states": len(joint_states)})
    assert selected_templates == {(r["base"], freeze(r["template"])) for r in probe["rows"]}
    report = {"status": "independent_periodic_bulk_and_candidate_selection_audit_passed",
              "source_sha256": {p.name: sha256(p.read_bytes()).hexdigest() for p in (bulk_path, probe_path)},
              "complete_cyclic_carry_words_checked": carry_checks,
              "two_digit_complete_states_checked": graph_states,
              "two_digit_complete_edges_checked": graph_edges,
              "three_digit_graphs_checked": three_digit,
              "exact_joint_selected_templates_checked": len(selected_templates),
              "proof_document": "docs/periodic-bulk-dynamics.md",
              "scope": "Independent cyclic column equations, Tarjan components, joint endpoint constraints, and exact bounded search-input selection. No new infinite numeric orbit is asserted."}
    (ROOT/"results/periodic_bulk_validation.json").write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
