"""Independently reconstruct every capped periodic-boundary graph and DAG rank.

No package implementation is imported. Tarjan SCCs replace the generator's
two-pass SCC routine. Periodic carries are reconstructed from literal
cyclic column equations, and every interface rank inequality is checked.
"""

from collections import defaultdict
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def reverse(value, base, width):
    result = 0
    for _ in range(width):
        result = base*result+value % base
        value //= base
    return result


def positive_edges(edges):
    adjacency = defaultdict(set)
    for s, t, _, _ in edges:
        adjacency[s].add(t)
        adjacency[t]
    index, low, stack, active, component = {}, {}, [], set(), {}
    serial = component_number = 0
    for start in adjacency:
        if start in index:
            continue
        index[start] = low[start] = serial
        serial += 1
        stack.append(start)
        active.add(start)
        frames = [(start, iter(adjacency[start]), None)]
        while frames:
            node, neighbors, parent = frames[-1]
            target = next(neighbors, None)
            if target is not None:
                if target not in index:
                    index[target] = low[target] = serial
                    serial += 1
                    stack.append(target)
                    active.add(target)
                    frames.append((target, iter(adjacency[target]), node))
                elif target in active:
                    low[node] = min(low[node], index[target])
                continue
            frames.pop()
            if low[node] == index[node]:
                while True:
                    member = stack.pop()
                    active.remove(member)
                    component[member] = component_number
                    if member == node:
                        break
                component_number += 1
            if parent is not None:
                low[parent] = min(low[parent], low[node])
    good = {component[s] for s, t, delta, _ in edges if delta and component[s] == component[t]}
    kept = {e for e in edges if component[e[0]] == component[e[1]] and component[e[0]] in good}
    return {v for e in kept for v in e[:2]}, kept


def unpack(row):
    words = list(map(freeze, row["bulk_words"]))
    states = [(words[i], x, y) for i, x, y in row["states"]]
    edges = {(states[s], states[t], delta, (h, c, d)) for s, t, delta, h, c, d in row["edges"]}
    ranks = {states[i]: rank for i, rank in row["interface_ranks"]}
    return set(states), edges, ranks


def literal_carries(base, bulk, outside):
    sums = [a+b for a, b in zip(*bulk)]
    width = len(sums)
    low, high = [], []
    for word in product((0, 1), repeat=width):
        if word[0] == outside[0] and all(0 <= sums[i]+word[i]-base*word[(i+1) % width] < base
                                       for i in range(width)):
            low.append(word)
        if word[0] == outside[1] and all(0 <= sums[i]+word[(i+1) % width]-base*word[i] < base
                                       for i in range(width)):
            high.append(word)
    assert len(low) == len(high) == 1
    return low[0], high[0]


def main():
    path = ROOT/"results/periodic_boundary_synthesis.json.gz"
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    bulk_path = ROOT/"results/periodic_bulk_analysis.json"
    assert sha256(bulk_path.read_bytes()).hexdigest() == data["bulk_source_sha256"]
    bulk_data = json.loads(bulk_path.read_text())
    candidates_checked = edges_checked = ranks_checked = graphs_checked = 0
    frontiers = []
    for profile, bulk_graph in zip(data["profiles"], bulk_data["three_digit_graphs"]):
        base = profile["base"]
        assert base == bulk_graph["base"]
        bulk_edges = [freeze(e) for e in bulk_graph["recurrent_edges"]
                      if any(len(set(word)) > 1 for word in e[0])]
        bulk_states, bulk_edges = positive_edges(bulk_edges)
        bulk_out = defaultdict(list)
        for edge in bulk_edges:
            bulk_out[edge[0]].append(edge)
        old_states, old_edges = set(), set()
        carry_cache = {}
        for row in profile["graphs"]:
            width, modulus = row["width"], base**row["width"]
            old_modulus = modulus//base
            if width == 1:
                candidates = {(bulk, x, y) for bulk in bulk_states for x in range(base) for y in range(1, base)}
            else:
                candidates = {(bulk, x+a*old_modulus, base*y+z)
                              for bulk, x, y in old_states for a in range(base) for z in range(base)}
            edges = set()
            for source in candidates:
                bulk, x, y = source
                bottom = x+reverse(y, base, width)
                top_base = y+reverse(x, base, width)
                for h in (0, 1):
                    top = top_base+h
                    delta = top//modulus
                    block_target = bottom % modulus, top//base if delta else top
                    for _, next_bulk, bulk_delta, outside in bulk_out[bulk]:
                        if bulk_delta != delta:
                            continue
                        target = (next_bulk,)+block_target
                        if target not in candidates:
                            continue
                        if width > 1:
                            projected_source = bulk, x % old_modulus, y//base
                            projected_target = next_bulk, block_target[0] % old_modulus, block_target[1]//base
                            old_h = (x//old_modulus+y % base+h)//base
                            if (projected_source, projected_target, delta, (old_h,)+outside) not in old_edges:
                                continue
                        edges.add((source, target, delta, (h,)+outside))
            old_states, old_edges = positive_edges(edges)
            saved_states, saved_edges, ranks = unpack(row)
            assert old_states == saved_states and old_edges == saved_edges
            assert len(candidates) == row["candidate_states"]
            assert len(old_states) == row["retained_states"] and len(old_edges) == row["retained_edges"]
            compatible = []
            for edge in old_edges:
                s, t, delta, (h, c0, d0) = edge
                bulk, x, y = s
                key = bulk, c0, d0
                if key not in carry_cache:
                    carry_cache[key] = literal_carries(base, bulk, (c0, d0))
                c, d = carry_cache[key]
                r = len(c)
                low_carry = (x+reverse(y, base, width))//modulus
                top = y+reverse(x, base, width)+h
                if (low_carry == c[width % r] and h == d[width % r]
                        and (not delta or top % base == t[0][1][width % r])):
                    compatible.append(edge)
            assert len(compatible) == row["compatible_interface_edges"]
            assert set(ranks) == {v for edge in compatible for v in edge[:2]}
            assert all(ranks[t] > ranks[s] >= 0 for s, t, _, _ in compatible)
            assert max(ranks.values(), default=0) == row["maximum_interface_rank"]
            candidates_checked += len(candidates)
            edges_checked += len(edges)
            ranks_checked += len(compatible)
            graphs_checked += 1
            print(json.dumps({"base": base, "width": width, "interface_rank_checks": len(compatible)}), flush=True)
        frontier = len(profile["graphs"])
        assert profile["common_boundary_width_excluded"] == frontier
        if frontier == 8:
            assert profile["stop"] == {"kind": "requested_width_limit", "completed_width": 8}
        else:
            requested = base*base*len(old_states)
            assert requested > 300000
            assert profile["stop"] == {"kind": "candidate_state_cap", "requested_width": frontier+1,
                                       "reason": f"candidate states {requested} exceed cap 300000"}
        frontiers.append([base, frontier])
    assert frontiers == [[2, 8], [3, 7], [4, 3], [5, 4], [6, 2], [7, 2]]
    result = {"status": "independently_validated_periodic_boundary_exclusions",
              "source_sha256": sha256(path.read_bytes()).hexdigest(),
              "graphs_reconstructed": graphs_checked, "candidate_states_checked": candidates_checked,
              "candidate_edges_checked": edges_checked, "strict_interface_rank_inequalities_checked": ranks_checked,
              "frontiers": frontiers, "imports_package_implementation": False,
              "temporal_period_bound": None, "intervening_word_width_bound": None,
              "arbitrary_exterior_boundary_width_decided": False}
    (ROOT/"results/periodic_boundary_synthesis_validation.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
