"""Independent local-block and carry-word audit; imports no package code."""

import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def components(count, edges):
    """Iterative Tarjan SCCs, independent of the generator's two-pass DFS."""
    outgoing = [[] for _ in range(count)]
    for source, target, *_ in edges:
        outgoing[source].append(target)
    number, low, active = [-1]*count, [0]*count, [False]*count
    stack, result, counter = [], [], 0
    for root in range(count):
        if number[root] >= 0:
            continue
        number[root] = low[root] = counter
        counter += 1
        active[root] = True
        stack.append(root)
        frames = [(root, iter(outgoing[root]))]
        while frames:
            source, iterator = frames[-1]
            target = next(iterator, None)
            if target is not None:
                if number[target] < 0:
                    number[target] = low[target] = counter
                    counter += 1
                    active[target] = True
                    stack.append(target)
                    frames.append((target, iter(outgoing[target])))
                elif active[target]:
                    low[source] = min(low[source], number[target])
                continue
            frames.pop()
            if frames:
                parent = frames[-1][0]
                low[parent] = min(low[parent], low[source])
            if low[source] == number[source]:
                group = []
                while True:
                    vertex = stack.pop()
                    active[vertex] = False
                    group.append(vertex)
                    if vertex == source:
                        break
                result.append(group)
    return result


def retain_cycles(states, edges):
    states = sorted(states)
    indexes = {state: i for i, state in enumerate(states)}
    groups = components(len(states), [(indexes[s], indexes[t]) for s, t, *_ in edges])
    labels = {states[v]: i for i, group in enumerate(groups) for v in group}
    kept = sorted(e for e in edges if labels[e[0]] == labels[e[1]])
    return sorted({v for edge in kept for v in edge[:2]}), kept


def direct_bulk(base):
    words = list(product(range(base), repeat=3))
    states = list(product(words, repeat=2))
    indexes = {state: i for i, state in enumerate(states)}
    carry_words = list(product((0, 1), repeat=3))
    cache, edges = {}, []
    for index, (left, right) in enumerate(states):
        sums = tuple(a+b for a, b in zip(left, right))
        if sums not in cache:
            low_outputs, high_outputs = [], []
            for carries in carry_words:
                low_digits = tuple(sums[i]+carries[i]-base*carries[(i+1) % 3] for i in range(3))
                if all(0 <= digit < base for digit in low_digits):
                    low_outputs.append((low_digits, carries[0]))
                high_digits = tuple(sums[i]+carries[(i+1) % 3]-base*carries[i] for i in range(3))
                if all(0 <= digit < base for digit in high_digits):
                    high_outputs.append((high_digits, carries[0]))
            cache[sums] = [(low, high, c, d) for low, c in low_outputs for high, d in high_outputs]
        for low, high, c, d in cache[sums]:
            for delta in (0, 1):
                target = low, high if not delta else (high[2], high[0], high[1])
                edges.append((index, indexes[target], delta, (c, d)))
    groups = components(len(states), edges)
    membership = {v: i for i, group in enumerate(groups) for v in group}
    internal = [[] for _ in groups]
    for edge in edges:
        if membership[edge[0]] == membership[edge[1]]:
            internal[membership[edge[0]]].append(edge)
    result = []
    for group, kept in zip(groups, internal):
        if not any(e[2] for e in kept):
            continue
        if all(len(set(word)) == 1 for word in states[group[0]]):
            continue
        result.append({"states": sorted(states[v] for v in group),
                       "edges": sorted((states[s], states[t], delta, label) for s, t, delta, label in kept)})
    result.sort(key=lambda row: row["states"][0])
    return result, len(states), len(edges), len(cache)


def reverse(value, base, width):
    digits = []
    for _ in range(width):
        value, digit = divmod(value, base)
        digits.append(digit)
    result = 0
    for digit in digits:
        result = result*base+digit
    return result


def transition(base, width, state, carry):
    low, high = state
    low_total = low+reverse(high, base, width)
    high_total = high+reverse(low, base, width)+carry
    delta = int(high_total >= base**width)
    target = low_total % base**width, high_total//base if delta else high_total
    return state, target, delta, carry


def direct_exterior_layers(base, maximum):
    states = [(x, y) for x in range(base) for y in range(1, base)]
    edges = [transition(base, 1, state, carry) for state in states for carry in (0, 1)]
    candidate_count, edge_count = len(states), len(edges)
    states, edges = retain_cycles(states, edges)
    layers = [(states, edges)]
    for width in range(2, maximum+1):
        old_scale = base**(width-1)
        candidates = sorted((x+a*old_scale, base*y+z)
                            for x, y in states for a in range(base) for z in range(base))
        candidate_set, previous, new_edges = set(candidates), set(edges), []
        for source in candidates:
            for carry in (0, 1):
                edge = transition(base, width, source, carry)
                _, target, delta, _ = edge
                low_extra, high_extra = source[0]//old_scale, source[1] % base
                projected_carry = (low_extra+high_extra+carry)//base
                projected = ((source[0] % old_scale, source[1]//base),
                             (target[0] % old_scale, target[1]//base), delta, projected_carry)
                if target in candidate_set and projected in previous:
                    new_edges.append(edge)
        candidate_count += len(candidates)
        edge_count += len(new_edges)
        states, edges = retain_cycles(candidates, new_edges)
        layers.append((states, edges))
    return layers, candidate_count, edge_count


def main():
    path = ROOT/"results/periodic_local_obstructions.json.gz"
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    totals = {"complete_bulk_states": 0, "complete_bulk_edges": 0, "cyclic_sum_words": 0,
              "exterior_candidate_states": 0, "exterior_candidate_edges": 0,
              "product_vertices": 0, "strict_product_rank_inequalities": 0,
              "excluded_components": 0, "excluded_bulk_states": 0}
    for profile in data["profiles"]:
        base = profile["base"]
        bulk, state_count, edge_count, sum_count = direct_bulk(base)
        totals["complete_bulk_states"] += state_count
        totals["complete_bulk_edges"] += edge_count
        totals["cyclic_sum_words"] += sum_count
        assert len(bulk) == profile["positive_nonconstant_components"]
        assert sum(len(c["states"]) for c in bulk) == profile["positive_nonconstant_bulk_states"]
        layers, candidate_count, exterior_edges = direct_exterior_layers(base, len(profile["exterior_layers"]))
        totals["exterior_candidate_states"] += candidate_count
        totals["exterior_candidate_edges"] += exterior_edges
        for stored, (vertices, edges) in zip(profile["exterior_layers"], layers):
            assert freeze(stored["states"]) == tuple(vertices)
            assert freeze(stored["edges"]) == tuple(edges)
        for certificate in profile["excluded_components"]:
            component = bulk[certificate["component_index"]]
            assert freeze(certificate["bulk_states"]) == tuple(component["states"])
            assert freeze(certificate["bulk_edges"]) == tuple(component["edges"])
            exterior_states, exterior_edges = layers[certificate["local_width"]-1]
            si = {s: i for i, s in enumerate(component["states"])}
            ei = {s: i for i, s in enumerate(exterior_states)}
            count = len(exterior_states)
            pairs = {(si[s]*count+ei[x], si[t]*count+ei[y], delta)
                     for s, t, delta, _ in component["edges"]
                     for x, y, other_delta, _ in exterior_edges if delta == other_delta}
            ranks = certificate["ranks"]
            assert len(ranks) == len(component["states"])*count == certificate["product_vertices"]
            assert len(pairs) == certificate["product_edges"]
            assert min(ranks) == 0 and max(ranks) == certificate["maximum_rank"]
            assert all(isinstance(rank, int) for rank in ranks)
            for source, target, _ in pairs:
                assert ranks[target] > ranks[source]
            totals["product_vertices"] += len(ranks)
            totals["strict_product_rank_inequalities"] += len(pairs)
            totals["excluded_components"] += 1
            totals["excluded_bulk_states"] += len(component["states"])
        print(json.dumps({"base": base, "bulk_components_regenerated": len(bulk),
                          "exclusions_checked": len(profile["excluded_components"])}), flush=True)
    alternating = []
    for row in data["alternating_overflow_obstructions"]:
        base, width = row["base"], row["local_width"]
        scale = base**width
        states = [(phase, low, high) for phase in (0, 1) for low in range(scale)
                  for high in range(base**(width-1), scale)]
        indexes = {state: i for i, state in enumerate(states)}
        edges = set()
        for index, (phase, low, high) in enumerate(states):
            for carry in (0, 1):
                _, (low1, high1), delta, _ = transition(base, width, (low, high), carry)
                if delta == phase:
                    edges.add((index, indexes[1-phase, low1, high1], delta))
        ranks = row["ranks"]
        assert len(ranks) == len(states) == row["vertices"]
        assert len(edges) == row["edges"]
        assert min(ranks) == 0 and max(ranks) == row["maximum_alternating_steps"]
        for source, target, _ in edges:
            assert ranks[target] > ranks[source]
        alternating.append({"base": base, "local_width": width,
                            "vertices": len(states), "rank_inequalities": len(edges),
                            "maximum_alternating_steps": max(ranks)})
    result = {"status": "independent_arbitrary_boundary_component_exclusions_passed",
              "source_sha256": sha256(path.read_bytes()).hexdigest(),
              "imports_package_implementation": False, **totals,
              "alternating_overflow_checks": alternating,
              "scope": "All listed local product edges verified; no interface or total-boundary-width assumption."}
    (ROOT/"results/periodic_local_obstructions_validation.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
