"""Audit the capped period-24 frontier using direct overflow counts.

No lychrelf implementation is imported. A packed Boolean polynomial
relation tracks growth 0..10 directly, independently of reduced costs.
"""

from collections import Counter, defaultdict, deque
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def reverse(value, width):
    result = 0
    for _ in range(width):
        result = 6*result+value % 6
        value //= 6
    return result


def direct_growth_core(vertices, edges, period=24, growth=10):
    vertices = set(vertices)
    incoming, outgoing = {v: [] for v in vertices}, {v: [] for v in vertices}
    for i, edge in enumerate(edges):
        outgoing[edge[0]].append(i)
        incoming[edge[1]].append(i)
    indegree = {v: len(incoming[v]) for v in vertices}
    outdegree = {v: len(outgoing[v]) for v in vertices}
    queue = deque(v for v in vertices if not indegree[v] or not outdegree[v])
    active = set(vertices)
    while queue:
        v = queue.popleft()
        if v not in active:
            continue
        active.remove(v)
        for index in outgoing[v]:
            target = edges[index][1]
            indegree[target] -= 1
            if target in active and indegree[target] == 0:
                queue.append(target)
        for index in incoming[v]:
            source = edges[index][0]
            outdegree[source] -= 1
            if source in active and outdegree[source] == 0:
                queue.append(source)
    edges = [e for e in edges if e[0] in active and e[1] in active]
    ordered = sorted(active)
    n = len(ordered)
    indexes = {v: i for i, v in enumerate(ordered)}
    neighbors = [set() for _ in ordered]
    for source, target, delta, _ in edges:
        neighbors[indexes[source]].add((indexes[target], delta))
    # Block j of n bits represents exactly j overflow steps.
    reachable = [1 << i for i in range(n)]
    mask = (1 << ((growth+1)*n))-1
    for _ in range(period-1):
        following = []
        for choices in neighbors:
            bits = 0
            for target, delta in choices:
                bits |= reachable[target] << (delta*n)
            following.append(bits & mask)
        reachable = following
    kept = {edge for edge in edges
            if edge[2] <= growth and reachable[indexes[edge[1]]]
            & (1 << ((growth-edge[2])*n+indexes[edge[0]]))}
    return {v for edge in kept for v in edge[:2]}, kept, n


def unpack(row):
    states = list(map(tuple, row["states"]))
    edges = {(states[s], states[t], delta, carry) for s, t, delta, carry in row["edges"]}
    return set(states), edges


def main():
    source = ROOT/"results/exterior_block_twenty_four_frontier.json"
    data = json.loads(source.read_text())
    assert (data["base"], data["period"], data["growth"], data["upper_potential_slack"]) == (6, 24, 10, 4)
    assert [row["width"] for row in data["graphs"]] == list(range(1, 33))
    assert data["maximum_certified_common_boundary_width"] == 32
    assert data["arbitrary_boundary_width_decided"] is False
    upper = [[-3, 0, 0, 0, 0], [-2, -2, 0, 0, 0], [-1, -1, -1, 0, 0],
             [-1, 0, -1, -1, 0], [-1, 0, 0, 0, 0], [-2, 0, 0, 0, 0]]
    endpoint_vertices, endpoint_edges = unpack(data["graphs"][0])
    cost = {e: 1-2*e[2]+upper[e[0][0]][e[0][1]-1]-upper[e[1][0]][e[1][1]-1]
            for e in endpoint_edges}
    structure = data["endpoint_defect_structure"]
    assert sorted(set(cost.values())) == structure["retained_costs"] == [0, 1]
    assert {e for e in endpoint_edges if cost[e] == 1} == {
        (tuple(s), tuple(t), d, h) for s, t, d, h in structure["unit_cost_edges"]}
    assert sum(value == 0 for value in cost.values()) == structure["zero_cost_edge_count"] == 24
    # This separate counting recurrence tracks growth directly, as well as
    # the number of positive-cost edges; it does not use a slack budget.
    trace = Counter()
    for start in endpoint_vertices:
        paths = {(start, 0, 0): 1}
        for _ in range(24):
            following = defaultdict(int)
            for edge in endpoint_edges:
                for (state, growth, positive), multiplicity in paths.items():
                    if state == edge[0] and growth+edge[2] <= 10:
                        following[edge[1], growth+edge[2], positive+(cost[edge] > 0)] += multiplicity
            paths = following
        for (state, growth, positive), multiplicity in paths.items():
            if state == start and growth == 10:
                trace[positive] += multiplicity
    assert [{"positive_edges": p, "walks": count} for p, count in sorted(trace.items())] == structure[
        "rooted_labelled_walks_by_positive_edge_count"] == [{"positive_edges": 4, "walks": 6623232}]
    old_states, old_edges = set(), set()
    candidate_count = edge_count = closure_count = 0
    max_trimmed = 0
    for row, closure in zip(data["graphs"], data["constant_bulk_closure"]):
        width, modulus = row["width"], 6**row["width"]
        old_modulus = modulus//6
        if width == 1:
            vertices = {(x, y) for x in range(6) for y in range(1, 6)}
        else:
            vertices = {(x+a*old_modulus, 6*y+z)
                        for x, y in old_states for a in range(6) for z in range(6)}
        edges = set()
        for low, high in vertices:
            bottom = low+reverse(high, width)
            top_base = high+reverse(low, width)
            for carry in (0, 1):
                top = top_base+carry
                delta = int(top >= modulus)
                target = bottom % modulus, top//6 if delta else top
                if target not in vertices:
                    continue
                if width > 1:
                    parent_source = low % old_modulus, high//6
                    parent_target = target[0] % old_modulus, target[1]//6
                    parent_carry = (low//old_modulus+high % 6+carry)//6
                    if (parent_source, parent_target, delta, parent_carry) not in old_edges:
                        continue
                edge = (low, high), target, delta, carry
                a, b = low % 6, high//old_modulus
                c, d = target[0] % 6, target[1]//old_modulus
                assert 1-2*delta+upper[a][b-1]-upper[c][d-1] >= 0
                edges.add(edge)
        assert (len(vertices), len(edges)) == (row["candidate_states"], row["candidate_edges"])
        old_states, old_edges, trimmed = direct_growth_core(vertices, list(edges))
        assert (old_states, old_edges) == unpack(row)
        assert (len(old_states), len(old_edges)) == (row["retained_states"], row["retained_edges"])
        compatible = []
        for s, t, delta, carry in old_edges:
            low_carry = (s[0]+reverse(s[1], width))//modulus
            top = s[1]+reverse(s[0], width)+carry
            for phase, digit in enumerate((1, 2, 4, 3)):
                required_carry = int(digit >= 3)
                new_digit = (2*digit+required_carry) % 6
                if (low_carry == carry == required_carry
                        and (delta == 0 or top % 6 == new_digit)):
                    compatible.append(((s, phase), (t, (phase+1) % 4), delta, carry))
        closure_vertices = {v for edge in compatible for v in edge[:2]}
        closed_vertices, closed_edges, _ = direct_growth_core(closure_vertices, compatible)
        assert closure == {"width": width, "compatible_edges": len(compatible),
                           "retained_states": len(closed_vertices), "retained_edges": len(closed_edges)}
        assert not closed_edges
        candidate_count += len(vertices)
        edge_count += len(edges)
        closure_count += len(compatible)
        max_trimmed = max(max_trimmed, trimmed)
        print(json.dumps({"verified_width": width, "trimmed_states": trimmed,
                          "retained_edges": len(old_edges), "bulk_closures": len(closed_edges)}), flush=True)
    assert data["stop"] == {"requested_width": 33, "reason": "candidate states 310140 exceed cap 300000"}
    assert 36*len(old_states) == 310140 > data["caps"]["max_candidate_states"]
    assert data["caps"] == {"max_width": 33, "max_candidate_states": 300000, "max_cyclic_states": 12000}
    result = {"status": "independently_validated", "source_sha256": sha256(source.read_bytes()).hexdigest(),
              "block_graphs_checked": 32, "candidate_states_checked": candidate_count,
              "candidate_edges_checked": edge_count, "bulk_compatible_edges_checked": closure_count,
              "maximum_degree_trimmed_states": max_trimmed, "closure_cycles_found": 0,
              "rooted_endpoint_labelled_walks": sum(trace.values()),
              "positive_cost_edges_per_endpoint_walk": sorted(trace),
              "growth_verification": "direct overflow counts 0..10; no potential used in reachability",
              "imports_package_implementation": False,
              "arbitrary_boundary_width_decided": False}
    target = ROOT/"results/exterior_block_twenty_four_validation.json"
    target.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
