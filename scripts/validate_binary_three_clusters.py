"""Independent finite-state audit of the three-cluster normal-form theorem.

The producer and package transition/SCC routines are not imported. The
frozen independent scalar/macro checker supplies a second representation.
"""

from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.validate_binary_mixed_pulses import audit_record, scalar_pair


def control_graph(singleton_gaps, minimum_double_gap):
    assert singleton_gaps in ("positive", "one")
    assert type(minimum_double_gap) is int and minimum_double_gap >= 1
    chains = [[1], [1], [1, 1]+[0]*(minimum_double_gap-1)]
    vertices, edges = [], []
    for phase, chain in enumerate(chains):
        vertices += [(phase, stage) for stage in range(len(chain)+1)]
        edges += [((phase, stage), (phase, stage+1), first)
                  for stage, first in enumerate(chain)]
        end = phase, len(chain)
        edges.append((end, ((phase+1) % 3, 0), 0))
        if phase == 2 or singleton_gaps == "positive":
            edges.append((end, end, 0))
    return vertices, sorted(edges)


def check_components(states, edges, layer):
    components, ranks = layer["components"], layer["component_ranks"]
    assert len(components) == len(ranks)
    assert sorted(v for component in components for v in component) == list(range(len(states)))
    membership = {v: c for c, component in enumerate(components) for v in component}
    forward, backward = [[] for _ in states], [[] for _ in states]
    cyclic = set()
    for source, target, _ in edges:
        a, b = membership[source], membership[target]
        if a != b:
            assert ranks[a] < ranks[b]
        else:
            forward[source].append(target)
            backward[target].append(source)
            cyclic.update((source, target))
    for component in components:
        assert component
        for adjacency in (forward, backward):
            reached, pending = {component[0]}, [component[0]]
            while pending:
                for target in adjacency[pending.pop()]:
                    if target not in reached:
                        reached.add(target)
                        pending.append(target)
            assert reached == set(component)
    accepted_components = {membership[v] for v in cyclic if states[v][1] == 0}
    retained = sorted(v for c in accepted_components for v in components[c])
    assert layer["retained_indices"] == retained
    return membership, cyclic, accepted_components, retained


def audit_product_record(record):
    assert record["cluster_order"] == [1, 1, 2]
    control_nodes, control_edges = control_graph(record["singleton_gaps"], record["minimum_double_gap"])
    assert list(map(tuple, record["control_nodes"])) == control_nodes
    assert [(tuple(s), tuple(t), first) for s, t, first in record["control_edges"]] == control_edges
    previous, previous_edges, summaries, boundary_sets = [], set(), [], []
    for width, layer in enumerate(record["layers"], 3):
        assert layer["width"] == width
        modulus = 1 << (width-1)
        candidates = ([(p, stage, x, y) for p, stage in control_nodes
                       for x in range(0, 8, 2) for y in range(4, 8)] if width == 3 else
                      sorted((p, stage, x+a*modulus, 2*y+z)
                             for p, stage, x, y in previous for a in (0, 1) for z in (0, 1)))
        assert list(map(tuple, layer["states"])) == candidates
        indexes = {s: i for i, s in enumerate(candidates)}
        table = {}
        for x, y, first, targets in layer["pair_table"]:
            assert x % 2 == 0 and 0 <= x < 2*modulus and modulus <= y < 2*modulus
            assert first in (0, 1) and (x, y, first) not in table
            actual = scalar_pair(width, (x, y), first)
            assert list(map(tuple, targets)) == actual
            table[x, y, first] = actual
        queried, edges = set(), []
        for source, (p, stage, x, y) in enumerate(candidates):
            for control_source, (q, target_stage), first in control_edges:
                if control_source != (p, stage):
                    continue
                key = x, y, first
                queried.add(key)
                assert key in table
                for tx, ty in table[key]:
                    target = indexes.get((q, target_stage, tx, ty))
                    if target is None:
                        continue
                    projected = ((p, stage, x % modulus, y//2),
                                 (q, target_stage, tx % modulus, ty//2), first)
                    if width == 3 or projected in previous_edges:
                        edges.append((source, target, first))
        edges.sort()
        assert queried == set(table)
        assert list(map(tuple, layer["edges"])) == edges
        membership, cyclic, accepted, retained = check_components(candidates, edges, layer)
        kept = set(retained)
        statistics = {"candidate_states": len(candidates), "graph_edges": len(edges),
                      "pair_evaluations": len(table), "retained_states": len(retained),
                      "retained_boundary_states": sum(candidates[v][1] == 0 for v in retained),
                      "recurrent_cluster_components": len(accepted),
                      "pure_gap_cyclic_states_discarded": len(cyclic-kept)}
        assert layer["statistics"] == statistics
        for key in ("candidate_states", "graph_edges", "pair_evaluations"):
            assert statistics[key] <= record["caps"][key]
        previous = [candidates[v] for v in retained]
        previous_edges = {(candidates[s], candidates[t], first) for s, t, first in edges
                          if s in kept and membership[s] == membership[t]}
        summaries.append({"width": width, **statistics})
        boundary_sets.append({(p, x, y) for p, stage, x, y in previous if stage == 0})
    assert summaries and previous
    assert record["status"] == "nonempty_at_width_limit"
    assert summaries[-1]["width"] == record["maximum_width"]
    assert record["unexpanded_frontier"] == {"width": record["maximum_width"]+1,
                                              "candidate_states": 4*len(previous)}
    return summaries, boundary_sets


def gap_classification(layer):
    """Classify recurrent macro edges for one, two, three, or >=2 A pairs."""
    states = list(map(tuple, layer["states"]))
    indexes = {s: i for i, s in enumerate(states)}
    table = {(x, y, first): list(map(tuple, targets))
             for x, y, first, targets in layer["pair_table"]}
    membership = {v: c for c, component in enumerate(layer["components"]) for v in component}
    rows = [Counter() for _ in range(3)]

    def image(frontier, first):
        return {target for x, y in frontier for target in table[x, y, first]}

    for source in layer["retained_indices"]:
        p, x, y = states[source]
        rows[p]["sources"] += 1
        frontier = {(x, y)}
        for _ in range((1, 1, 2)[p]):
            frontier = image(frontier, 1)
        first, second, third = image(frontier, 0), set(), set()
        second = image(first, 0)
        third = image(second, 0)
        closure, pending = set(second), list(second)
        while pending:
            for target in image({pending.pop()}, 0):
                if target not in closure:
                    closure.add(target)
                    pending.append(target)
        for label, targets in (("gap_one_edges", first), ("gap_two_edges", second),
                               ("gap_three_edges", third), ("gap_at_least_two_edges", closure)):
            for tx, ty in targets:
                target = indexes.get(((p+1) % 3, tx, ty))
                if target is not None and membership[source] == membership[target]:
                    rows[p][label] += 1
            rows[p][label] += 0
    return {"width": layer["width"], "phases": [dict(row) for row in rows]}


def fixed_boundary_prefixes(states, width):
    records = []
    expected = ((8, 6, 8, 192), (7, 54, 7, 108), (7, 126, 7, 127))
    for phase, (low_bits, low_value, high_bits, high_value) in enumerate(expected):
        pairs = [(x, y) for p, x, y in states if p == phase]
        assert pairs
        assert {x % (1 << low_bits) for x, _ in pairs} == {low_value}
        assert {y >> (width-high_bits) for _, y in pairs} == {high_value}
        assert len({x % (1 << (low_bits+1)) for x, _ in pairs}) == 2
        assert len({y >> (width-high_bits-1) for _, y in pairs}) == 2
        records.append({"phase": phase, "sources": len(pairs), "low_bits": low_bits,
                        "low_value": low_value, "high_bits": high_bits, "high_value": high_value})
    return {"width": width, "phases": records,
            "scope": "Longest common prefixes of the saved recurrent boundary sets, not all-width unique states."}


def verify_payload(payload):
    assert payload["schema"] == 1
    macro = payload["unrestricted_macro_prefix"]
    macro_summaries = audit_record(macro, expected_runs=((1,), (1,), (2,)), expected_empty=False)
    product = payload["unrestricted_product_prefix"]
    assert product["singleton_gaps"] == "positive" and product["minimum_double_gap"] == 1
    product_summaries, boundaries = audit_product_record(product)
    assert macro["maximum_width"] == product["maximum_width"] == 15
    assert len(macro_summaries) == len(product_summaries) == 13
    for layer, boundary in zip(macro["layers"], boundaries):
        assert {tuple(layer["states"][v]) for v in layer["retained_indices"]} == boundary
    early = gap_classification(macro["layers"][3])
    normal = gap_classification(macro["layers"][11])
    assert early["width"] == 6 and early["phases"][1]["sources"] == 13
    assert early["phases"][1]["gap_at_least_two_edges"] == 0
    assert normal["width"] == 14
    assert [row["sources"] for row in normal["phases"]] == [119, 146, 241]
    assert all(normal["phases"][p]["gap_at_least_two_edges"] == 0 for p in (0, 1))
    assert all(normal["phases"][2][name] == 0
               for name in ("gap_one_edges", "gap_two_edges", "gap_three_edges"))
    normalized = payload["normalized_product_control"]
    assert normalized["singleton_gaps"] == "one" and normalized["minimum_double_gap"] == 4
    normalized_summaries, normalized_boundaries = audit_product_record(normalized)
    assert normalized["maximum_width"] == 15
    assert normalized_boundaries[-2:] == boundaries[-2:]
    prefix = fixed_boundary_prefixes(boundaries[-1], 15)
    assert product_summaries[0]["pure_gap_cyclic_states_discarded"] == 2
    fields = ("candidate_states", "graph_edges", "pair_evaluations")
    return {"status": "independent_three_cluster_normal_form_validation_passed",
            "macro_product_boundary_equalities": len(boundaries),
            "unrestricted_product_layers": product_summaries,
            "product_totals": {key: sum(row[key] for row in product_summaries) for key in fields},
            "early_second_singleton_restriction": early,
            "normal_form_gap_restrictions": normal, "forced_boundary_prefixes": prefix,
            "normalized_control_boundary_equalities": [14, 15],
            "normalized_control_last_layer": normalized_summaries[-1],
            "pure_gap_components_are_not_cluster_cycles_control": 2,
            "conclusion": "Every hypothetical infinite (1,1,2) cluster tail eventually has singleton gaps one and double gaps at least four, with the stated fixed exterior prefixes.",
            "scope": "A necessary-condition theorem for arbitrary gaps. The recurrent graph is nonempty; neither a full language exclusion nor an infinite compatible trajectory is certified."}


def main():
    certificate = ROOT/"results/binary_three_cluster_certificate.json.gz"
    payload = json.loads(gzip.decompress(certificate.read_bytes()))
    for relative, expected in payload["source_sha256"].items():
        assert sha256((ROOT/relative).read_bytes()).hexdigest() == expected
    result = verify_payload(payload)
    result["certificate_sha256"] = sha256(certificate.read_bytes()).hexdigest()
    result["validator_sha256"] = sha256(Path(__file__).read_bytes()).hexdigest()
    (ROOT/"results/binary_three_cluster_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: v for k, v in result.items() if k != "unrestricted_product_layers"}, indent=2))


if __name__ == "__main__":
    main()
