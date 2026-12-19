#!/usr/bin/env python3
"""Validate all arithmetic, SCC witnesses, and schedule coverage independently.

No package implementation is imported. Strong connectivity is checked by
two direct graph traversals per claimed component; strict component ranks
exclude hidden cycles between components.
"""

import gzip
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def immutable(value):
    return tuple(immutable(item) for item in value) if isinstance(value, list) else value


def independent_schedules(maximum):
    result = set()
    for period in range(1, maximum+1):
        for word in itertools.product((0, 1), repeat=period):
            if not any(all(word[t % period] for t in range(parity, 2*period, 2))
                       for parity in (0, 1)):
                continue
            if any(all(word[t] == word[t % d] for t in range(period))
                   for d in range(1, period) if period % d == 0):
                continue
            if period == 2 and word in ((0, 1), (1, 0)):
                continue
            result.add(min(word[t:]+word[:t] for t in range(period)))
    return result


def scalar_transition(width, state, carry):
    phase, low, high = state
    low_digits = [(low >> j) & 1 for j in range(width)]
    high_digits = [(high >> j) & 1 for j in range(width)]
    reverse_low = sum(bit << (width-1-j) for j, bit in enumerate(low_digits))
    reverse_high = sum(bit << (width-1-j) for j, bit in enumerate(high_digits))
    bottom, top = low+reverse_high, high+reverse_low+carry
    overflow = int(top.bit_length() > width)
    return bottom & ((1 << width)-1), top >> overflow, overflow


def verify_layer(word, layer, previous_states, previous_edges):
    width, period = layer["width"], len(word)
    if width == 1:
        candidates = [(phase, low, 1) for phase in range(period) for low in (0, 1)]
    else:
        candidates = sorted((phase, low+(a << (width-1)), (high << 1)+z)
                            for phase, low, high in previous_states
                            for a, z in itertools.product((0, 1), repeat=2))
    assert layer["states"] == candidates
    positions = {state: index for index, state in enumerate(candidates)}
    expected = []
    for source, state in enumerate(candidates):
        phase, low, high = state
        for carry in (0, 1):
            next_low, next_high, overflow = scalar_transition(width, state, carry)
            target = ((phase+1) % period, next_low, next_high)
            if overflow != word[phase] or target not in positions:
                continue
            if width > 1:
                old_mask = (1 << (width-1))-1
                parent = ((phase, low & old_mask, high >> 1),
                          ((phase+1) % period, next_low & old_mask, next_high >> 1),
                          overflow, ((low >> (width-1))+(high & 1)+carry) >> 1)
                if parent not in previous_edges:
                    continue
            expected.append((source, positions[target], overflow, carry))
    assert layer["edges"] == expected
    components, ranks = layer["components"], layer["component_ranks"]
    assert len(components) == len(ranks)
    assert sorted(vertex for component in components for vertex in component) == list(range(len(candidates)))
    membership = {vertex: index for index, component in enumerate(components) for vertex in component}
    forward = [[] for _ in candidates]
    reverse = [[] for _ in candidates]
    retained_edges = []
    for source, target, delta, carry in expected:
        a, b = membership[source], membership[target]
        if a == b:
            forward[source].append(target)
            reverse[target].append(source)
            retained_edges.append((source, target, delta, carry))
        else:
            assert ranks[a] < ranks[b]
    for component in components:
        assert component
        for adjacency in (forward, reverse):
            reached, stack = {component[0]}, [component[0]]
            while stack:
                for target in adjacency[stack.pop()]:
                    if target not in reached:
                        reached.add(target)
                        stack.append(target)
            assert reached == set(component)
    retained = sorted({vertex for edge in retained_edges for vertex in edge[:2]})
    assert retained == layer["retained_indices"]
    return ([candidates[index] for index in retained],
            {(candidates[s], candidates[t], delta, carry) for s, t, delta, carry in retained_edges})


def verify_record(record, *, expected_empty):
    word = record["overflow"]
    assert record["schedule_period"] == len(word)
    states, edges = [], set()
    for width, layer in enumerate(record["layers"], 1):
        assert layer["width"] == width
        states, edges = verify_layer(word, layer, states, edges)
        if width < len(record["layers"]):
            assert states
    if expected_empty:
        assert not states and record["status"] == "empty_recurrent_core"
        assert record["unexpanded_frontier"] is None
    else:
        assert states and record["status"] == "width_cap"
        assert len(record["layers"]) == record["maximum_width"]
        assert record["unexpanded_frontier"] == {"width": len(record["layers"])+1,
                                                   "candidate_states": 4*len(states)}
    return (sum(len(layer["states"]) for layer in record["layers"]),
            sum(len(layer["edges"]) for layer in record["layers"]))


def main():
    path = ROOT/"results/binary_overflow_schedules.json.gz"
    payload = json.loads(gzip.decompress(path.read_bytes()))
    for name, digest in payload["source_sha256"].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest
    maximum = payload["maximum_primitive_period"]
    observed = {tuple(record["overflow"]) for record in payload["schedules"]}
    assert len(observed) == len(payload["schedules"])
    assert observed == independent_schedules(maximum)
    vertices, edges = 0, 0
    for record in payload["schedules"]:
        record["overflow"] = tuple(record["overflow"])
        for layer in record["layers"]:
            layer["states"] = [tuple(state) for state in layer["states"]]
            layer["edges"] = [tuple(edge) for edge in layer["edges"]]
        n, e = verify_record(record, expected_empty=True)
        vertices += n
        edges += e
    control = payload["alternating_control"]
    control["overflow"] = tuple(control["overflow"])
    for layer in control["layers"]:
        layer["states"] = [tuple(state) for state in layer["states"]]
        layer["edges"] = [tuple(edge) for edge in layer["edges"]]
    control_vertices, control_edges = verify_record(control, expected_empty=False)
    report = {"status": "passed", "schedules": len(observed),
              "maximum_primitive_period": maximum,
              "candidate_states_checked": vertices, "candidate_edges_checked": edges,
              "positive_control_states_checked": control_vertices,
              "positive_control_edges_checked": control_edges,
              "coverage_method": "All binary words through the requested period; parity tested over two repeated periods.",
              "scc_method": "Independent forward/reverse connectivity checks and strict condensation ranks.",
              "certificate_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
              "validator_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
    (ROOT/"results/binary_overflow_schedule_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
