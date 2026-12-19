#!/usr/bin/env python3
"""Independent arithmetic, exhaustive-gap reachability and SCC audit.

No package implementation or generator routine is imported.
"""

import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def scalar_pair(width, state, first):
    modulus = 1 << width

    def step(word, carry):
        x, y = word
        rx = int(format(x, f"0{width}b")[::-1], 2)
        ry = int(format(y, f"0{width}b")[::-1], 2)
        top = y+rx+carry
        delta = int(top >= modulus)
        return ((x+ry) % modulus, top//(1+delta)), delta

    result = set()
    for h0 in (0, 1):
        middle, d0 = step(state, h0)
        for h1 in (0, 1):
            target, d1 = step(middle, h1)
            if (d0, d1) == (first, 1):
                result.add(target)
    return sorted(result)


def audit_components(states, edges, record):
    components, ranks = record["components"], record["component_ranks"]
    assert len(components) == len(ranks)
    assert sorted(i for component in components for i in component) == list(range(len(states)))
    membership = {v: c for c, component in enumerate(components) for v in component}
    outgoing, incoming, internal = [[] for _ in states], [[] for _ in states], []
    for source, target, _ in edges:
        a, b = membership[source], membership[target]
        if a == b:
            outgoing[source].append(target)
            incoming[target].append(source)
            internal.append((source, target))
        else:
            assert ranks[a] < ranks[b]
    for component in components:
        assert component
        for adjacency in (outgoing, incoming):
            seen, pending = {component[0]}, [component[0]]
            while pending:
                for target in adjacency[pending.pop()]:
                    if target not in seen:
                        seen.add(target)
                        pending.append(target)
            assert seen == set(component)
    retained = sorted({i for edge in internal for i in edge})
    assert record["retained_indices"] == retained
    return retained


def audit_layer(record, candidates, phase_runs):
    width = record["width"]
    assert [tuple(state) for state in record["states"]] == candidates
    table, pair_states = {}, set()
    for x, y, first, targets in record["pair_table"]:
        assert x % 2 == 0 and 0 <= x < 1 << width and 1 << (width-1) <= y < 1 << width
        assert first in (0, 1) and (x, y, first) not in table
        actual = scalar_pair(width, (x, y), first)
        assert [tuple(target) for target in targets] == actual
        table[x, y, first] = actual
        pair_states.add((x, y))
    queried = set()

    def pair(state, first):
        key = (*state, first)
        queried.add(key)
        assert key in table
        return table[key]

    index = {state: i for i, state in enumerate(candidates)}
    expected, visits, largest = [], 0, 0
    for source, (phase, x, y) in enumerate(candidates):
        for run in phase_runs[phase]:
            frontier = {(x, y)}
            for _ in range(run):
                frontier = {target for state in frontier for target in pair(state, 1)}
            reached = {target for state in frontier for target in pair(state, 0)}
            pending = list(reached)
            while pending:
                visits += 1
                for target in pair(pending.pop(), 0):
                    if target not in reached:
                        reached.add(target)
                        pending.append(target)
            largest = max(largest, len(reached))
            for tx, ty in reached:
                target = ((phase+1) % len(phase_runs), tx, ty)
                if target in index:
                    expected.append((source, index[target], run))
    expected.sort()
    assert queried == set(table)
    assert [tuple(edge) for edge in record["edges"]] == expected
    retained = audit_components(candidates, expected, record)
    statistics = {"candidate_states": len(candidates), "macro_edges": len(expected),
                  "pair_states": len(pair_states), "pair_evaluations": len(table),
                  "closure_visits": visits, "largest_positive_closure": largest,
                  "retained_states": len(retained)}
    assert record["statistics"] == statistics
    return [candidates[i] for i in retained], {"width": width, **statistics}


def audit_record(record, *, expected_runs, expected_empty):
    phase_runs = [tuple(runs) for runs in record["phase_runs"]]
    assert phase_runs == list(map(tuple, expected_runs))
    previous, summaries = [], []
    for width, layer in enumerate(record["layers"], 3):
        assert layer["width"] == width
        if width == 3:
            candidates = [(p, x, y) for p in range(len(phase_runs))
                          for x in range(0, 8, 2) for y in range(4, 8)]
        else:
            assert previous
            candidates = sorted((p, x+a*2**(width-1), 2*y+z)
                                for p, x, y in previous for a in (0, 1) for z in (0, 1))
        previous, summary = audit_layer(layer, candidates, phase_runs)
        summaries.append(summary)
        for key in ("candidate_states", "macro_edges", "pair_states", "pair_evaluations", "closure_visits"):
            assert summary[key] <= record["caps"][key]
    assert summaries
    if expected_empty:
        assert record["status"] == "empty_recurrent_core" and not previous
        assert record["unexpanded_frontier"] is None
    else:
        assert record["status"] == "nonempty_at_width_limit" and previous
        assert summaries[-1]["width"] == record["maximum_width"]
        assert record["unexpanded_frontier"] == {"width": record["maximum_width"]+1,
                                                  "candidate_states": 4*len(previous)}
    return summaries


def audit_singleton_gap_restriction(layer):
    """At width six, no recurrent singleton macro can contain two A pairs."""
    assert layer["width"] == 6
    states = [tuple(state) for state in layer["states"]]
    index = {state: i for i, state in enumerate(states)}
    table = {(x, y, first): [tuple(target) for target in targets]
             for x, y, first, targets in layer["pair_table"]}
    membership = {v: c for c, component in enumerate(layer["components"]) for v in component}
    retained = set(layer["retained_indices"])
    checked, forbidden = 0, []
    for source in retained:
        phase, x, y = states[source]
        if phase != 0:
            continue
        checked += 1
        frontier = set(table[x, y, 1])
        for _ in range(2):
            frontier = {target for state in frontier for target in table[state[0], state[1], 0]}
        reached, pending = set(frontier), list(frontier)
        while pending:
            state = pending.pop()
            for target in table[state[0], state[1], 0]:
                if target not in reached:
                    reached.add(target)
                    pending.append(target)
        for tx, ty in reached:
            target = index.get((1, tx, ty))
            if target is not None and membership[source] == membership[target]:
                forbidden.append((source, target))
    assert checked == 12 and not forbidden
    return {"width": 6, "recurrent_singleton_sources": checked,
            "recurrent_singleton_edges_with_gap_at_least_two": 0}


def verify_payload(payload):
    assert payload["schema"] == 1
    theorem = audit_record(payload["alternating_clusters"], expected_runs=((1,), (2,)), expected_empty=True)
    assert theorem[-1]["width"] == 27
    control = audit_record(payload["alternating_addition_control"], expected_runs=((0,),), expected_empty=False)
    union = audit_record(payload["unrestricted_union_control"], expected_runs=((1, 2),), expected_empty=False)
    assert union[-1]["retained_states"] == 75 and union[-1]["width"] == 7
    initial = payload["initial_capped_probe"]
    assert initial["status"] == "cap_incomplete" and initial["caps"]["pair_states"] == 20000
    assert initial["unexpanded_frontier"]["cap"] == "pair_states"
    assert initial["unexpanded_frontier"]["width"] == 19
    assert initial["complete_layer_statistics"] == theorem[:16]
    fields = ("candidate_states", "macro_edges", "pair_evaluations", "closure_visits")
    return {"status": "independent_mixed_pulse_language_validation_passed", "theorem_layers": theorem,
            "theorem_totals": {key: sum(row[key] for row in theorem) for key in fields},
            "theorem_peaks": {key: max(row[key] for row in theorem) for key in fields+("pair_states",)},
            "alternating_control_retained": [row["retained_states"] for row in control],
            "unrestricted_union_retained": [row["retained_states"] for row in union],
            "intermediate_singleton_gap_restriction": audit_singleton_gap_restriction(payload["alternating_clusters"]["layers"][3]),
            "initial_cap_scope": "The incomplete width-19 frontier supplies no exclusion; its complete prefix matches the certified retry."}


def main():
    path = ROOT/"results/binary_mixed_pulses.json.gz"
    payload = json.loads(gzip.decompress(path.read_bytes()))
    for source, digest in payload["source_sha256"].items():
        assert hashlib.sha256((ROOT/source).read_bytes()).hexdigest() == digest
    report = verify_payload(payload)
    report["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    report["validator_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (ROOT/"results/binary_mixed_pulses_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({key: value for key, value in report.items() if key != "theorem_layers"}, indent=2))


if __name__ == "__main__":
    main()
