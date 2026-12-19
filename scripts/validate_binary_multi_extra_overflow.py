#!/usr/bin/env python3
"""Independent arithmetic and complete-reachability pulse certificate audit.

No lychrelf package implementation or producer routine is imported.
"""

from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def scalar_step(width, state, carry):
    modulus = 2**width
    x, y = state
    reverse_x = sum(((x//2**j) % 2)*2**(width-1-j) for j in range(width))
    reverse_y = sum(((y//2**j) % 2)*2**(width-1-j) for j in range(width))
    high_sum = y+reverse_x+carry
    delta = int(high_sum >= modulus)
    return ((x+reverse_y) % modulus, high_sum//(1+delta)), delta


def audit_layer(record, candidates, runs):
    width = record["width"]
    assert [tuple(state) for state in record["states"]] == candidates
    index = {state: i for i, state in enumerate(candidates)}

    @lru_cache(None)
    def pair(state, first):
        result = set()
        for carry0 in (0, 1):
            middle, delta0 = scalar_step(width, state, carry0)
            for carry1 in (0, 1):
                target, delta1 = scalar_step(width, middle, carry1)
                if (delta0, delta1) == (first, 1):
                    result.add(target)
        return result

    expected_edges, closure_count = [], 0
    assert len(record["closures"]) == len(candidates)*len(runs)
    cursor = 0
    for source, state in enumerate(candidates):
        for run in runs:
            saved = record["closures"][cursor]
            cursor += 1
            assert (saved["source"], saved["D_run"]) == (source, run)
            frontier = {state}
            for _ in range(run):
                frontier = {target for middle in frontier for target in pair(middle, 1)}
            assert [tuple(s) for s in saved["after_D"]] == sorted(frontier)
            # A monotone least-fixed-point iteration differs from the
            # producer's work queue and includes every positive A length.
            reached = {target for middle in frontier for target in pair(middle, 0)}
            while True:
                enlarged = reached | {target for middle in reached for target in pair(middle, 0)}
                if enlarged == reached:
                    break
                reached = enlarged
            assert [tuple(s) for s in saved["A_positive_closure"]] == sorted(reached)
            closure_count += len(reached)
            expected_edges.extend((source, index[target], run) for target in reached if target in index)
    expected_edges.sort()
    assert [tuple(edge) for edge in record["edges"]] == expected_edges

    # Independent transitive closure certifies all cycles and the SCC
    # partition; it does not filter to cycles of a prescribed length.
    size = len(candidates)
    reach = [[False]*size for _ in range(size)]
    for source, target, _ in expected_edges:
        reach[source][target] = True
    for middle in range(size):
        for source in range(size):
            if reach[source][middle]:
                for target in range(size):
                    reach[source][target] |= reach[middle][target]
    retained = [i for i in range(size) if reach[i][i]]
    assert record["retained_indices"] == retained
    components = record["components"]
    assert sorted(i for component in components for i in component) == list(range(size))
    membership = {vertex: c for c, component in enumerate(components) for vertex in component}
    assert len(record["component_ranks"]) == len(components)
    for source in range(size):
        for target in range(size):
            equivalent = source == target or (reach[source][target] and reach[target][source])
            assert (membership[source] == membership[target]) == equivalent
    for source, target, _ in expected_edges:
        a, b = membership[source], membership[target]
        if a != b:
            assert record["component_ranks"][a] < record["component_ranks"][b]
    return [candidates[i] for i in retained], {
        "width": width, "candidates": size, "macro_edges": len(expected_edges),
        "closure_states_checked": closure_count, "retained": len(retained)}


def verify_language(record, expected_runs):
    assert tuple(record["D_runs"]) == tuple(expected_runs)
    previous, summaries = [], []
    for offset, layer in enumerate(record["layers"]):
        width = offset+3
        assert layer["width"] == width
        if width == 3:
            candidates = [(x, y) for x in range(0, 8, 2) for y in range(4, 8)]
        else:
            assert previous
            candidates = sorted((x+a*2**(width-1), 2*y+z)
                                for x, y in previous for a in (0, 1) for z in (0, 1))
        previous, summary = audit_layer(layer, candidates, tuple(expected_runs))
        summaries.append(summary)
    assert summaries
    if previous:
        assert record["status"] == "nonempty_at_width_limit"
        assert summaries[-1]["width"] == record["maximum_width"]
    else:
        assert record["status"] == "empty_recurrent_core"
    return previous, summaries


def verify_triple_d():
    """A width-three even-low state cannot support three consecutive D pairs."""
    states = [(x, y) for x in range(0, 8, 2) for y in range(4, 8)]
    for state in states:
        frontier = {state}
        for _ in range(6):
            following = set()
            for source in frontier:
                for carry in (0, 1):
                    target, delta = scalar_step(3, source, carry)
                    if delta == 1:
                        following.add(target)
            frontier = following
        assert not frontier
    return {"width": 3, "even_low_sources": 16, "D_cubed_edges": 0}


def verify_mixed_witness(record):
    assert record["width"] == 7
    word = (1, 1)*2+(0, 1)*4+(1, 1)+(0, 1)
    assert tuple(record["first_word"])+tuple(record["second_word"]) == word
    assert len(record["steps"]) == len(word)
    state = (2, 111)
    for position, (step, delta) in enumerate(zip(record["steps"], word)):
        assert tuple(step["source"]) == state
        carry = step["incoming_high_carry"]
        assert carry in (0, 1)
        target, observed = scalar_step(7, state, carry)
        assert step["overflow"] == observed == delta
        assert tuple(step["target"]) == target
        state = target
        if position == 11:
            assert state == (6, 98)
    assert state == (2, 111)
    return {"width": 7, "steps": len(word), "closed": True,
            "scope": "Formal local cycle; no infinite trajectory claimed."}


def verify_payload(payload):
    assert payload["schema"] == 1
    isolated, isolated_summary = verify_language(payload["isolated_pulses"], (1,))
    assert isolated == [(122, 95)]
    assert isolated_summary[-1]["width"] == 7
    double, double_summary = verify_language(payload["double_pulse_clusters"], (2,))
    assert double == [] and double_summary[-1]["width"] == 7
    alternating, control_summary = verify_language(payload["alternating_positive_control"], (0,))
    assert alternating
    return {"status": "passed", "isolated_pulses": isolated_summary,
            "double_pulse_clusters": double_summary,
            "alternating_positive_control": control_summary,
            "triple_D": verify_triple_d(),
            "mixed_language_counterexample": verify_mixed_witness(payload["mixed_language_counterexample"])}


def main():
    path = ROOT/"results/binary_multi_extra_overflow.json.gz"
    payload = json.loads(gzip.decompress(path.read_bytes()))
    for name, digest in payload["source_sha256"].items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == digest
    report = verify_payload(payload)
    report["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    report["validator_sha256"] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (ROOT/"results/binary_multi_extra_overflow_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
