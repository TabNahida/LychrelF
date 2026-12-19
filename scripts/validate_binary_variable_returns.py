#!/usr/bin/env python3
"""Independent block-arithmetic validation of variable-gap certificates.

This imports a frozen independent checker, never owner package arithmetic.
The new closure check uses complete reachability with no bound on gap length.
"""

from fractions import Fraction
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "frozen_middle_validator", ROOT / "scripts/validate_binary_middle_recurrence.py")
BASE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(BASE)


def reference_parts():
    rows, controls = BASE.reference_walk()
    loop = [{"source": (0, 95), "target": (125, 96), "overflow": 0, "carry": 1},
            {"source": (125, 96), "target": (0, 95), "overflow": 1, "carry": 0}]
    for row in loop:
        x, y = row["source"]
        low = (x + BASE.reversal(y, 7)) % 128
        high = y + BASE.reversal(x, 7) + row["carry"]
        assert (low, high // (2 if row["overflow"] else 1)) == row["target"]
    return (rows[:20], loop, rows[20:]), {
        "prefix": controls[:20], "loop": [(0, 1, 0, 0), (1, 0, 1, 1)],
        "suffix": controls[20:]}


def direct_image(width, states, rows):
    current = set(states)
    for row in rows:
        current = {target for source in current
                   for target in BASE.full_block_successors(width, source, row)}
    return current


def unpack_and_check_table(width, packed, loop):
    table = {tuple(row["source"]): {tuple(target) for target in row["targets"]}
             for row in packed}
    assert len(table) == len(packed)
    for source, targets in table.items():
        assert targets == direct_image(width, {source}, loop)
    return table


def reachability(initial, table):
    seen, pending = set(initial), list(initial)
    while pending:
        source = pending.pop()
        assert source in table, "a required loop-source row is missing"
        for target in table[source]:
            if target not in seen:
                seen.add(target)
                pending.append(target)
    return seen


def needs_more_than_cap(width, sources, parts, cap):
    prefix, loop, _ = parts
    evaluated = {}
    for source in sources:
        initial = direct_image(width, {source}, prefix)
        seen, pending = set(initial), list(initial)
        while pending:
            state = pending.pop()
            if state not in evaluated:
                if len(evaluated) == cap:
                    return True
                evaluated[state] = direct_image(width, {state}, loop)
            for target in evaluated[state] - seen:
                seen.add(target)
                pending.append(target)
    return False


def check_lifts(result, parts):
    assert result["maximum_width"] == 12
    assert result["candidate_cap"] == result["loop_state_cap"] == 1000
    assert result["status"] == "loop_state_cap_incomplete"
    prefix, loop, suffix = parts
    previous_states, previous_edges = [(0, 0)], {((0, 0), (0, 0))}
    counts = []
    assert len(result["layers"]) == 8
    for width, layer in enumerate(result["layers"], 1):
        assert layer["width"] == width
        scale = 1 << (width - 1)
        expected = sorted((u + a * scale, 2 * v + z)
                          for u, v in previous_states
                          for a in (0, 1) for z in (0, 1))
        states = [tuple(state) for state in layer["states"]]
        assert states == expected
        index = {state: i for i, state in enumerate(states)}
        table = unpack_and_check_table(width, layer["loop_table"], loop)
        used, edges, image_counts = set(), set(), []
        for source_index, source in enumerate(states):
            initial = direct_image(width, {source}, prefix)
            closure = reachability(initial, table)
            used.update(closure)
            targets = direct_image(width, closure, suffix)
            image_counts.append([len(initial), len(closure), len(targets)])
            for target in targets:
                projected = ((source[0] % scale, source[1] // 2),
                             (target[0] % scale, target[1] // 2))
                if target in index and projected in previous_edges:
                    edges.add((source_index, index[target]))
        assert used == set(table)
        assert image_counts == layer["source_image_counts"]
        assert edges == {tuple(edge) for edge in layer["edges"]}
        assert len(edges) == len(layer["edges"])
        checked_layer = dict(layer, maximum_component_rank=max(layer["component_ranks"]))
        _, internal, _ = BASE.check_components(states, sorted(edges), checked_layer)
        assert (index[(0, 0)], index[(0, 0)]) in internal
        previous_states = [states[i] for i in layer["retained_indices"]]
        previous_edges = {(states[a], states[b]) for a, b in internal}
        counts.append([width, len(states), len(edges), len(previous_states), len(table)])
    candidates = [(u + a * 256, 2 * v + z) for u, v in previous_states
                  for a in (0, 1) for z in (0, 1)]
    assert len(candidates) == 280
    assert needs_more_than_cap(9, candidates, parts, 1000)
    assert result["frontier"] == {
        "width": 9, "candidate_states": 280, "evaluated_loop_sources": 1000,
        "required_loop_sources_at_least": 1001, "partial_layer_discarded": True}
    return counts


def check_profiles(profiles, parts):
    prefix, loop, suffix = parts
    assert len(profiles) == 13
    counts = []
    for width, row in enumerate(profiles, 1):
        assert row["width"] == width and row["loop_state_cap"] == 1000
        if width == 13:
            assert row["status"] == "loop_state_cap_incomplete"
            assert row["required_loop_sources_at_least"] == 1001
            assert needs_more_than_cap(width, [(0, 0)], parts, 1000)
            continue
        assert row["status"] == "complete_finite_width_language"
        initial = direct_image(width, {(0, 0)}, prefix)
        assert initial == {tuple(state) for state in row["prefix_states"]}
        table = unpack_and_check_table(width, row["loop_table"], loop)
        closure = reachability(initial, table)
        assert closure == set(table) == {tuple(state) for state in row["closure_states"]}
        current, seen, accepts, orbit = frozenset(initial), {}, [], []
        while current not in seen:
            seen[current] = len(orbit)
            orbit.append(sorted(current))
            accepts.append((0, 0) in direct_image(width, current, suffix))
            current = frozenset(target for state in current for target in table[state])
        assert orbit == [[tuple(state) for state in states] for states in row["subset_orbit"]]
        assert accepts == row["accepts"]
        assert row["subset_preperiod"] == seen[current]
        assert row["subset_period"] == len(orbit) - seen[current] == 1
        first = next(i for i, accepted in enumerate(accepts) if accepted)
        assert first == row["first_accepted_gap"]
        assert all(accepts[first:])
        counts.append([width, len(closure), first, seen[current], len(orbit) - seen[current]])
    return counts


def radial(value):
    return sum((Fraction(1, 1 << (index + 1))
                for index in range(value.bit_length()) if (value >> index) & 1), Fraction())


def independently_constructed_walk(width, inserted):
    modulus = 1 << width
    x, z, rows = 6, 3, []
    for _ in range(4 * width - 8):
        source = (x % modulus, BASE.reversal(z % modulus, width))
        total = radial(x) + radial(z)
        overflow = int(total >= 1)
        fraction = total / (1 << overflow)
        z_next = BASE.reversal(fraction.numerator, fraction.denominator.bit_length() - 1)
        carry = int(radial(x >> width) + radial(z >> width) >= 1)
        x, z = x + z, z_next
        target = (x % modulus, BASE.reversal(z % modulus, width))
        rows.append({"source": source, "target": target,
                     "overflow": overflow, "carry": carry})
    state = rows[-1]["target"]
    assert state == (0, 3 * modulus // 4 - 1)
    for carry in [bit for _ in range(inserted) for bit in (1, 0)] + [1, 1, 0, 0]:
        u, v = state
        low_sum = u + BASE.reversal(v, width)
        high_sum = v + BASE.reversal(u, width) + carry
        overflow = int(high_sum >= modulus)
        target = (low_sum % modulus, high_sum // (1 << overflow))
        rows.append({"source": state, "target": target,
                     "overflow": overflow, "carry": carry})
        state = target
    assert state == (6, 3 * modulus // 4)
    return rows


def check_projection_samples(samples):
    expected_pairs = [(width, inserted) for width in list(range(7, 25)) + [40, 64, 128]
                      for inserted in (0, 1, 3)]
    assert [(row["width"], row["inserted_loops"]) for row in samples] == expected_pairs
    steps = 0
    for row in samples:
        width, inserted = row["width"], row["inserted_loops"]
        gap = 2 * (width - 7) + inserted
        assert row["projected_inserted_loops"] == gap
        source = independently_constructed_walk(width, inserted)
        target = independently_constructed_walk(7, gap)
        assert len(source) == len(target) == row["raw_steps"]
        scale = 1 << (width - 7)
        for edge, expected in zip(source, target):
            u, v = edge["source"]
            high_sum = v + BASE.reversal(u, width) + edge["carry"]
            projected_carry = high_sum // scale - v // scale - BASE.reversal(u % 128, 7)
            assert (u % 128, v // scale) == expected["source"]
            assert (edge["target"][0] % 128, edge["target"][1] // scale) == expected["target"]
            assert edge["overflow"] == expected["overflow"]
            assert projected_carry == expected["carry"]
            steps += 1
    return steps


def check_symbolic_residues(rows):
    expected = {
        "U_low": (9, {(2, -2): 3, (1, -2): -3}, 0, 0),
        "V_low": (8, {(2, -1): 3, (1, -1): -3}, 0, 0),
        "Z": (7, {(1, 0): 3}, -3, 125),
        "P": (9, {(2, -2): 3, (1, -2): 9}, -3, 125),
        "Q": (9, {(2, -2): 3, (1, -2): -15}, 3, 3),
        "R": (8, {(2, -1): 3, (1, -1): 3}, -3, 125),
        "S": (8, {(2, -1): 3, (1, 0): -3}, 3, 3),
    }
    assert len(rows) == len(expected)
    for row in rows:
        minimum, terms, constant, residue = expected[row["name"]]
        assert row["minimum_s"] == minimum
        assert {(a, b): coefficient for coefficient, a, b in row["terms"]} == terms
        assert row["constant"] == constant and row["residue"] == residue
        for a, b in terms:
            assert a >= 0 and a * minimum + b >= 7
        assert constant % 128 == residue
    assert BASE.reversal(125, 7) == 95 and BASE.reversal(3, 7) == 96


def check_actual_gap_controls(saved):
    assert len(saved) == 9
    cases = 0
    for exterior_width in (3, 7, 13):
        block = 1 << exterior_width
        for middle_width, expected in enumerate(saved):
            modulus = 1 << middle_width
            rows = []
            for middle in range(modulus):
                number = (3 * block // 4 - 1) * block * modulus + middle * block
                length = number.bit_length()
                first = number + BASE.reversal(number, length)
                high = first >> (length - exterior_width)
                if high == 3 * block // 4 - 1:
                    row = {"kind": "first_carry_failure"}
                else:
                    assert high == 3 * block // 4
                    first_middle = (first // block) % modulus
                    reversed_first = BASE.reversal(first, first.bit_length())
                    second = first + reversed_first
                    assert second.bit_length() == length + 1
                    next_high = second >> (second.bit_length() - exterior_width)
                    assert next_high in (3 * block // 4 - 1, 3 * block // 4)
                    second_sum = ((first % (block * modulus))
                                  + (reversed_first % (block * modulus))) // block
                    row = {"kind": "reset" if next_high == 3 * block // 4 else "loop",
                           "first_middle": first_middle, "second_sum": second_sum,
                           "middle": (second // block) % (2 * modulus),
                           "middle_width": middle_width + 1}
                rows.append(row)
                cases += 1
            assert expected == {
                "middle_width": middle_width, "cases": len(rows),
                "kind_counts": {kind: sum(row["kind"] == kind for row in rows)
                                for kind in ("first_carry_failure", "loop", "reset")},
                "rows_sha256": hashlib.sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest()}
    return cases


def check_certificate(certificate, check_hashes=True):
    assert certificate["schema"] == "binary-variable-returns-v1"
    assert certificate["exterior_width"] == 7
    assert certificate["pair_language"] == "DADADD A^(6+k), k >= 0"
    if check_hashes:
        for name, digest in certificate["source_hashes"].items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
    parts, controls = reference_parts()
    assert {key: [tuple(control) for control in value]
            for key, value in certificate["controls"].items()} == controls
    lift_counts = check_lifts(certificate["variable_lifts"], parts)
    profile_counts = check_profiles(certificate["zero_gap_profiles"], parts)
    projected_steps = check_projection_samples(certificate["projection_samples"])
    check_symbolic_residues(certificate["symbolic_residues"])
    actual_gap_cases = check_actual_gap_controls(certificate["actual_gap_pair_controls"])
    assert certificate["all_width_formal_self_loop"] == {
        "inward_width": "r >= 1", "state": [0, 0],
        "accepted_inserted_loops": "k >= 2*r",
        "actual_middle_realization_asserted": False}
    return {"status": "passed", "complete_variable_lifts": lift_counts,
            "finite_width_zero_gap_languages": profile_counts,
            "projection_samples_checked": len(certificate["projection_samples"]),
            "projected_raw_edges_checked": projected_steps,
            "symbolic_residue_rows_checked": len(certificate["symbolic_residues"]),
            "actual_integer_gap_pair_cases_checked": actual_gap_cases,
            "caps_independently_reproduced": ["variable lift r=9", "zero-state closure r=13"],
            "source_bindings_checked": len(certificate.get("source_hashes", {}))}


def main():
    path = ROOT / "results/binary_variable_returns_certificate.json"
    report = check_certificate(json.loads(path.read_text()))
    report["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_variable_returns_validation.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
