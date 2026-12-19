#!/usr/bin/env python3
"""Independent full-block and bitset audit; imports no owner arithmetic."""
import hashlib
import json
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PREFIX = ("F0", "F0", "Z0", "F0", "F0", "F1", "Z0", "F1", "F1", "F1",
          "F1", "F1", "L1", "F1", "L1", "F1", "L1", "F0", "L1", "P1")
LOOP, SUFFIX = ("L0", "P1"), ("L0", "R1", "Z0", "F0")
EXTERIORS = ((6, 96), (9, 72), (18, 72), (27, 108), (54, 108),
             (81, 81), (22, 75), (127, 127), (126, 127), (125, 95),
             (122, 95), (119, 71), (104, 95), (101, 107), (80, 95),
             (77, 101), (32, 95), (29, 98), (64, 95), (61, 97), (0, 95))
CONTROL_INPUTS = ((1260, 14, 0, 3423744, 30), (44, 11, 1, 8118000, 28),
                  (16, 10, 2, 16402680, 28))


@lru_cache(None)
def reverse(value, width):
    return sum(((value >> bit) & 1) << (width - bit - 1) for bit in range(width))


def exterior(number):
    return number % 128, number >> (number.bit_length() - 7)


def reference_controls():
    controls, walks = [], []
    for middle, width, gap, final_middle, final_width in CONTROL_INPUTS:
        seed = (96 << (width + 7)) + (middle << 7) + 6
        number, rows, carries = seed, [], []
        path = EXTERIORS + ((125, 96), (0, 95)) * gap + ((125, 96), (0, 96), (3, 96), (6, 96))
        for source, target in zip(path, path[1:]):
            assert exterior(number) == source
            length = number.bit_length()
            assert number != reverse(number, length)
            following = number + reverse(number, length)
            assert exterior(following) == target
            rows.append((source, target, following.bit_length() - length))
            carries.append((following >> (length - 7)) - source[1] - reverse(source[0], 7))
            number = following
        assert number == (96 << (final_width + 7)) + (final_middle << 7) + 6
        assert number != reverse(number, number.bit_length())
        assert sum(row[2] for row in rows) == 16 + gap
        assert carries[20:20 + 2*gap] == [1, 0] * gap
        assert carries[-4:] == [1, 1, 0, 0]
        controls.append({"middle": middle, "width": width, "gap": gap, "seed": str(seed),
                         "final_middle": final_middle, "final_width": final_width,
                         "prefix_carries": carries[:20], "recovery_carries": carries[-2:],
                         "nonpalindromic": True})
        walks.append(tuple(rows))
    return controls, walks


@lru_cache(None)
def full_block_labeled(width, state, row):
    """Add enlarged exterior blocks; the center supplies either carry."""
    scale, modulus = 1 << width, 1 << (width + 7)
    source, target, expected_overflow = row
    low = source[0] + 128 * state[0]
    high = source[1] * scale + state[1]
    low_sum = low + reverse(high, width + 7)
    answer = []
    for central in (0, 1):
        high_sum = high + reverse(low, width + 7) + central
        overflow = int(high_sum >= modulus)
        next_low, next_high = low_sum % modulus, high_sum >> overflow
        if overflow != expected_overflow or (next_low % 128, next_high // scale) != target:
            continue
        high_carry = high_sum // scale - source[1] - reverse(source[0], 7)
        answer.append(((next_low // 128, next_high % scale), central, high_carry))
    return tuple(answer)


def indices(bits):
    return [i for i in range(bits.bit_length()) if bits >> i & 1]


def union_bits(values):
    answer = 0
    for value in values:
        answer |= value
    return answer


def transitive_closure(adjacency, reflexive=False):
    reach = [row | ((1 << i) if reflexive else 0) for i, row in enumerate(adjacency)]
    for pivot in range(len(reach)):
        mask = 1 << pivot
        for source in range(len(reach)):
            if reach[source] & mask:
                reach[source] |= reach[pivot]
    return reach


def verify_language(certificate):
    assert certificate["schema"] == "binary-return-carry-language-v1"
    assert certificate["inward_width"] == 3
    states = [(u, v) for u in range(8) for v in range(8)]
    assert certificate["states"] == [list(state) for state in states]
    controls, walks = reference_controls()
    assert certificate["actual_controls"] == controls
    table = {}
    for labels, rows in ((PREFIX + SUFFIX, walks[0]), (PREFIX + LOOP + SUFFIX, walks[1])):
        for label, row in zip(labels, rows):
            derived = [[[8 * target[0] + target[1], central, carry]
                        for target, central, carry in full_block_labeled(3, state, row)] for state in states]
            if label in table:
                assert table[label] == derived
            table[label] = derived
    assert certificate["operation_tables"] == table

    def advance(start, labels, forced=None):
        for phase, label in enumerate(labels):
            start = union_bits(1 << target for source in indices(start)
                               for target, _, carry in table[label][source]
                               if forced is None or phase not in forced or carry == forced[phase])
        return start

    loops = [advance(1 << i, LOOP) for i in range(64)]
    closure = transitive_closure(loops, reflexive=True)
    assert certificate["loop_adjacency"] == [indices(row) for row in loops]
    assert certificate["complete_loop_closures"] == [indices(row) for row in closure]

    def macro(start, prefix_forced=None, suffix_forced=None):
        entry = advance(start, PREFIX, prefix_forced)
        waiting = union_bits(closure[i] for i in indices(entry))
        return advance(waiting, SUFFIX, suffix_forced)

    relation = [[source, target] for source in range(64) for target in indices(macro(1 << source))]
    assert certificate["macro_edges"] == relation
    sources = sorted({source for source, _ in relation})
    targets = sorted({target for _, target in relation})
    core = sorted(set(sources) & set(targets))
    assert [certificate[key] for key in ("source_indices", "target_indices", "core_indices")] == [sources, targets, core]
    assert relation == [[source, target] for source in sources for target in targets]
    assert (len(sources), len(targets), len(core), len(relation)) == (24, 9, 7, 216)
    core_bits = union_bits(1 << i for i in core)
    prefix_masks = [[bit for bit in (0, 1) if macro(core_bits, {phase: bit}) & core_bits]
                    for phase in range(20)]
    suffix_masks = [[bit for bit in (0, 1) if macro(core_bits, suffix_forced={phase: bit}) & core_bits]
                    for phase in range(4)]
    assert prefix_masks == [[0]] * 7 + [[1]] * 10 + [[0, 1], [1], [0]]
    assert suffix_masks == [[1], [1], [0], [0]]
    assert certificate["prefix_carry_sets_on_internal_returns"] == prefix_masks
    assert certificate["suffix_carry_sets_on_internal_returns"] == suffix_masks
    profiles = []
    for bit in (0, 1):
        current = advance(core_bits, PREFIX, {17: bit})
        seen, orbit, accepts = {}, [], []
        while current not in seen:
            seen[current] = len(orbit)
            orbit.append(indices(current))
            accepts.append(bool(advance(current, SUFFIX) & core_bits))
            current = advance(current, LOOP)
        internal_edges = [[source, target] for source in core
                          for target in indices(macro(1 << source, {17: bit}) & core_bits)]
        assert internal_edges == [[source, target] for source in core for target in core]
        profiles.append({"carry_17": bit, "subset_orbit": orbit, "accepts": accepts,
                         "preperiod": seen[current], "period": len(orbit) - seen[current],
                         "internal_macro_edges": internal_edges})
    assert certificate["carry_17_gap_languages"] == profiles
    assert [(p["preperiod"], p["period"], p["accepts"]) for p in profiles] == [
        (3, 1, [False, True, True, True]), (4, 1, [True] * 5)]
    assert certificate["actual_infinite_completed_returns_asserted"] is False
    assert certificate["all_gap_two_returns_excluded"] is False
    return {"macro_edges_checked": len(relation), "core_states": [list(states[i]) for i in core],
            "operation_tables_checked": len(table), "arbitrary_gap_closure": "bitset Warshall",
            "actual_nonpalindromic_controls": 3, "full_integer_additions_checked": 78}


def verify_probe(probe):
    assert probe["gaps"] == [2] and probe["maximum_width"] == 40 and probe["candidate_cap"] == 1000
    assert probe["status"] == "candidate_cap_incomplete"
    assert probe["uniform_bound_asserted"] is False
    assert len(probe["layers"]) == 13
    rows = reference_controls()[1][2]
    previous_states, previous_edges = [(0, 0)], {((0, 0), (0, 0))}
    counts = []
    for width, claimed in enumerate(probe["layers"], 1):
        old_scale = 1 << (width - 1)
        states = sorted((u + a * old_scale, 2*v + b)
                        for u, v in previous_states for a in (0, 1) for b in (0, 1))
        assert len(states) <= 1000
        index = {state: i for i, state in enumerate(states)}
        edges = []
        for source_index, source in enumerate(states):
            reachable = {source}
            for row in rows:
                reachable = {target for state in reachable for target, _, _ in full_block_labeled(width, state, row)}
            for target in sorted(reachable):
                if target in index and ((source[0] % old_scale, source[1] // 2),
                                        (target[0] % old_scale, target[1] // 2)) in previous_edges:
                    edges.append((source_index, index[target]))
        adjacency = [0] * len(states)
        for source, target in edges:
            adjacency[source] |= 1 << target
        reach = transitive_closure(adjacency)
        retained = [i for i in range(len(states)) if reach[i] >> i & 1]
        internal = [(source, target) for source, target in edges if reach[target] >> source & 1]
        graph_hash = hashlib.sha256(json.dumps({"states": states, "edges": edges},
                                               sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        actual = {"width": width, "candidates": len(states), "edges": len(edges),
                  "retained": len(retained), "complete_graph_sha256": graph_hash}
        assert claimed == actual
        counts.append([width, len(states), len(edges), len(retained)])
        previous_states = [states[i] for i in retained]
        previous_edges = {(states[a], states[b]) for a, b in internal}
    assert probe["frontier"] == {"width": 14, "candidate_states": 4 * len(previous_states)}
    assert probe["frontier"]["candidate_states"] == 1168
    return {"completed_layers_checked": 13, "graph_counts": counts,
            "frontier": probe["frontier"], "uniform_bound_asserted": False,
            "recurrence_check": "independent nonreflexive bitset Warshall"}


def validate(certificate, check_hashes=True):
    if check_hashes:
        for name, expected in certificate["source_hashes"].items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    language = verify_language(certificate)
    probe = verify_probe(certificate["fixed_gap_two_probe"])
    return {"status": "passed", "imports_owner_arithmetic": False, "language": language,
            "fixed_gap_two_probe": probe, "source_bindings_checked": len(certificate["source_hashes"])}


def main():
    path = ROOT / "results/binary_return_carry_language_certificate.json"
    result = validate(json.loads(path.read_text()))
    result["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_return_carry_language_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
