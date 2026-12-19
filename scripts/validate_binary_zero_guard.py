#!/usr/bin/env python3
"""Independent bit-column graph audit and full-integer identity controls."""
from collections import Counter, deque
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GROWS = frozenset((0, 1, 3, 5))
EXTERIORS = ((6, 96), (9, 72), (18, 72), (27, 108), (54, 108),
             (81, 81), (22, 75), (127, 127), (126, 127), (125, 95),
             (122, 95), (119, 71), (104, 95), (101, 107), (80, 95),
             (77, 101), (32, 95), (29, 98), (64, 95), (61, 97), (0, 95))
DELTA = (1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1)


def bit_sum(digits, incoming=0):
    """Ordinary addition of a little-endian word and its reversal."""
    answer, carry = [], incoming
    for left, right in zip(digits, reversed(digits)):
        total = left + right + carry
        answer.append(total % 2)
        carry = total // 2
    return answer, carry


def bits(value, width):
    return [(value >> index) % 2 for index in range(width)]


def value(digits):
    return sum(digit * 2**index for index, digit in enumerate(digits))


def reference_initials():
    result = []
    for h0 in (0, 1):
        for h1 in (0, 1):
            for h3 in (0, 1):
                for h5 in (0, 1):
                    inserted = h0 + 2*h1 + 8*h3 + 32*h5
                    result.append((128, inserted + 128, inserted, 0))
    return sorted(result, key=lambda state: sum(((state[1] >> t) % 2) * 2**i
                                               for i, t in enumerate((0, 1, 3, 5))))


def row_targets(state, pairs):
    c, d, memory, low_memory = state
    current = {(a, z, 0, 0, 0, 0) for a, z in pairs}
    for phase in range(8):
        following = set()
        for a, z, new_c, new_d, new_memory, new_low_memory in current:
            if phase == 2:
                following.add((low_memory, z, new_c, new_d, new_memory, a))
                continue
            bottom = a + z + ((c >> phase) % 2)
            for inward in range(2):
                top = a + z + inward
                if top // 2 != ((d >> phase) % 2):
                    continue
                digit = top % 2
                following.add((bottom % 2,
                    ((memory >> phase) % 2) if phase in GROWS else digit,
                    new_c + (bottom // 2) * 2**phase, new_d + inward * 2**phase,
                    new_memory + (digit * 2**phase if phase in GROWS else 0), new_low_memory))
        current = following
    return sorted({(c2, d2, k2, l2) for _, _, c2, d2, k2, l2 in current})


def center_test(state, width, number):
    c, d, memory, low_memory = state
    digits = bits(number, width)
    for phase in range(8):
        if phase == 2:
            digits = [low_memory] + digits
            continue
        digits, carry = bit_sum(digits, (c >> phase) % 2)
        if carry != ((d >> phase) % 2):
            return False
        if phase in GROWS:
            digits.append((memory >> phase) % 2)
    return True


def verify_graph(graph):
    assert graph["complete"] is True and graph["state_cap"] == 100000
    initials = reference_initials()
    assert graph["initial_states"] == [list(state) for state in initials]
    states = [tuple(row) for row in graph["states"]]
    assert states == sorted(set(states)) and len(states) == 285
    index = {state: i for i, state in enumerate(states)}
    initial_targets = [row_targets(state, ((0, 1), (1, 0), (1, 1))) for state in initials]
    assert graph["first_row_targets_by_initial"] == [[index[target] for target in row] for row in initial_targets]
    front = {index[target] for row in initial_targets for target in row}
    assert graph["first_row_distinct_targets"] == len(front) == 44
    all_pairs = ((0, 0), (0, 1), (1, 0), (1, 1))
    rows, masks = [], []
    for state in states:
        targets = row_targets(state, all_pairs)
        assert all(target in index for target in targets)
        rows.append([index[target] for target in targets])
        masks.append(sum(int(center_test(state, n, x)) * 2**i
                         for i, (n, x) in enumerate(((0, 0), (1, 0), (1, 1)))))
    assert graph["successors"] == rows and sum(map(len, rows)) == 359
    seen, queue = set(front), deque(sorted(front))
    while queue:
        for target in rows[queue.popleft()]:
            if target not in seen:
                seen.add(target)
                queue.append(target)
    assert seen == set(range(len(states)))
    assert graph["center_acceptance_masks"] == masks == [0] * 285
    singles = [center_test(state, 1, 1) for state in initials]
    assert graph["one_bit_input_acceptances"] == singles == [False] * 16
    loops = [i for i, row in enumerate(rows) if i in row]
    assert graph["self_loop_indices"] == loops and len(loops) == 2
    return {"complete_states": 285, "complete_edges": 359, "first_row_states": 44,
            "center_completions_checked": 855, "single_bit_cases_checked": 16,
            "reachable_self_loops": [list(states[i]) for i in loops]}


def reference_reduced(number, width):
    digits, trace = bits(number, width), []
    for phase in range(8):
        if phase == 2:
            digits = [0] + digits
        else:
            following, carry = bit_sum(digits, int(phase == 7))
            if phase in (4, 6) and carry or phase == 7 and not carry:
                return {"status": "domain_exit", "phase": phase, "trace": trace}
            digits = following + ([carry] if phase in GROWS else [])
        trace.append([phase, value(digits), len(digits)])
    return {"status": "accepted", "trace": trace}


def full_prefix(middle, width):
    number = (96 << (width + 7)) + (middle << 7) + 6
    phases, carries = [], []
    for phase in range(20):
        length = number.bit_length()
        middle_width = length - 14
        middle = (number >> 7) % (1 << middle_width)
        phases.append([middle, middle_width])
        following = number + int(bin(number)[:1:-1], 2)
        source = EXTERIORS[phase]
        carries.append((following >> (length - 7)) - source[1]
                       - int(format(source[0], "07b")[::-1], 2))
        target = following % 128, following >> (following.bit_length() - 7)
        if target != EXTERIORS[phase + 1] or following.bit_length() - length != DELTA[phase]:
            return phases, carries, phase
        number = following
    return phases, carries, None


def verify_identities(claimed):
    controls, counts = [], Counter()
    for inner_width in range(11):
        for word in range(1 << inner_width):
            phases, carries, failure = full_prefix(8 * word, inner_width + 6)
            number, width = phases[7]
            digits = format(number, "0{}b".format(width))
            assert digits[0] == "1" and digits[-2:] == "01"
            assert width == inner_width + 11 and carries[:7] == [0] * 7
            complement = [1 - bit for bit in bits(number, width)]
            assert complement[0] == complement[-1] == 0
            core = complement[1:-1]
            assert core[0] == 1
            z = z_width = None
            for step in range(6):
                updated, carry = bit_sum(core)
                core = updated + [carry]
                assert core[0] or core[-1]
                if step == 3:
                    z, z_width = value(core), len(core)
            at_thirteen, thirteen_width = phases[13]
            assert thirteen_width == len(core) + 1
            assert ((1 << thirteen_width) - 1 - at_thirteen) == 2 * value(core)
            reduced = reference_reduced(z, z_width)
            assert reduced["status"] == "domain_exit"
            if failure is None or failure >= 18:
                assert carries[17] == 1
            controls.append({"word": word, "inner_width": inner_width,
                "phase_seven": [number, width], "phase_thirteen": [at_thirteen, thirteen_width],
                "reduced_input": [z, z_width], "prefix_failure": failure,
                "prefix_carries": carries, "reduced_exit_phase": reduced["phase"]})
            counts["completed" if failure is None else "exit_" + str(failure)] += 1
    expected = {"maximum_inner_width": 10, "inputs": len(controls), "counts": dict(counts),
                "sha256": hashlib.sha256(json.dumps(controls, sort_keys=True).encode()).hexdigest()}
    assert claimed == expected
    return {"full_integer_identity_controls": len(controls), "prefix_outcomes": dict(counts)}


def verify_sharpness(certificate):
    positive = reference_reduced(2, 6)
    assert certificate["positive_control_without_endpoint_condition"] == {"input": [2, 6], "result": positive}
    assert positive["status"] == "accepted"
    states = set(reference_initials())
    for pair in ((0, 0), (1, 0), (0, 0)):
        states = {target for state in states for target in row_targets(state, (pair,))}
    assert any(center_test(state, 0, 0) for state in states)
    assert certificate["two_zero_guard_counterexample"] == {"middle": 44, "width": 11, "carry_17": 0}
    _, carries, failure = full_prefix(44, 11)
    assert failure is None and carries[17] == 0
    digits = format(44, "011b")
    assert digits.startswith("00") and digits.endswith("00") and not digits.endswith("000")
    return {"positive_reduced_control": [2, 6], "two_zero_guard_counterexample": [44, 11]}


def validate(certificate, check_hashes=True):
    assert certificate["schema"] == "binary-zero-guard-v1"
    assert certificate["reduced_word"] == ["F0", "F0", "append0", "F0", "Z0", "F0", "Z0", "L1"]
    assert certificate["endpoint_condition"] == "positive input width and at least one endpoint digit equal to one"
    assert certificate["all_width_zero_guard_carry_theorem"] is True
    assert certificate["all_completed_returns_have_three_zero_guards_asserted"] is False
    assert certificate["actual_infinite_completed_returns_asserted"] is False
    if check_hashes:
        for name, expected in certificate["source_hashes"].items():
            assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == expected, name
    return {"status": "passed", "imports_owner_arithmetic": False,
            "graph": verify_graph(certificate["graph"]),
            "identities": verify_identities(certificate["identity_controls"]),
            "sharpness": verify_sharpness(certificate),
            "source_bindings_checked": len(certificate["source_hashes"])}


def main():
    path = ROOT / "results/binary_zero_guard_certificate.json"
    result = validate(json.loads(path.read_text()))
    result["certificate_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    (ROOT / "results/binary_zero_guard_validation.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
