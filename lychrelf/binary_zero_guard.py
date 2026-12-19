"""A finite-center obstruction proving the three-zero prefix carry rule.

The reduced word contains seven reverse/add operations and one append-zero
operation. Its complete graph has cycles but has no accepting finite center.
"""
from collections import deque
from functools import lru_cache
import hashlib
import json

from .binary_completed_returns import PREFIX

WORD = ("F0", "F0", "append0", "F0", "Z0", "F0", "Z0", "L1")
GROWING_ADDITIONS = (0, 1, 3, 5)
GROWTH_MASK = sum(1 << phase for phase in GROWING_ADDITIONS)
ENDPOINT_PAIRS = ((0, 1), (1, 0), (1, 1))


def reversal(value, width):
    return int(format(value, "0{}b".format(width))[::-1], 2) if width else 0


def natural_sum(value, width):
    return value + reversal(value, width), width + 1


def direct_reduced(value, width):
    """Run the reduced word on an actual finite input, retaining every width."""
    trace = []
    for phase, operation in enumerate(WORD):
        if operation == "append0":
            value, width = 2 * value, width + 1
            trace.append([phase, value, width])
            continue
        modulus = 1 << width
        total = value + reversal(value, width) + int(operation == "L1")
        if operation == "Z0" and total >= modulus:
            return {"status": "domain_exit", "phase": phase, "trace": trace}
        if operation == "L1" and total < modulus:
            return {"status": "domain_exit", "phase": phase, "trace": trace}
        value = total - (modulus if operation == "L1" else 0)
        width += operation == "F0"
        trace.append([phase, value, width])
    return {"status": "accepted", "trace": trace}


def initial_states():
    result = []
    for bits in range(16):
        high = (1 << 7) | sum(((bits >> index) & 1) << phase
                              for index, phase in enumerate(GROWING_ADDITIONS))
        result.append((1 << 7, high, high & GROWTH_MASK, 0))
    return tuple(result)


@lru_cache(None)
def radial_edges(state, pairs=None):
    """Open temporal rows; the last state bit remembers the append's low digit."""
    c, d, memory, low_memory = state
    targets = set()
    for low, high in (((0, 0), (0, 1), (1, 0), (1, 1)) if pairs is None else pairs):
        pending = [(0, low, high, 0, 0, 0, 0)]
        while pending:
            phase, a, z, next_c, next_d, next_memory, next_low_memory = pending.pop()
            if phase == 8:
                targets.add((next_c, next_d, next_memory, next_low_memory))
                continue
            if phase == 2:
                pending.append((phase + 1, low_memory, z, next_c, next_d, next_memory, a))
                continue
            carry, low_output = divmod(a + z + ((c >> phase) & 1), 2)
            for inward in (0, 1):
                high_output = a + z + inward - 2 * ((d >> phase) & 1)
                if high_output not in (0, 1):
                    continue
                grows = phase in GROWING_ADDITIONS
                pending.append((phase + 1, low_output,
                    ((memory >> phase) & 1) if grows else high_output,
                    next_c | carry << phase, next_d | inward << phase,
                    next_memory | ((high_output if grows else 0) << phase), next_low_memory))
    return tuple(sorted(targets))


def center_accepts(state, width, value):
    c, d, memory, low_memory = state
    for phase in range(8):
        if phase == 2:
            value, width = 2 * value + low_memory, width + 1
            continue
        total = value + reversal(value, width) + ((c >> phase) & 1)
        if total >> width != ((d >> phase) & 1):
            return False
        value = total % (1 << width)
        if phase in GROWING_ADDITIONS:
            value += ((memory >> phase) & 1) << width
            width += 1
    return True


def recognizes(value, width):
    """Recognize the reduced word without imposing the endpoint restriction."""
    states = set(initial_states())
    for depth in range(width // 2):
        pair = ((value >> depth) & 1, (value >> (width - 1 - depth)) & 1)
        states = {target for state in states for target in radial_edges(state, (pair,))}
    n = width % 2
    x = ((value >> (width // 2)) & 1) if n else 0
    return any(center_accepts(state, n, x) for state in states)


def complete_graph():
    seeds = initial_states()
    initial_targets = [radial_edges(state, ENDPOINT_PAIRS) for state in seeds]
    reached = {target for row in initial_targets for target in row}
    queue = deque(sorted(reached))
    graph = {}
    while queue:
        state = queue.popleft()
        graph[state] = radial_edges(state)
        for target in graph[state]:
            if target not in reached:
                reached.add(target)
                queue.append(target)
        if len(reached) > 100000:
            raise RuntimeError("Reduced temporal graph exceeded the unchanged state budget")
    states = sorted(reached)
    index = {state: i for i, state in enumerate(states)}
    rows = [[index[target] for target in graph[state]] for state in states]
    centers = [sum(int(center_accepts(state, width, value)) << bit
                   for bit, (width, value) in enumerate(((0, 0), (1, 0), (1, 1)))) for state in states]
    singles = [center_accepts(state, 1, 1) for state in seeds]
    assert len(states) == 285 and sum(map(len, rows)) == 359
    assert not any(centers) and not any(singles)
    return {"complete": True, "state_cap": 100000, "initial_states": seeds,
            "first_row_targets_by_initial": [[index[target] for target in row] for row in initial_targets],
            "first_row_distinct_targets": len(set().union(*(set(row) for row in initial_targets))),
            "states": states, "successors": rows, "center_acceptance_masks": centers,
            "one_bit_input_acceptances": singles,
            "self_loop_indices": [i for i, row in enumerate(rows) if i in row]}


def guarded_prefix_control(word, inner_width):
    """Record the first-seven identity and the complement-core reduction."""
    middle, width = 8 * word, inner_width + 6
    phases, carries = [], []
    for phase, (operation, alpha) in enumerate(PREFIX):
        phases.append([middle, width])
        modulus = 1 << width
        total = middle + reversal(middle, width) + alpha
        carry = total // modulus
        carries.append(carry)
        if (operation in ("Z", "P") and carry) or (operation == "L" and not carry):
            failure = phase
            break
        middle = total + (modulus if operation == "P" else -modulus if operation == "L" else 0)
        width += operation in ("F", "P")
    else:
        failure = None
    at_seven, seven_width = phases[7]
    assert seven_width == inner_width + 11
    h = (at_seven - (1 << (seven_width - 1)) - 1) // 4
    assert at_seven == (1 << (seven_width - 1)) + 4 * h + 1
    assert 0 <= h < 1 << (seven_width - 3)
    assert carries[:7] == [0] * 7
    x_width = seven_width - 2
    x = ((1 << seven_width) - 1 - at_seven) // 2
    assert x & 1 and 0 <= x < 1 << x_width
    core_controls = []
    for _ in range(6):
        x, x_width = natural_sum(x, x_width)
        core_controls.append([x, x_width])
    at_thirteen, thirteen_width = phases[13]
    assert thirteen_width == x_width + 1
    assert (1 << thirteen_width) - 1 - at_thirteen == 2 * x
    z, z_width = core_controls[3]
    assert (z & 1) or (z >> (z_width - 1))
    reduced = direct_reduced(z, z_width)
    assert reduced["status"] == "domain_exit"
    if failure is None or failure >= 18:
        assert carries[17] == 1
    return {"word": word, "inner_width": inner_width, "phase_seven": [at_seven, seven_width],
            "phase_thirteen": [at_thirteen, thirteen_width], "reduced_input": [z, z_width],
            "prefix_failure": failure, "prefix_carries": carries, "reduced_exit_phase": reduced["phase"]}


def build_certificate():
    controls = [guarded_prefix_control(word, width) for width in range(11) for word in range(1 << width)]
    counts = {}
    for row in controls:
        key = "completed" if row["prefix_failure"] is None else "exit_" + str(row["prefix_failure"])
        counts[key] = counts.get(key, 0) + 1
    positive = direct_reduced(2, 6)
    assert positive["status"] == "accepted" and recognizes(2, 6)
    assert not recognizes(1, 1)
    return {"schema": "binary-zero-guard-v1", "reduced_word": WORD,
            "endpoint_condition": "positive input width and at least one endpoint digit equal to one",
            "graph": complete_graph(),
            "identity_controls": {"maximum_inner_width": 10, "inputs": len(controls),
                "counts": counts, "sha256": hashlib.sha256(json.dumps(controls, sort_keys=True).encode()).hexdigest()},
            "positive_control_without_endpoint_condition": {"input": [2, 6], "result": positive},
            "two_zero_guard_counterexample": {"middle": 44, "width": 11, "carry_17": 0},
            "all_width_zero_guard_carry_theorem": True,
            "all_completed_returns_have_three_zero_guards_asserted": False,
            "actual_infinite_completed_returns_asserted": False}
