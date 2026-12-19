"""Every three successful binary waiting loops absorb one padding pair."""
from collections import deque
from functools import lru_cache
from hashlib import sha256
import json

from .binary_short_padding import TemporalGraph, pack
from .binary_variable_returns import actual_gap_pair
from .binary_waiting_loops import normalize_middle, reset_recovery


class ThreeWaits(TemporalGraph):
    """Six exact column operations, retaining all inward carry choices."""
    def __init__(self):
        self.ops = (("L", 0), ("P", 1)) * 3
        self.grows = (False, True) * 3
        self.edges = lru_cache(maxsize=8192)(self._edges)

    def initials(self):
        return ((pack(a for _, a in self.ops),
                 pack(op == "L" for op, _ in self.ops),
                 pack(op == "P" for op, _ in self.ops)),)

    def labelled_row(self, state):
        return [[letter, list(target), list(output)]
                for letter in range(4)
                for target, output in self.edges(state, (letter & 1, letter >> 1))]


def bounded_controls(maximum_width=12, maximum_waits=12):
    """Finite numerical controls for the separately proved all-width bound."""
    records, resets = [], []
    successes = [0] * maximum_waits
    for width in range(maximum_width + 1):
        for value in range(1 << width):
            initial_padding = normalize_middle(value, width)[2]
            middle, n, path = value, width, []
            for step in range(maximum_waits + 1):
                row = actual_gap_pair(middle, n)
                if row["kind"] == "reset" and step >= 3:
                    recovery = reset_recovery(middle, n)
                    final, final_width = recovery["final_middle"], recovery["final_width"]
                    zeros = min(final_width // 2, final_width - final.bit_length(),
                                (final & -final).bit_length() - 1 if final else final_width)
                    assert zeros >= initial_padding + step // 3 + 2
                    resets.append([value, width, initial_padding, step, final, final_width, zeros])
                if step == maximum_waits:
                    break
                if row["kind"] != "loop":
                    break
                middle, n = row["middle"], row["middle_width"]
                padding = normalize_middle(middle, n)[2]
                assert padding >= initial_padding + (step + 1) // 3
                successes[step] += 1
                path.append([middle, n, padding])
            records.append([value, width, initial_padding, path])
    return {"maximum_initial_width": maximum_width, "maximum_waits": maximum_waits,
            "initial_middles": len(records), "successful_prefix_counts": successes,
            "rows_digest": sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest(),
            "finite_resets_after_at_least_three_waits": len(resets),
            "reset_rows_digest": sha256(json.dumps(resets, separators=(",", ":")).encode()).hexdigest()}


def build_certificate():
    graph = ThreeWaits()
    initial = graph.initials()[0]
    first = graph.labelled_row(initial)
    roots = {tuple(target) for _, target, output in first if output[0] == 1}
    reached, pending, rows = set(roots), deque(sorted(roots)), {}
    while pending:
        state = pending.popleft()
        assert not graph.center_mask(state)
        rows[state] = graph.labelled_row(state)
        for _, target, _ in rows[state]:
            target = tuple(target)
            if target not in reached:
                reached.add(target)
                pending.append(target)
    small = []
    for width in (0, 1):
        for value in range(1 << width):
            middle, n = value, width
            for _ in range(3):
                result = actual_gap_pair(middle, n)
                if result["kind"] != "loop":
                    small.append([value, width, None])
                    break
                middle, n = result["middle"], result["middle_width"]
            else:
                assert middle % 2 == 0
                small.append([value, width, [middle, n]])
    return {
        "schema": "binary-waiting-absorption-v1", "operations": graph.ops,
        "initial": initial, "first_row": first, "bad_roots": sorted(roots),
        "states": [{"state": state, "row": rows[state],
                    "center_mask": graph.center_mask(state)} for state in sorted(reached)],
        "small_input_controls": small,
        "two_wait_sharpness_control": {"source": [33, 6], "after_one": [83, 7], "after_two": [199, 8]},
        "failed_image_inclusion": {"trajectory": [[65, 7], [163, 8], [383, 9], [1018, 10]],
                                   "stripped_output": [253, 8], "required_preimage_width": 7,
                                   "one_wait_preimages": []},
        "bounded_controls": bounded_controls(),
        "universal_conclusion": "Three successful waiting loops output a leading-one, trailing-zero word.",
        "iterated_bound": "p(W^g(M)) >= p(M) + floor(g/3) whenever all g loops are defined.",
        "finite_reset_guard_bound": "For g>=3, W^g S(M) has at least p(M)+floor(g/3)+2 zero guards whenever defined.",
        "full_orbit_classification_asserted": False,
    }
