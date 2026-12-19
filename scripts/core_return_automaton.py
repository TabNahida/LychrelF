"""Decide two-core-map return at all widths by an outside-in transducer.

The graph recognizes F_(ell+1)(F_ell(W)) = (b-1) W 0, including every
intermediate width constraint. It reads folded pairs of core digits;
it does not claim the unfolded ordinary word language is regular.
The derivation is in docs/core-return-automaton.md.
"""

import argparse
from collections import deque
import json
from pathlib import Path


STATE_FIELDS = ["previous_low_w", "previous_high_f", "c_low", "c_high",
                "d_low", "d_high", "e_low", "e_high", "h_low", "h_high"]


def initial_states(base):
    """Process the exceptional outermost columns of all four equations."""
    for x in range(base):
        c_low, z_low = divmod(x + base - 1, base)
        for c_high in (0, 1):
            z_high = x + c_high - 1
            if not 0 <= z_high < base:
                continue
            z_sum = z_low + z_high
            d_low, f_low = divmod(z_sum + 1, base)
            for d_high in (0, 1):
                f_high = z_sum + d_high
                if not 0 <= f_high < base:
                    continue
                e_low, y_low = divmod(f_low + base - 1, base)
                for e_high in (0, 1):
                    y_high = f_low + e_high - 1
                    if 0 <= y_high < base and y_low + y_high == base - 1:
                        yield (x, f_high, c_low, c_high, d_low, d_high,
                               e_low, e_high, 1, 0)


def transitions(base, state):
    """Solve every legal inward step, with an exact even-center flag."""
    previous_w, previous_f, c_l, c_r, d_l, d_r, e_l, e_r, h_l, h_r = state
    for next_h_l in (0, 1):
        y_sum = previous_w - h_l + base * next_h_l
        if not 0 <= y_sum <= 2 * base - 2:
            continue
        for next_h_r in (0, 1):
            high_w = y_sum + next_h_r - base * h_r
            if not 0 <= high_w < base:
                continue
            for low_w in range(base):
                w_sum = low_w + high_w
                next_c_l, z_l = divmod(w_sum + c_l, base)
                for next_c_r in (0, 1):
                    z_r = w_sum + next_c_r - base * c_r
                    if not 0 <= z_r < base:
                        continue
                    z_sum = z_l + z_r
                    next_d_l, f_l = divmod(z_sum + d_l, base)
                    for next_d_r in (0, 1):
                        f_r = z_sum + next_d_r - base * d_r
                        if not 0 <= f_r < base:
                            continue
                        f_sum = f_l + previous_f
                        next_e_l, y_l = divmod(f_sum + e_l, base)
                        for next_e_r in (0, 1):
                            y_r = f_sum + next_e_r - base * e_r
                            if not 0 <= y_r < base or y_l + y_r != y_sum:
                                continue
                            target = (low_w, f_r, next_c_l, next_c_r,
                                      next_d_l, next_d_r, next_e_l, next_e_r,
                                      next_h_l, next_h_r)
                            even_center = (low_w == high_w
                                           and next_c_l == c_r and next_c_r == c_l
                                           and next_d_l == d_r and next_d_r == d_l
                                           and next_e_l == next_e_r
                                           and next_h_l == next_h_r)
                            yield {"target": target, "low_w_digit": low_w,
                                   "high_w_digit": high_w,
                                   "even_center_accepting": even_center}


def odd_center(base, state):
    previous_w, previous_f, c_l, c_r, d_l, d_r, e_l, e_r, h_l, h_r = state
    middle_y = 2 * previous_f + e_l - base * e_r
    return (c_l == c_r and d_l == d_r and 0 <= middle_y < base
            and 2 * middle_y + h_l - base * h_r == previous_w)


def reverse_width(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result * base + digit
    if value:
        raise ValueError("value does not fit its fixed width")
    return result


def core_step(value, base, width):
    z = value - base**width + base * reverse_width(value, base, width) + base - 1
    if not 0 <= z < base**(width + 1):
        return None
    image = z + 1 + reverse_width(z, base, width + 1)
    if not 0 <= image < base**(width + 1):
        return None
    return z, image


def unfold(initial, path, even=False):
    low = [initial[0]] + [edge["low_w_digit"] for edge in path]
    high = [edge["high_w_digit"] for edge in path]
    if even:
        low.pop()  # The central digit has been supplied on both sides.
    return high + low[::-1]


def witness(base, digits, initial, path, even):
    value = 0
    for digit in digits:
        value = value * base + digit
    width = len(digits)
    first = core_step(value, base, width)
    assert first is not None
    second = core_step(first[1], base, width + 1)
    assert second is not None
    assert second[1] == (base - 1) * base**(width + 1) + base * value
    result = {"width": width, "digits_most_first": digits, "value": str(value),
              "first_z": str(first[0]), "first_image": str(first[1]),
              "second_z": str(second[0]), "second_image": str(second[1]),
              "center": "even" if even else "odd", "initial_state": initial,
              "path": path, "original_core_equations_verified": True}
    if base <= 36:
        result["word"] = "".join("0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"[digit] for digit in digits)
    return result


def analyze_base(base):
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("base must be an integer at least two")
    initial = list(initial_states(base))
    paths = {state: (state, []) for state in initial}
    queue = deque(paths)
    graph, witnesses = {}, []
    while queue:
        state = queue.popleft()
        start, path = paths[state]
        if odd_center(base, state):
            witnesses.append(witness(base, unfold(start, path), start, path, False))
        edges = list(transitions(base, state))
        graph[state] = edges
        for edge in edges:
            target = edge["target"]
            if edge["even_center_accepting"]:
                full_path = path + [edge]
                witnesses.append(witness(base, unfold(start, full_path, True), start, full_path, True))
            if target not in paths:
                paths[target] = (start, path + [edge])
                queue.append(target)
    terminal = {s for s, edges in graph.items()
                if odd_center(base, s) or any(e["even_center_accepting"] for e in edges)}
    reverse_edges = {state: [] for state in graph}
    for state, edges in graph.items():
        for edge in edges:
            reverse_edges[edge["target"]].append(state)
    useful = set(terminal)
    queue = deque(terminal)
    while queue:
        target = queue.popleft()
        for state in reverse_edges[target]:
            if state not in useful:
                useful.add(state)
                queue.append(state)
    assert len(graph) <= 256 * base * base
    result = {
        "base": base,
        "status": "four_step_core_return_exists" if witnesses else "no_four_step_core_return_at_any_width",
        "scope": "all fixed core widths ell >= 1 for two defined core-map applications and exact (b-1) W 0 return",
        "state_fields": STATE_FIELDS,
        "state_bound": 256 * base * base,
        "initial_states": initial,
        "reachable_state_count": len(graph),
        "edge_count": sum(len(edges) for edges in graph.values()),
        "coaccessible_state_count": len(useful),
        "odd_center_accepting_state_count": sum(odd_center(base, s) for s in graph),
        "even_center_accepting_edge_count": sum(e["even_center_accepting"] for es in graph.values() for e in es),
        "states": [{"state": state, "odd_center_accepting": odd_center(base, state),
                    "can_reach_acceptance": state in useful, "edges": graph[state]}
                   for state in sorted(graph)],
        "representative_accepting_witnesses": sorted(witnesses, key=lambda w: (w["width"], w["digits_most_first"])),
    }
    if witnesses:
        shortest = min(witnesses, key=lambda w: (w["width"], w["digits_most_first"]))
        result["minimum_core_width"] = shortest["width"]
        result["shortest_core"] = shortest
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-base", type=int, default=2)
    parser.add_argument("--max-base", type=int, default=36)
    parser.add_argument("--output", type=Path, default=Path("results/core_return_automata_bases2_36.json"))
    args = parser.parse_args()
    if not 2 <= args.min_base <= args.max_base:
        parser.error("require 2 <= min-base <= max-base")
    rows = [analyze_base(base) for base in range(args.min_base, args.max_base + 1)]
    report = {"status": "exact_all_width_folded_core_return_graphs", "minimum_base": args.min_base,
              "maximum_base": args.max_base, "core_width_bound": None,
              "proof_document": "docs/core-return-automaton.md", "rows": rows,
              "limitations": ["Only the exact two-core-map return (b-1) W 0 is tested.",
                              "An outer shell and nonpalindrome witnesses are separate requirements.",
                              "Other return periods, offsets, or core transformations remain possible."]}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"bases_with_four_step_core_returns": [r["base"] for r in rows if r.get("shortest_core")],
                      "minimum_widths": {str(r["base"]): r["minimum_core_width"] for r in rows if r.get("shortest_core")},
                      "core_width_bound": None}))


if __name__ == "__main__":
    main()
