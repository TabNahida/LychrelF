"""Folded carry graphs for F^(2r)(W)=(b-1)^r W 0^r.

This research generator retains every intermediate width constraint.
Its derivation and exact scope are documented in docs/long-core-returns.md.
"""

import argparse
from collections import deque
import gzip
import json
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from lychrelf.core_congruences import candidate_values


def reverse_width(value, base, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = result * base + digit
    assert value == 0
    return result


def scalar_return(base, radius, digits):
    width = len(digits)
    value = 0
    for digit in digits:
        value = value * base + digit
    original = value
    for _ in range(2 * radius):
        z = value + base * reverse_width(value, base, width) + base - 1 - base**width
        if not 0 <= z < base**(width + 1):
            return False
        value = z + 1 + reverse_width(z, base, width + 1)
        width += 1
        if not 0 <= value < base**width:
            return False
    ell = len(digits)
    target = (base**radius - 1) * base**(ell + radius) + original * base**radius
    return value == target


def initial_states(base, radius):
    layers = 2 * radius

    def visit(j, low, highs, carries):
        c_left, z_low = divmod(low + base - 1, base)
        for c_right in (0, 1):
            z_high = low + c_right - 1
            if not 0 <= z_high < base:
                continue
            pair = z_low + z_high
            d_left, next_low = divmod(pair + 1, base)
            for d_right in (0, 1):
                next_high = pair + d_right
                if not 0 <= next_high < base:
                    continue
                next_carries = carries + (c_left, c_right, d_left, d_right)
                if j + 1 == layers:
                    if next_low == 0 and next_high == base - 1:
                        yield (1, highs, (first_low,), (), next_carries)
                else:
                    yield from visit(j + 1, next_low, highs + (next_high,), next_carries)

    for first_low in range(base):
        yield from visit(0, first_low, (), ())


def transitions(base, radius, state):
    depth, old_highs, low_queue, high_queue, old_carries = state
    layers = 2 * radius
    target_low = 0 if depth < radius else low_queue[0]

    def visit(j, low, highs, carries):
        c_l, c_r, d_l, d_r = old_carries[4*j:4*j+4]
        pair = low + (high_input if j == 0 else old_highs[j-1])
        new_c_l, z_l = divmod(pair + c_l, base)
        for new_c_r in (0, 1):
            z_r = pair + new_c_r - base * c_r
            if not 0 <= z_r < base:
                continue
            z_pair = z_l + z_r
            new_d_l, next_low = divmod(z_pair + d_l, base)
            for new_d_r in (0, 1):
                next_high = z_pair + new_d_r - base * d_r
                if not 0 <= next_high < base:
                    continue
                next_carries = carries + (new_c_l, new_c_r, new_d_l, new_d_r)
                if j + 1 == layers:
                    if next_low != target_low or next_high != target_high:
                        continue
                    next_lows = (low_queue + (low_input,))[-radius:]
                    next_highs_queue = ((high_queue + (high_input,))[-(radius-1):]
                                        if radius > 1 else ())
                    target = (min(radius, depth + 1), highs, next_lows,
                              next_highs_queue, next_carries)
                    yield (target, low_input, high_input)
                else:
                    yield from visit(j + 1, next_low, highs + (next_high,), next_carries)

    for high_input in range(base):
        target_high = (base - 1 if depth < radius else
                       high_queue[0] if radius > 1 else high_input)
        for low_input in range(base):
            yield from visit(0, low_input, (), ())


def finish_middle(base, radius, state, even=False):
    """Finish the bounded central triangles left by the folded fronts."""
    depth, highs, lows, high_queue, carries = state
    if depth < radius:
        return False
    start_layer = 2 if even else 1
    if not even:
        c_l, c_r, d_l, d_r = carries[:4]
        if c_l != c_r or d_l != d_r:
            return False
    else:
        c_l, c_r, d_l, d_r = carries[4:8]
        if c_l != c_r or d_l != d_r:
            return False
    middle = 0
    for j in range(start_layer, 2 * radius):
        size = j - (1 if even else 0)
        c_l, c_r, d_l, d_r = carries[4*j:4*j+4]
        extended = middle + highs[j-1] * base**(size-1)
        z = extended + reverse_width(extended, base, size) + c_l - base**size * c_r
        if not 0 <= z < base**size:
            return False
        middle = z + reverse_width(z, base, size) + d_l - base**size * d_r
        if not 0 <= middle < base**size:
            return False
    if even and radius == 1:
        target_digits = ()
    elif even:
        target_digits = lows + tuple(reversed(high_queue[:-1]))
    else:
        target_digits = lows + tuple(reversed(high_queue))
    target = sum(digit * base**i for i, digit in enumerate(target_digits))
    return middle == target


def even_center(base, radius, source, edge):
    target, low, high = edge
    if source[0] < radius or low != high:
        return False
    c_l, c_r, d_l, d_r = source[4][:4]
    nc_l, nc_r, nd_l, nd_r = target[4][:4]
    return (nc_l == c_r and nc_r == c_l and nd_l == d_r and nd_r == d_l
            and finish_middle(base, radius, target, even=True))


def unfold(first_low, path, even=False):
    low = [first_low] + [edge[1] for edge in path]
    high = [edge[2] for edge in path]
    if even:
        low.pop()
    return high + low[::-1]


def analyze(base, radius, max_states=100000, max_seconds=30):
    if base < 2 or radius < 1 or max_states < 1 or max_seconds <= 0:
        raise ValueError("invalid base, radius, or resource bound")
    started = time.monotonic()
    initial = list(initial_states(base, radius))
    parents = {state: (None, None) for state in initial}
    queue = deque(initial)
    graph, witnesses = {}, []

    def add_witness(state, final_edge=None):
        path = [] if final_edge is None else [final_edge]
        current = state
        while parents[current][0] is not None:
            predecessor, edge = parents[current]
            path.append(edge)
            current = predecessor
        path.reverse()
        digits = unfold(current[2][0], path, even=final_edge is not None)
        assert scalar_return(base, radius, digits)
        witnesses.append({"width": len(digits), "digits_most_first": digits,
                          "center": "even" if final_edge is not None else "odd"})

    stopped = None
    while queue:
        if len(parents) > max_states or time.monotonic() - started > max_seconds:
            stopped = "state_limit" if len(parents) > max_states else "time_limit"
            break
        state = queue.popleft()
        if finish_middle(base, radius, state):
            add_witness(state)
        edges = list(transitions(base, radius, state))
        graph[state] = edges
        for edge in edges:
            if even_center(base, radius, state, edge):
                add_witness(state, edge)
            target = edge[0]
            if target not in parents:
                parents[target] = (state, edge)
                queue.append(target)
    # Cover every short core: exact congruences exclude some before evaluation.
    short_checked = 0
    short_total = sum(base**width for width in range(2 * radius - 1))
    for width in range(0, 2 * radius - 1):
        for value in candidate_values(base, radius, width):
            digits = [(value // base**i) % base for i in reversed(range(width))]
            short_checked += 1
            if scalar_return(base, radius, digits):
                witnesses.append({"width": width, "digits_most_first": digits,
                                  "center": "direct_short_core"})
    index = {state: i for i, state in enumerate(parents)}
    return {"base": base, "core_steps": 2*radius, "shell_growth": radius,
            "maximum_states_requested": max_states,
            "maximum_seconds_requested": max_seconds,
            "budget_scope": "checked between whole state expansions; short cores are checked separately",
            "status": ("return_exists" if witnesses else "search_budget_exhausted" if stopped
                       else "no_return_at_any_core_width"),
            "complete_graph": stopped is None, "stop_reason": stopped,
            "states_discovered": len(parents), "states_expanded": len(graph),
            "edges": sum(map(len, graph.values())), "short_cores_checked": short_checked,
            "short_cores_total": short_total,
            "short_cores_excluded_by_congruence": short_total - short_checked,
            "short_core_filter_proof": "docs/core-period-congruences.md",
            "initial_states": [index[s] for s in initial],
            "states": [{"id": index[s], "state": s,
                        "odd_center": finish_middle(base, radius, s),
                        "edges": [{"target": index[e[0]], "low": e[1], "high": e[2],
                                   "even_center": even_center(base, radius, s, e)}
                                  for e in graph.get(s, [])],
                        "expanded": s in graph} for s in parents],
            "witnesses": sorted(witnesses, key=lambda x: (x["width"], x["digits_most_first"])),
            "elapsed_seconds": time.monotonic()-started}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", nargs="+", type=int, default=[2, 14, 20, 24, 26, 36])
    parser.add_argument("--radius", type=int, default=2)
    parser.add_argument("--max-states", type=int, default=100000)
    parser.add_argument("--max-seconds", type=float, default=30,
                        help="graph expansion seconds; initialization and short cores run separately")
    parser.add_argument("--output", type=Path, default=Path("results/long_core_return_automata.json"))
    args = parser.parse_args()
    rows = []
    for base in args.bases:
        row = analyze(base, args.radius, args.max_states, args.max_seconds)
        rows.append(row)
        print(json.dumps({k: v for k, v in row.items() if k not in ("states", "witnesses", "initial_states")}), flush=True)
    report = {"experiment": "longer_folded_core_returns", "radius": args.radius,
              "proof_document": "docs/long-core-returns.md", "rows": rows,
              "scope": "exact F^(2r)(W)=(b-1)^r W 0^r with every width constraint"}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    encoded = json.dumps(report, separators=(",", ":"))+"\n"
    if args.output.suffix == ".gz":
        with gzip.open(args.output, "wt", encoding="utf-8") as stream:
            stream.write(encoded)
    else:
        args.output.write_text(encoded, encoding="utf-8")


if __name__ == "__main__":
    main()
