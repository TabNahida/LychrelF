"""Exact existence reduction for folded core-return graphs.

A cycle is rotated to a phase immediately before a padding absorption.
Intermediate padding depths are nondecreasing, so their unresolved
normalized endpoints form one suffix of the phase indices. This finite
front is forgotten after radius+1 inward layers. The original core
arithmetic and center equations are unchanged.
"""

import argparse
from collections import deque
import gzip
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from lychrelf.core_congruences import candidate_values
from lychrelf.core_endpoints import endpoint_ladder, normalize_core
from long_core_return_automaton import (
    even_center, finish_middle, scalar_return, unfold,
)


def initial_state(base, radius):
    """The unique exterior carry state before a padding absorption."""
    layers = 2 * radius
    q = (base + 1) // 2
    first = (1, int(base % 2 == 0), 1, 0)
    original = (1, (base - 1,) * (layers - 1), (q,), (),
                first + (0, 1, 1, 0) * (layers - 1))
    # Inward stage, last resolved phase, original folded state.
    return (1, 0, original)


def endpoint_update(base, radius, stage, old_front, phase, low, high,
                    front, pending, last_new_digit):
    """Check one newly exposed intermediate endpoint pair."""
    if stage > radius or phase <= old_front:
        return front, pending, last_new_digit
    is_padding = low == 0 and high == base - 1
    if pending:
        return (front, pending, last_new_digit) if is_padding else None
    if is_padding:
        if last_new_digit is not None and last_new_digit != (base + 1) // 2:
            return None
        return front, True, last_new_digit
    if low not in endpoint_ladder(base) or high not in (low - 1, low):
        return None
    return phase, False, low


def arithmetic_tables(base, radius, wrapped):
    """Solve the phase-low constraints backwards before enumerating digits.

    Each table is keyed by the incoming low digit, except table zero,
    which is keyed by the sum of the two new input digits. Endpoint-front
    restrictions are deliberately left to the forward pass. Empty tables
    therefore certify that no outgoing folded edge exists.
    """
    _, _, state = wrapped
    depth, highs, low_queue, high_queue, carries = state
    layers = 2 * radius
    target_low = 0 if depth < radius else low_queue[0]
    target_high = (base - 1 if depth < radius else
                   high_queue[0] if radius > 1 else None)
    tables = [None] * layers
    allowed = {target_low}
    for j in reversed(range(layers)):
        c_l, c_r, d_l, d_r = carries[4*j:4*j+4]
        table = {}
        for incoming in range(2 * base - 1 if j == 0 else base):
            pair = incoming if j == 0 else incoming + highs[j-1]
            new_c_l, z_l = divmod(pair + c_l, base)
            options = []
            for new_c_r in (0, 1):
                z_r = pair + new_c_r - base * c_r
                if not 0 <= z_r < base:
                    continue
                z_pair = z_l + z_r
                new_d_l, next_low = divmod(z_pair + d_l, base)
                if next_low not in allowed:
                    continue
                for new_d_r in (0, 1):
                    next_high = z_pair + new_d_r - base * d_r
                    if not 0 <= next_high < base:
                        continue
                    if j == layers - 1 and target_high is not None and next_high != target_high:
                        continue
                    options.append((next_low, next_high,
                                    (new_c_l, new_c_r, new_d_l, new_d_r)))
            if options:
                table[incoming] = tuple(options)
        if not table:
            return None
        tables[j] = table
        allowed = set(table)
    return tables


def transitions(base, radius, wrapped):
    stage, old_front, state = wrapped
    depth, old_highs, low_queue, high_queue, old_carries = state
    layers = 2 * radius
    target_low = 0 if depth < radius else low_queue[0]
    q = (base + 1) // 2
    tables = arithmetic_tables(base, radius, wrapped)
    if tables is None:
        return

    def visit(j, low, highs, carries, front, pending, last_digit):
        for next_low, next_high, new_carries in tables[j].get(pair_sum if j == 0 else low, ()):
            updated = endpoint_update(base, radius, stage, old_front,
                                      j + 1, next_low, next_high,
                                      front, pending, last_digit)
            if updated is None:
                continue
            new_front, new_pending, new_last = updated
            next_carries = carries + new_carries
            if j + 1 == layers:
                if stage == radius and new_front != layers:
                    continue
                for low_input, high_input in input_pairs:
                    target_high = (base - 1 if depth < radius else
                                   high_queue[0] if radius > 1 else high_input)
                    if next_high != target_high:
                        continue
                    next_lows = (low_queue + (low_input,))[-radius:]
                    next_highs_queue = ((high_queue + (high_input,))[-(radius-1):]
                                        if radius > 1 else ())
                    original_target = (min(radius, depth + 1), highs, next_lows,
                                       next_highs_queue, next_carries)
                    target = (min(radius + 1, stage + 1), new_front, original_target)
                    yield target, low_input, high_input
            else:
                yield from visit(j + 1, next_low, highs + (next_high,),
                                 next_carries, new_front, new_pending, new_last)

    for pair_sum in tables[0]:
        input_pairs = tuple(
            (pair_sum - high, high)
            for high in ((q - 1, q) if stage == 1 else range(base))
            if 0 <= pair_sum - high < base)
        if input_pairs:
            yield from visit(0, 0, (), (), old_front, False, None)


def is_even_center(base, radius, source, edge):
    return even_center(base, radius, source[2], (edge[0][2], edge[1], edge[2]))


def is_odd_center(base, radius, state):
    return finish_middle(base, radius, state[2])


def analyze(base, radius, max_states=100_000, max_seconds=30):
    if base < 2 or radius < 1 or max_states < 1 or max_seconds <= 0:
        raise ValueError("invalid graph parameters")
    started = time.monotonic()
    initial = initial_state(base, radius)
    parents = {initial: (None, None)}
    graph = {}
    queue = deque([initial])
    witnesses = []
    stopped = None
    discarded_dead_edges = 0

    def add_witness(state, final_edge=None):
        path = [] if final_edge is None else [final_edge]
        current = state
        while parents[current][0] is not None:
            predecessor, edge = parents[current]
            path.append(edge)
            current = predecessor
        path.reverse()
        word = unfold(initial[2][2][0], path, even=final_edge is not None)
        assert scalar_return(base, radius, word)
        assert word[-1] == (base + 1) // 2 and word[0] in (word[-1] - 1, word[-1])
        witnesses.append({"width": len(word), "digits_most_first": word,
                          "center": "even" if final_edge else "odd"})

    while queue:
        if len(parents) > max_states or time.monotonic() - started > max_seconds:
            stopped = "state_limit" if len(parents) > max_states else "time_limit"
            break
        state = queue.popleft()
        if is_odd_center(base, radius, state):
            add_witness(state)
        kept = []
        for edge in transitions(base, radius, state):
            even_accept = is_even_center(base, radius, state, edge)
            if even_accept:
                add_witness(state, edge)
            target = edge[0]
            if target not in parents:
                if (not even_accept and not is_odd_center(base, radius, target)
                        and arithmetic_tables(base, radius, target) is None):
                    discarded_dead_edges += 1
                    continue
                parents[target] = state, edge
                queue.append(target)
            kept.append(edge)
        graph[state] = kept
    graph_elapsed = time.monotonic() - started

    # Short cores are checked directly with the same chosen cycle phase.
    short_count = short_candidates = 0
    q = (base + 1) // 2
    for width in range(2 * radius - 1):
        for value in candidate_values(base, radius, width):
            short_candidates += 1
            if not width or value % base != q:
                continue
            if value // base**(width - 1) not in (q - 1, q):
                continue
            short_count += 1
            word = [(value // base**i) % base for i in reversed(range(width))]
            if scalar_return(base, radius, word):
                # Require the chosen phase to absorb at least one pair.
                from search_shell_core_map import core_step
                first, _, failure = core_step(value, base, width)
                assert failure is None
                if normalize_core(first, base, width + 1)[2] == 0:
                    continue
                witnesses.append({"width": width, "digits_most_first": word,
                                  "center": "direct_short_core"})
    index = {state: i for i, state in enumerate(parents)}
    return {
        "base": base, "radius": radius,
        "status": "return_exists" if witnesses else (
            "search_budget_exhausted" if stopped else "no_return_at_any_core_width"),
        "complete_graph": stopped is None, "stop_reason": stopped,
        "states_discovered": len(parents), "states_expanded": len(graph),
        "edges": sum(map(len, graph.values())),
        "discarded_edges_to_certified_dead_ends": discarded_dead_edges,
        "maximum_states_requested": max_states, "maximum_seconds_requested": max_seconds,
        "graph_seconds": graph_elapsed, "total_seconds": time.monotonic() - started,
        "budget_scope": "between complete state expansions; filtered short cores are separate",
        "short_congruence_candidates": short_candidates, "short_cores_evaluated": short_count,
        "initial_state": 0,
        "states": [{"id": index[state], "state": state,
                    "expanded": state in graph,
                    "odd_center": is_odd_center(base, radius, state),
                    "edges": [{"target": index[edge[0]], "low": edge[1], "high": edge[2],
                               "even_center": is_even_center(base, radius, state, edge)}
                              for edge in graph.get(state, [])]}
                   for state in parents],
        "witnesses": sorted(witnesses, key=lambda w: (w["width"], w["digits_most_first"])),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, nargs="+", default=[14, 20, 24, 36])
    parser.add_argument("--radius", type=int, default=3)
    parser.add_argument("--max-states", type=int, default=100_000)
    parser.add_argument("--max-seconds", type=float, default=30)
    parser.add_argument("--output", type=Path, default=ROOT / "results/endpoint_pruned_radius3_graphs.json.gz")
    args = parser.parse_args()
    rows = []
    for base in args.bases:
        row = analyze(base, args.radius, args.max_states, args.max_seconds)
        rows.append(row)
        print(json.dumps({k: v for k, v in row.items() if k not in ("states", "witnesses")}), flush=True)
    result = {"experiment": "cycle_rotation_and_endpoint_front_pruning",
              "proof_document": "docs/core-endpoint-graph-reduction.md", "rows": rows,
              "scope": "Exact existence reduction, not equality of the accepted word languages."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    encoded = json.dumps(result, separators=(",", ":")) + "\n"
    if args.output.suffix == ".gz":
        with gzip.open(args.output, "wt", encoding="utf-8") as stream:
            stream.write(encoded)
    else:
        args.output.write_text(encoded, encoding="utf-8")


if __name__ == "__main__":
    main()
