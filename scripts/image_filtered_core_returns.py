"""Long core-return graphs with an exact four-state preimage-language filter."""

import argparse
from collections import deque
import gzip
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))
from lychrelf.core_image_language import allowed_image_high_digits, image_center
from endpoint_pruned_core_returns import (
    initial_state as endpoint_initial, arithmetic_tables, endpoint_update,
    is_even_center as endpoint_even, is_odd_center as endpoint_odd,
)
from long_core_return_automaton import scalar_return, unfold


def initial_state(base, radius):
    return (1, 0, endpoint_initial(base, radius))


def transitions(base, radius, state):
    virtual_left, virtual_right, wrapped = state
    stage, old_front, original = wrapped
    depth, old_highs, low_queue, high_queue, old_carries = original
    layers = 2 * radius
    tables = arithmetic_tables(base, radius, wrapped)
    if tables is None:
        return
    high_options = allowed_image_high_digits(base, low_queue[-1],
                                             (virtual_left, virtual_right))
    if stage == 1:
        q = (base + 1) // 2
        high_options = tuple((h, c) for h, c in high_options if h in (q - 1, q))

    def visit(j, low, highs, carries, front, pending, last_digit):
        for next_low, next_high, new_carries in tables[j].get(pair_sum if j == 0 else low, ()):
            update = endpoint_update(base, radius, stage, old_front, j + 1,
                                     next_low, next_high, front, pending, last_digit)
            if update is None:
                continue
            new_front, new_pending, new_last = update
            next_carries = carries + new_carries
            if j + 1 == layers:
                if stage == radius and new_front != layers:
                    continue
                for low_input, high_input, virtual in input_pairs:
                    target_high = (base - 1 if depth < radius else
                                   high_queue[0] if radius > 1 else high_input)
                    if next_high != target_high:
                        continue
                    next_lows = (low_queue + (low_input,))[-radius:]
                    next_highs_queue = ((high_queue + (high_input,))[-(radius-1):]
                                        if radius > 1 else ())
                    raw_target = (min(radius, depth + 1), highs, next_lows,
                                  next_highs_queue, next_carries)
                    endpoint_target = (min(radius + 1, stage + 1), new_front, raw_target)
                    yield (virtual[0], virtual[1], endpoint_target), low_input, high_input
            else:
                yield from visit(j + 1, next_low, highs + (next_high,), next_carries,
                                 new_front, new_pending, new_last)

    for pair_sum in tables[0]:
        input_pairs = tuple((pair_sum - high, high, virtual)
                            for high, virtual in high_options
                            if 0 <= pair_sum - high < base)
        if input_pairs:
            yield from visit(0, 0, (), (), old_front, False, None)


def odd_center(base, radius, state):
    left, right, wrapped = state
    center = wrapped[2][2][-1]
    return image_center(base, center, (left, right)) and endpoint_odd(base, radius, wrapped)


def even_center(base, radius, source, edge):
    target, low, high = edge
    return (image_center(base, None, target[:2])
            and endpoint_even(base, radius, source[2], (target[2], low, high)))


def short_core_dependency(base, radius):
    """Use the already independently audited, period-independent theorem."""
    summary_path = ROOT / "results/normalized_core_termination.json"
    audit_path = ROOT / "results/normalized_core_termination_validation.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8"))
    audit = json.loads(audit_path.read_text(encoding="utf-8"))
    assert audit["status"] == "independent_normalized_core_termination_audit_passed"
    wanted = range(2 * radius - 1)
    rows = {row["initial_width"]: row for row in summary["rows"] if row["base"] == base}
    complete = all(width in rows and rows[width]["status"] == "all_candidates_terminate"
                   for width in wanted)
    return {"complete_exclusion": complete, "maximum_short_width": 2 * radius - 2,
            "method": "previous period-independent normalized-core termination theorem",
            "proof_document": "docs/normalized-core-termination.md",
            "audit_artifact": str(audit_path.relative_to(ROOT)),
            "audited_source_sha256": audit["source_sha256"]}


def analyze(base, radius, max_states=10_000, max_seconds=10):
    if base < 2 or radius < 1 or max_states < 1 or max_seconds <= 0:
        raise ValueError("invalid graph parameters")
    dependency = short_core_dependency(base, radius)
    started = time.monotonic()
    initial = initial_state(base, radius)
    parents = {initial: (None, None)}
    queue = deque([initial])
    graph, witnesses = {}, []
    stopped = None
    discarded = 0

    def add_witness(source, final_edge=None):
        path = [] if final_edge is None else [final_edge]
        current = source
        while parents[current][0] is not None:
            previous, edge = parents[current]
            path.append(edge)
            current = previous
        path.reverse()
        word = unfold((base + 1) // 2, path, even=final_edge is not None)
        assert scalar_return(base, radius, word)
        witnesses.append({"width": len(word), "digits_most_first": word,
                          "center": "even" if final_edge else "odd"})

    while queue:
        if len(parents) > max_states or time.monotonic() - started > max_seconds:
            stopped = "state_limit" if len(parents) > max_states else "time_limit"
            break
        source = queue.popleft()
        if odd_center(base, radius, source):
            add_witness(source)
        kept = []
        for edge in transitions(base, radius, source):
            accepted_even = even_center(base, radius, source, edge)
            if accepted_even:
                add_witness(source, edge)
            target = edge[0]
            if target not in parents:
                if (not accepted_even and not odd_center(base, radius, target)
                        and arithmetic_tables(base, radius, target[2]) is None):
                    discarded += 1
                    continue
                parents[target] = source, edge
                queue.append(target)
            kept.append(edge)
        graph[source] = kept
    index = {state: i for i, state in enumerate(parents)}
    complete = stopped is None
    return {
        "base": base, "radius": radius,
        "status": "return_exists" if witnesses else (
            "search_budget_exhausted" if stopped else
            "no_return_at_any_core_width" if dependency["complete_exclusion"] else
            "complete_long_core_graph_short_widths_unresolved"),
        "complete_graph": complete, "stop_reason": stopped,
        "short_core_dependency": dependency,
        "states_discovered": len(parents), "states_expanded": len(graph),
        "edges": sum(map(len, graph.values())), "discarded_certified_dead_edges": discarded,
        "maximum_states_requested": max_states, "maximum_seconds_requested": max_seconds,
        "budget_scope": "checked between complete state expansions",
        "elapsed_seconds": time.monotonic() - started,
        "initial_state": 0,
        "states": [{"id": index[state], "state": state, "expanded": state in graph,
                    "odd_center": odd_center(base, radius, state),
                    "edges": [{"target": index[edge[0]], "low": edge[1], "high": edge[2],
                               "even_center": even_center(base, radius, state, edge)}
                              for edge in graph.get(state, [])]}
                   for state in parents],
        "witnesses": witnesses,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, nargs="+", default=[14, 20, 24, 36])
    parser.add_argument("--radius", type=int, default=4)
    parser.add_argument("--max-states", type=int, default=10_000)
    parser.add_argument("--max-seconds", type=float, default=10)
    parser.add_argument("--output", type=Path, default=ROOT / "results/image_filtered_radius4_graphs.json.gz")
    args = parser.parse_args()
    rows = []
    for base in args.bases:
        row = analyze(base, args.radius, args.max_states, args.max_seconds)
        rows.append(row)
        print(json.dumps({key: val for key, val in row.items() if key not in ("states", "witnesses")}), flush=True)
    result = {"experiment": "incremented_reverse_add_image_language_filter",
              "proof_document": "docs/core-image-language.md", "rows": rows,
              "scope": "Complete or explicitly bounded fixed-radius graphs; short-width theorem dependencies recorded per base."}
    encoded = json.dumps(result, separators=(",", ":")) + "\n"
    args.output.parent.mkdir(parents=True, exist_ok=True)
    if args.output.suffix == ".gz":
        with gzip.open(args.output, "wt", encoding="utf-8") as stream:
            stream.write(encoded)
    else:
        args.output.write_text(encoded, encoding="utf-8")


if __name__ == "__main__":
    main()
