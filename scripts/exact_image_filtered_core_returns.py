"""Bounded longer-return graphs using the exact normalized image language."""

import argparse
from collections import deque
import gzip
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/"scripts"))

from lychrelf.core_congruences import return_progression
from lychrelf.core_exact_image import (
    advance_first_layer_mask, exact_image_center, exact_image_words,
    saturated_initial_mask,
)
from endpoint_pruned_core_returns import arithmetic_tables
from image_filtered_core_returns import (
    initial_state as old_initial, transitions as old_edges,
    odd_center as old_odd, even_center as old_even, short_core_dependency,
)
from long_core_return_automaton import scalar_return, unfold


def initial_state(base, radius):
    return saturated_initial_mask(base), old_initial(base, radius)


def transitions(base, radius, state):
    mask, old = state
    paired_low = old[2][2][2][-1]
    for target, low, high in old_edges(base, radius, old):
        pair_sum = paired_low-old[0]+base*target[0]
        next_mask = advance_first_layer_mask(base, pair_sum, mask)
        if next_mask:
            yield (next_mask, target), low, high


def odd_center(base, radius, state):
    mask, old = state
    digit = old[2][2][2][-1]
    return (exact_image_center(base, digit, (*old[:2], mask))
            and old_odd(base, radius, old))


def even_center(base, radius, source, edge):
    (mask, old_target), low, high = edge
    return (exact_image_center(base, None, (*old_target[:2], mask))
            and old_even(base, radius, source[1], (old_target, low, high)))


def check_short_widths(base, radius, maximum_candidates, maximum_seconds):
    """Complete only explicitly bounded, phase-selected short widths.

The previous arbitrary-period theorem is reused for widths it covers.
New widths enumerate the exact-image language before a radius-specific
checksum and scalar return test. A cap always leaves that width unresolved.
"""
    dependency = short_core_dependency(base, radius)
    summary = json.loads((ROOT/"results/normalized_core_termination.json").read_text())
    prior = {row["initial_width"] for row in summary["rows"]
             if row["base"] == base and row["status"] == "all_candidates_terminate"}
    rows = []
    for width in range(2*radius-1):
        if width in prior:
            rows.append({"width": width, "status": "previous_arbitrary_period_exclusion"})
            continue
        started = time.monotonic()
        candidates = tested = 0
        witnesses = []
        progression = return_progression(base, radius, width)
        stopped = None
        for value in exact_image_words(base, width, ((base+1)//2,)):
            if candidates >= maximum_candidates or time.monotonic()-started > maximum_seconds:
                stopped = "candidate_limit" if candidates >= maximum_candidates else "time_limit"
                break
            candidates += 1
            if progression is None or value % progression[1] != progression[0]:
                continue
            tested += 1
            word = [value//base**i % base for i in reversed(range(width))]
            if scalar_return(base, radius, word):
                witnesses.append(word)
        rows.append({"width": width, "status": "unresolved_budget" if stopped else
                     "return_exists" if witnesses else "complete_phase_selected_exclusion",
                     "stop_reason": stopped, "image_candidates": candidates,
                     "scalar_candidates": tested, "witnesses": witnesses,
                     "elapsed_seconds": time.monotonic()-started})
    complete = all(row["status"] in ("previous_arbitrary_period_exclusion",
                                     "complete_phase_selected_exclusion") for row in rows)
    return {"complete_exclusion": complete, "previous_dependency": dependency,
            "maximum_candidates_per_new_width": maximum_candidates,
            "maximum_seconds_per_new_width": maximum_seconds,
            "budget_scope": "checked between emitted image candidates",
            "rows": rows}


def analyze(base, radius, max_states=10000, max_seconds=10,
            max_short_candidates=1000000, max_short_seconds=10):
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
        word = unfold((base+1)//2, path, even=final_edge is not None)
        assert scalar_return(base, radius, word)
        witnesses.append({"width": len(word), "digits_most_first": word})

    while queue:
        if len(parents) > max_states or time.monotonic()-started > max_seconds:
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
                        and arithmetic_tables(base, radius, target[1][2]) is None):
                    discarded += 1
                    continue
                parents[target] = source, edge
                queue.append(target)
            kept.append(edge)
        graph[source] = kept
    elapsed = time.monotonic()-started
    short = check_short_widths(base, radius, max_short_candidates, max_short_seconds)
    index = {state: i for i, state in enumerate(parents)}
    found = bool(witnesses or any(row.get("witnesses") for row in short["rows"]))
    return {
        "base": base, "radius": radius,
        "status": "return_exists" if found else "search_budget_exhausted" if stopped else
                  "no_return_at_any_core_width" if short["complete_exclusion"] else
                  "complete_long_core_graph_short_widths_unresolved",
        "complete_graph": stopped is None, "stop_reason": stopped,
        "states_discovered": len(parents), "states_expanded": len(graph),
        "edges": sum(map(len, graph.values())), "discarded_certified_dead_edges": discarded,
        "maximum_states_requested": max_states, "maximum_seconds_requested": max_seconds,
        "budget_scope": "checked between complete state expansions",
        "elapsed_graph_seconds": elapsed, "short_widths": short,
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
    parser.add_argument("--radius", type=int, default=5)
    parser.add_argument("--max-states", type=int, default=10000)
    parser.add_argument("--max-seconds", type=float, default=10)
    parser.add_argument("--max-short-candidates", type=int, default=1000000)
    parser.add_argument("--max-short-seconds", type=float, default=10)
    parser.add_argument("--output", type=Path,
                        default=ROOT/"results/exact_image_filtered_radius5_graphs.json.gz")
    args = parser.parse_args()
    if (any(base < 2 for base in args.bases) or min(args.radius, args.max_states,
            args.max_seconds, args.max_short_candidates, args.max_short_seconds) <= 0):
        parser.error("invalid base, radius, or resource cap")
    rows = []
    for base in args.bases:
        row = analyze(base, args.radius, args.max_states, args.max_seconds,
                      args.max_short_candidates, args.max_short_seconds)
        rows.append(row)
        print(json.dumps({key: value for key, value in row.items()
                          if key not in ("states", "witnesses")}), flush=True)
    result = {"experiment": "exact_normalized_core_image_filter",
              "proof_document": "docs/core-exact-image-language.md", "rows": rows,
              "scope": "Explicitly capped fixed-radius graphs and exact or capped phase-selected short-width enumeration; no all-period claim."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(args.output, "wt", encoding="utf-8") as stream:
        json.dump(result, stream, separators=(",", ":"))
        stream.write("\n")


if __name__ == "__main__":
    main()
