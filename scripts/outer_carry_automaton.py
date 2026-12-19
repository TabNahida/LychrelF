"""Decide outer-shell existence at every width using at most 18*b states.

The finite transducer is proved necessary and sufficient in
``docs/outer-carry-language.md``. It recognizes the outer equations of
``docs/base26-core-analysis.md``, not complete Lychrel constructions.
"""

import argparse
from collections import deque
import json
from pathlib import Path


def transitions(base, state, initial=False):
    """Return legal next states and the derived suffix/output digits.

    A state is (current U digit, reverse doubling carry, addition carry,
    reverse subtraction carry). The first column uses different constants
    from all subsequent nonfinal columns.
    """
    digit, doubled_carry, addition_carry, signed_carry = state
    constant = 0 if initial else base - 1
    for next_doubled_carry in range(3):
        suffix_digit = constant + base * doubled_carry - 2 * digit - next_doubled_carry
        if not 0 <= suffix_digit < base:
            continue
        next_addition_carry, output_digit = divmod(suffix_digit + digit + addition_carry, base)
        for next_signed_carry in (-1, 0, 1):
            next_digit = (constant + base * signed_carry - digit
                          + output_digit - next_signed_carry)
            if 0 <= next_digit < base:
                yield {
                    "target": (next_digit, next_doubled_carry,
                               next_addition_carry, next_signed_carry),
                    "suffix_digit_least_first": suffix_digit,
                    "output_digit_least_first": output_digit,
                }


def accepting(base, state):
    digit, doubled_carry, addition_carry, signed_carry = state
    return (addition_carry == signed_carry == 0
            and 2 * digit == base - 2 + base * doubled_carry)


def analyze_base(base):
    """Exhaust the whole finite state graph, with no word-length cutoff."""
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("base must be an integer at least 2")
    initial_state = (1, 1, 0, 0)
    initial_edges = list(transitions(base, initial_state, initial=True))
    paths = {}
    queue = deque()
    for edge in initial_edges:
        state = edge["target"]
        if state not in paths:
            paths[state] = [1, state[0]]
            queue.append(state)
    graph = {}
    while queue:
        state = queue.popleft()
        graph[state] = list(transitions(base, state))
        for edge in graph[state]:
            target = edge["target"]
            if target not in paths:
                paths[target] = paths[state] + [target[0]]
                queue.append(target)
    targets = {state for state in graph if accepting(base, state)}
    reverse_edges = {state: [] for state in graph}
    for source, edges in graph.items():
        for edge in edges:
            reverse_edges[edge["target"]].append(source)
    useful = set(targets)
    queue = deque(sorted(targets))
    while queue:
        state = queue.popleft()
        for predecessor in reverse_edges[state]:
            if predecessor not in useful:
                useful.add(predecessor)
                queue.append(predecessor)
    report = {
        "base": base,
        "status": "outer_shell_exists" if targets else "no_outer_shell_at_any_width",
        "scope": "all prefix widths a >= 2 in the stated outer-shell architecture",
        "state_bound": 18 * base,
        "reachable_state_count": len(graph),
        "coaccessible_state_count": len(useful),
        "initial_state": list(initial_state),
        "initial_edges": initial_edges,
        "accepting_states": [list(s) for s in sorted(targets)],
        "states": [{"state": list(s), "accepting": s in targets,
                    "can_reach_acceptance": s in useful, "edges": graph[s]}
                   for s in sorted(graph)],
    }
    if targets:
        shortest = min((paths[s] for s in targets), key=lambda ds: (len(ds), ds))
        report["shortest_U_digits"] = shortest
        report["minimum_prefix_width"] = len(shortest)
        if base <= 36:
            alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
            report["shortest_U"] = "".join(alphabet[d] for d in shortest)
        # Certify a simple complete language only if every useful transition
        # has exactly one successor, the sole cycle is a maximum-digit loop,
        # and acceptance occurs only immediately before that loop and on it.
        starts = [e["target"] for e in initial_edges if e["target"] in useful]
        if len(starts) == 1:
            seen = []
            current = starts[0]
            deterministic = True
            while current not in seen:
                seen.append(current)
                outgoing = [e["target"] for e in graph[current] if e["target"] in useful]
                if len(outgoing) != 1:
                    deterministic = False
                    break
                current = outgoing[0]
            if (deterministic and current == seen[-1] and current[0] == base - 1
                    and set(seen) == useful and len(seen) >= 2
                    and {i for i, s in enumerate(seen) if s in targets}
                    == {len(seen) - 2, len(seen) - 1}):
                prefix = [1] + [s[0] for s in seen[:-1]]
                report["complete_language"] = {
                    "form": "U_min followed by zero or more maximum digits",
                    "U_min_digits": prefix,
                    "tail_digit": base - 1,
                    "tail_repetitions": "every integer j >= 0",
                    "coaccessible_path": [list(s) for s in seen],
                    "final_state_has_only_a_self_loop": True,
                }
                assert prefix == shortest
    assert len(graph) <= report["state_bound"]
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--min-base", type=int, default=2)
    parser.add_argument("--max-base", type=int, default=36)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not 2 <= args.min_base <= args.max_base:
        parser.error("require 2 <= min-base <= max-base")
    rows = [analyze_base(base) for base in range(args.min_base, args.max_base + 1)]
    report = {
        "status": "exact_finite_state_outer_language_classification",
        "minimum_base": args.min_base, "maximum_base": args.max_base,
        "prefix_width_bound": None,
        "proof_document": "docs/outer-carry-language.md",
        "complete_lychrel_construction_claimed": False,
        "rows": rows,
    }
    encoded = json.dumps(report, indent=2) + "\n"
    if args.output:
        args.output.write_text(encoded)
        print(json.dumps({"bases_with_outer_shells": [r["base"] for r in rows if r["accepting_states"]],
                          "minimum_widths": {str(r["base"]): r["minimum_prefix_width"]
                                             for r in rows if r["accepting_states"]},
                          "prefix_width_bound": None}))
    else:
        print(encoded, end="")


if __name__ == "__main__":
    main()
