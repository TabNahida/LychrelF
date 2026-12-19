"""Construct quotient outer shells and run explicitly bounded core probes."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.set_int_max_str_digits(0)

from lychrelf.core_return_recurrence import initial_states, inward_edges, odd_center
from lychrelf.quotient_outer_bases import family_parameters, inverse_three_certificate
from parametric_core_bases import check_word
from probe_outer_bases import scalar_criterion, verify_original_equations


def core_probe(base, state_cap=60000, time_cap=8.0):
    """Breadth-first positive search; caps never imply nonexistence.

    Every odd center in a layer is tested before any even center. A
    positive stop therefore certifies minimum width, including both
    parities. Each source's full outgoing set is generated atomically.
    """
    start = time.monotonic()
    initial = sorted(initial_states(base))
    parent = {state: None for state in initial}
    frontier, depth, edge_count, processed = initial, 0, 0, 0
    layers = []

    def witness(state, even_edge=None):
        chain, highs = [state], []
        while parent[state] is not None:
            previous, high = parent[state]
            highs.append(high)
            chain.append(previous)
            state = previous
        chain.reverse(); highs.reverse()
        lows = [item[0] for item in chain]
        if even_edge is None:
            word = highs + list(reversed(lows))
        else:
            target, _, high, _ = even_edge
            word = highs + [high] + list(reversed(lows))
        return check_word(base, word)

    def finish(status, **extra):
        return {"base": base, "status": status, "state_cap": state_cap,
                "time_cap_seconds": time_cap, "states_seen": len(parent),
                "sources_expanded": processed, "edges_generated": edge_count,
                "layers": layers, "current_depth": depth,
                "current_layer_size": len(frontier),
                "elapsed_seconds": time.monotonic() - start, **extra}

    while frontier:
        for state in frontier:
            if time.monotonic() - start >= time_cap:
                return finish("time_cap_incomplete", phase="odd_centers")
            if odd_center(base, state):
                return finish("positive_minimum_width", witness=witness(state),
                              minimum_core_width=2 * depth + 1)
        following = []
        for offset, state in enumerate(frontier):
            if time.monotonic() - start >= time_cap:
                return finish("time_cap_incomplete", phase="outgoing_edges",
                              current_layer_sources_expanded=offset)
            edges = sorted(inward_edges(base, state))
            processed += 1; edge_count += len(edges)
            for edge in edges:
                if edge[3]:
                    return finish("positive_minimum_width", witness=witness(state, edge),
                                  minimum_core_width=2 * depth + 2)
            unseen = [(target, high) for target, _, high, _ in edges if target not in parent]
            if len(parent) + len(unseen) > state_cap:
                return finish("state_cap_incomplete", phase="outgoing_edges",
                              current_layer_sources_expanded=offset + 1,
                              unretained_new_targets=len(unseen))
            for target, high in unseen:
                parent[target] = (state, high)
                following.append(target)
        layers.append({"depth": depth, "source_states": len(frontier),
                       "new_states": len(following), "cumulative_edges": edge_count})
        frontier = following; depth += 1
    return finish("complete_graph_no_core", scope="Every core width at this one fixed base.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximum-index", type=int, default=6)
    parser.add_argument("--core-indices", type=int, nargs="*", default=[0, 1, 2])
    parser.add_argument("--state-cap", type=int, default=60000)
    parser.add_argument("--time-cap", type=float, default=8.0)
    parser.add_argument("--output", type=Path,
                        default=ROOT / "results/quotient_outer_family.json")
    args = parser.parse_args()
    if args.maximum_index < 0 or args.state_cap < 4 or args.time_cap <= 0:
        parser.error("invalid finite control limits")
    rows = []
    for index in range(args.maximum_index + 1):
        row = inverse_three_certificate(index)
        outer = scalar_criterion(row["base"], retain_path=True)
        assert outer["outer_shell_exists"]
        assert outer["minimum_prefix_width"] == row["minimum_outer_width"]
        values = verify_original_equations(row["base"], outer["shortest_U_digits"])
        row.update({"scalar_construction": outer,
                    "outer_values": dict(zip(("u", "v", "p", "t"), map(str, values))),
                    "original_outer_equations_checked": 4})
        rows.append(row)
    probes = []
    for index in args.core_indices:
        row = core_probe(family_parameters(index)["base"], args.state_cap, args.time_cap)
        row["family_index"] = index
        probes.append(row)
        print(json.dumps({k: v for k, v in row.items() if k not in ("layers", "witness")}), flush=True)
    sources = ["lychrelf/quotient_outer_bases.py", "scripts/probe_quotient_outer_family.py",
               "scripts/probe_outer_bases.py", "lychrelf/core_return_recurrence.py",
               "scripts/parametric_core_bases.py"]
    report = {"status": "quotient_outer_family_with_separate_bounded_core_probes",
              "recurrence": {"initial_base": 26, "multiplier": 4096, "offset": 14490},
              "outer_samples": rows, "core_probes": probes,
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "The all-index shortest outer-shell theorem is proved separately. Finite outer samples are controls. Capped core probes do not imply nonexistence or an all-index core result."}
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"output": str(args.output), "outer_samples": len(rows)}))


if __name__ == "__main__":
    main()
