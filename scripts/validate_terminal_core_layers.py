"""Independently rebuild streamed terminal centers with 256-carry equations.

This validator does not import the producer or the eliminated transition
generator. Every preterminal frontier and terminal center is reconstructed.
"""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import os
from time import monotonic

from parametric_core_bases import Domain, odd_domain, starts, transitions
from validate_parametric_core_layers import audit_paths, fingerprint

ROOT = Path(__file__).resolve().parents[1]
INPUT = "results/terminal_core_layers_width17.json"


def reconstruct_partition(task):
    states, width, maximum = task
    terminal = width+2 >= maximum
    following, accepted = set(), Counter()
    edges = query_sum = odd_queries = 0

    def accept(domain, n, parity):
        if domain is not None:
            assert domain.lower == domain.upper and domain.lower % 3 != 1
            accepted[domain.lower, n, parity] += 1

    def encode(state, domain):
        return ([state[0].a, state[0].c, state[0].denominator],
                [state[1].a, state[1].c, state[1].denominator], list(state[2:]), domain.record())

    for state, domain in states:
        accept(odd_domain(state, domain), width, "odd")
        if width+1 <= maximum:
            for target, td, low, high, even in transitions(state, domain):
                edges += 1
                accept(even, width+1, "even")
                if terminal:
                    odd = odd_domain(target, td) if width+2 <= maximum else None
                    if width+2 <= maximum:
                        odd_queries += 1
                        accept(odd, width+2, "odd")
                    query = [encode(state, domain), encode(target, td),
                             [high.a, high.c, high.denominator],
                             even.record() if even else None, odd.record() if odd else None]
                    encoded = json.dumps(query, separators=(",", ":")).encode()
                    query_sum = (query_sum+int.from_bytes(sha256(encoded).digest(), "big")) % (1 << 256)
                else:
                    following.add((target, td))
    return following, accepted, edges, query_sum, odd_queries, len(states)


def main():
    data = json.loads((ROOT/INPUT).read_text())
    assert data["status"] == "terminal_stream_all_base_bounded_width_classification"
    assert data["cap"] is None and data["base_cutoff"] is None
    assert data["minimum_widths_proved"]
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    frontier = {(state, Domain()) for state in starts()}
    accepted, layers, minimum = Counter(), [], {}
    maximum = data["maximum_core_width"]
    assert maximum == 17 and len(data["layers"]) == 8
    started = monotonic()

    workers = min(16, os.cpu_count() or 1)
    pool = ProcessPoolExecutor(max_workers=workers)

    for depth, saved in enumerate(data["layers"]):
        width, following, edges = 2*depth+1, set(), 0
        terminal = width+2 >= maximum
        query_sum, odd_queries = 0, 0
        assert saved["depth"] == depth and saved["odd_core_width"] == width
        assert saved["complete"] and saved["processed_sources"] == len(frontier)
        assert saved["symbolic_states"] == len(frontier)
        assert saved["frontier_sha256"] == fingerprint(frontier)
        assert saved["terminal_centers_streamed"] == terminal
        ordered = list(frontier)
        chunk = max(1, (len(ordered)+4*workers-1)//(4*workers))
        tasks = [(ordered[i:i+chunk], width, maximum) for i in range(0, len(ordered), chunk)]
        outputs = map(reconstruct_partition, tasks) if len(ordered) < 1024 else pool.map(reconstruct_partition, tasks)
        processed = 0
        for targets, counts, n_edges, checksum, n_odd, n_sources in outputs:
            following.update(targets)
            accepted.update(counts)
            edges += n_edges
            query_sum = (query_sum+checksum) % (1 << 256)
            odd_queries += n_odd
            processed += n_sources
        assert processed == len(frontier)
        assert saved["symbolic_edges"] == edges
        assert saved["next_stored_states"] == len(following)
        assert saved["next_frontier_sha256"] == fingerprint(following)
        assert saved["terminal_odd_center_queries"] == odd_queries
        assert saved["terminal_query_multiset_digest"] == (f"{query_sum:064x}" if terminal else None)
        assert saved["cumulative_accepting_paths"] == sum(accepted.values())
        row = {"depth": depth, "states_rebuilt": len(frontier), "edges_rebuilt": edges,
               "next_states_rebuilt": len(following), "elapsed_seconds": monotonic()-started}
        layers.append(row)
        print(json.dumps(row), flush=True)
        frontier = following
    pool.shutdown()
    for base, width, parity in accepted:
        minimum[base] = min(minimum.get(base, width), width)
    recorded = Counter((r["integer_witness"]["base"], r["width"], r["center_parity"])
                       for r in data["accepting_paths"])
    assert accepted == recorded
    assert {str(b): w for b, w in sorted(minimum.items())} == data["observed_bases_and_shortest_saved_widths"]
    old = json.loads((ROOT/"results/parametric_core_layers_width15.json").read_text())
    assert {str(b): w for b, w in sorted(minimum.items()) if w <= 15} == old["isolated_bases_and_minimum_widths"]
    paths = audit_paths(data)
    sources = (INPUT, "scripts/validate_terminal_core_layers.py", "scripts/parametric_core_bases.py",
               "scripts/validate_parametric_core_layers.py", "scripts/validate_core_return_automaton.py",
               "results/parametric_core_layers_width15.json")
    result = {
        "status": "complete_streamed_centers_and_positive_paths_reconstructed",
        "maximum_core_width": maximum, "base_cutoff": None,
        "worker_processes": workers,
        "partition_method": "Disjoint chunks of every source frontier; union of target sets, sum of edge/center counters and multiset digests.",
        "terminal_odd_center_queries": data["layers"][-1]["terminal_odd_center_queries"],
        "layers": layers, "positive_paths": paths,
        "minimum_widths": dict(sorted(minimum.items())),
        "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
        "scope": "All saved preterminal frontiers and every terminal center reconstructed using the original exhaustive carry generator, with independent integer positive paths. No base sampling or terminal-state truncation is used.",
    }
    (ROOT/"results/terminal_core_layers_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "positive_paths": paths,
                      "minimum_widths": result["minimum_widths"]}), flush=True)


if __name__ == "__main__":
    main()
