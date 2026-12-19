"""Classify all bases through a core width by streaming the final centers.

The final target layer has no successors relevant to the requested width.
Its even and odd centers can therefore be checked immediately, without
storing that layer. Earlier layers retain the exact state/domain quotient.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from time import monotonic

from parametric_core_bases import Domain, odd_domain, starts
from parametric_core_recurrence import transitions
from search_parametric_core_layers import Node, accepting_record, state_digest, state_key

ROOT = Path(__file__).resolve().parents[1]
HASH_MODULUS = 1 << 256


def terminal_query_record(source, domain, target, target_domain, high, even, odd):
    return [state_key(source, domain), state_key(target, target_domain), high.record(),
            even.record() if even else None, odd.record() if odd else None]


def analyze(maximum_width=17, state_threshold=1000000, seconds=180):
    if type(maximum_width) is not int or maximum_width < 1:
        raise ValueError("positive integer maximum width required")
    if type(state_threshold) is not int or state_threshold < 1 or seconds <= 0:
        raise ValueError("positive state and time thresholds required")
    frontier = {(s, Domain()): Node(s, Domain()) for s in starts()}
    accepted, layers, cap = [], [], None
    started = monotonic()
    for depth in range((maximum_width+1)//2):
        width, following, edges, processed = 2*depth+1, {}, 0, 0
        terminal = width+2 >= maximum_width
        terminal_sum, terminal_odd_queries = 0, 0
        for (state, domain), node in frontier.items():
            if len(following) >= state_threshold or monotonic()-started >= seconds:
                cap = "state_threshold" if len(following) >= state_threshold else "seconds"
                break
            record = accepting_record(node, odd_domain(state, domain), False)
            if record is not None:
                accepted.append(record)
            if width+1 <= maximum_width:
                for target, td, low, high, even in transitions(state, domain):
                    edges += 1
                    target_node = Node(target, td, node, high)
                    record = accepting_record(target_node, even, True)
                    if record is not None:
                        accepted.append(record)
                    odd = None
                    if terminal:
                        if width+2 <= maximum_width:
                            odd = odd_domain(target, td)
                            terminal_odd_queries += 1
                            record = accepting_record(target_node, odd, False)
                            if record is not None:
                                accepted.append(record)
                        encoded = json.dumps(terminal_query_record(
                            state, domain, target, td, high, even, odd), separators=(",", ":"))
                        terminal_sum = (terminal_sum+int.from_bytes(sha256(encoded.encode()).digest(), "big")) % HASH_MODULUS
                    else:
                        following.setdefault((target, td), target_node)
            processed += 1
        layer = {"depth": depth, "odd_core_width": width,
                 "symbolic_states": len(frontier), "processed_sources": processed,
                 "symbolic_edges": edges, "next_stored_states": len(following),
                 "frontier_sha256": state_digest(frontier),
                 "next_frontier_sha256": state_digest(following),
                 "terminal_centers_streamed": terminal,
                 "terminal_odd_center_queries": terminal_odd_queries,
                 "terminal_query_multiset_digest": f"{terminal_sum:064x}" if terminal else None,
                 "complete": cap is None, "cumulative_accepting_paths": len(accepted),
                 "elapsed_seconds": monotonic()-started}
        layers.append(layer)
        print(json.dumps(layer), flush=True)
        if cap or terminal:
            break
        frontier = following
    observed = {}
    for record in accepted:
        base = record["integer_witness"]["base"]
        observed[base] = min(observed.get(base, record["width"]), record["width"])
    sources = ("scripts/search_terminal_core_layers.py", "scripts/search_parametric_core_layers.py",
               "scripts/parametric_core_bases.py", "scripts/parametric_core_recurrence.py",
               "docs/core-base-arithmetic.md", "results/parametric_core_layers_width15.json")
    return {
        "status": "terminal_stream_all_base_bounded_width_classification" if cap is None else "terminal_stream_search_incomplete",
        "maximum_core_width": maximum_width, "base_cutoff": None,
        "state_threshold": state_threshold, "seconds_limit": seconds, "cap": cap,
        "cap_semantics": "Next-frontier storage and time checked before each atomic source expansion. Terminal targets are tested but not stored; incomplete layers give no exclusion.",
        "terminal_digest_semantics": "Sum modulo2^256 of SHA256 of each exact source/target/domain/high/center record, with the separate edge count; a multiset audit, not a mathematical proof by hashing.",
        "layers": layers, "accepting_paths": accepted,
        "observed_bases_and_shortest_saved_widths": dict(sorted(observed.items())),
        "minimum_widths_proved": cap is None,
        "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
        "scope": "Every integer base through the requested core width for the specified four-half-step return. Terminal states have no further required successor, so testing their centers immediately preserves existence. Larger widths and ordinary Lychrel constructions require separate evidence.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximum-width", type=int, default=17)
    parser.add_argument("--state-threshold", type=int, default=1000000)
    parser.add_argument("--seconds", type=float, default=180)
    parser.add_argument("--output", type=Path, default=ROOT/"results/terminal_core_layers_width17.json")
    args = parser.parse_args()
    data = analyze(args.maximum_width, args.state_threshold, args.seconds)
    args.output.write_text(json.dumps(data, indent=2)+"\n")
    print(json.dumps({"status": data["status"], "cap": data["cap"],
                      "bases": data["observed_bases_and_shortest_saved_widths"]}), flush=True)


if __name__ == "__main__":
    main()
