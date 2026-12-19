"""Search every core base through a bounded width after proved residue exclusions.

The frozen dyadic and modulo-three theorems remove impossible base classes.
Base 26 is retained as a separately proved exception with minimum width three.
All remaining bases are partitioned exactly into 68 progressions modulo 768.
Caps produce an explicit partial report, never a complete classification.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from time import monotonic

from parametric_core_bases import Domain, odd_domain, starts
from parametric_core_recurrence import transitions
from search_parametric_core_layers import Node, accepting_record, state_digest

ROOT = Path(__file__).resolve().parents[1]
SIEVE = "results/dyadic_core_sieve.json"


def residual_classes():
    data = json.loads((ROOT/SIEVE).read_text())
    profiles = data["profiles"]
    excluded = {r for r in range(2, 256, 4)
                if any(r % modulus == residue for residue, modulus in profiles)}
    assert len(excluded) == 30
    assert sorted(excluded) == data["excluded_residues_mod256_except_base26"]
    result = [r for r in range(2, 768, 4) if r % 256 not in excluded and r % 3 != 1]
    assert len(result) == 68 and 26 not in result
    assert data["positive_exception"] == {"base": 26, "digits_most_first": [6, 14, 7]}
    return result


def analyze(maximum_width=17, state_threshold=1000000, seconds=180):
    if type(maximum_width) is not int or maximum_width < 1:
        raise ValueError("positive integer maximum width required")
    residues = residual_classes()
    if type(state_threshold) is not int or state_threshold < 1 or seconds <= 0:
        raise ValueError("positive state and time thresholds required")
    frontier = {}
    for residue in residues:
        domain = Domain(residue, 768, residue)
        for state in starts():
            frontier[state, domain] = Node(state, domain)
    accepted, layers, cap = [], [], None
    started = monotonic()
    for depth in range((maximum_width+1)//2):
        width, following, edges, processed = 2*depth+1, {}, 0, 0
        for (state, domain), node in frontier.items():
            if len(following) >= state_threshold or monotonic()-started >= seconds:
                cap = "state_threshold" if len(following) >= state_threshold else "seconds"
                break
            record = accepting_record(node, odd_domain(state, domain), False)
            if record is not None:
                accepted.append(record)
            if width+1 <= maximum_width:
                for target, target_domain, low, high, even in transitions(state, domain):
                    edges += 1
                    target_node = Node(target, target_domain, node, high)
                    record = accepting_record(target_node, even, True)
                    if record is not None:
                        accepted.append(record)
                    following.setdefault((target, target_domain), target_node)
            processed += 1
        layer = {"depth": depth, "odd_core_width": width,
                 "symbolic_states": len(frontier), "processed_sources": processed,
                 "symbolic_edges": edges, "next_symbolic_states": len(following),
                 "frontier_sha256": state_digest(frontier),
                 "next_frontier_sha256": state_digest(following),
                 "complete": cap is None, "cumulative_accepting_paths": len(accepted),
                 "elapsed_seconds": monotonic()-started}
        layers.append(layer)
        print(json.dumps(layer), flush=True)
        if cap:
            break
        frontier = following
    observed = {26: 3} if maximum_width >= 3 else {}
    for record in accepted:
        base = record["integer_witness"]["base"]
        observed[base] = min(observed.get(base, record["width"]), record["width"])
    sources = ("scripts/search_sieved_core_layers.py", "scripts/search_parametric_core_layers.py",
               "scripts/parametric_core_bases.py", "scripts/parametric_core_recurrence.py", SIEVE,
               "results/dyadic_core_sieve_validation.json", "docs/dyadic-core-base-sieve.md",
               "docs/core-base-arithmetic.md", "results/parametric_core_layers_width15.json")
    return {
        "status": "sieved_all_base_bounded_width_classification" if cap is None else "sieved_width_search_incomplete",
        "maximum_core_width": maximum_width, "base_cutoff": None,
        "state_threshold": state_threshold, "seconds_limit": seconds, "cap": cap,
        "cap_semantics": "Checked before each atomic source expansion; partial layers prove no exclusion.",
        "residue_modulus": 768, "searched_residues": residues,
        "separate_exception": {"base": 26, "minimum_core_width": 3,
                               "digits_most_first": [6, 14, 7]},
        "layers": layers, "accepting_paths": accepted,
        "observed_bases_and_shortest_saved_widths": dict(sorted(observed.items())),
        "minimum_widths_proved": cap is None,
        "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
        "scope": "Every integer base at the requested bounded core width, conditional on complete layers and the frozen universal residue exclusions. Larger widths, other return lengths, and ordinary Lychrel families require separate evidence.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximum-width", type=int, default=17)
    parser.add_argument("--state-threshold", type=int, default=1000000)
    parser.add_argument("--seconds", type=float, default=180)
    parser.add_argument("--output", type=Path, default=ROOT/"results/sieved_core_layers_width17.json")
    args = parser.parse_args()
    data = analyze(args.maximum_width, args.state_threshold, args.seconds)
    args.output.write_text(json.dumps(data, indent=2)+"\n")
    print(json.dumps({"status": data["status"], "cap": data["cap"],
                      "bases": data["observed_bases_and_shortest_saved_widths"]}), flush=True)


if __name__ == "__main__":
    main()
