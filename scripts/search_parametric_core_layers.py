"""Classify bounded core widths over all bases using symbolic elimination.

One parent per identical state/domain suffices for existential acceptance.
Each completed breadth layer is summarized and every accepted path saved.
No finite base cutoff or SMT solver is used.
"""

import argparse
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path
import time

from parametric_core_bases import Domain, check_word, odd_domain, starts
from parametric_core_recurrence import transitions

ROOT = Path(__file__).resolve().parents[1]


def state_key(state, domain):
    return (state[0].record(), state[1].record(), list(state[2:]), domain.record())


def state_digest(frontier):
    digest = sha256()
    for encoded in sorted(json.dumps(state_key(s, d), separators=(",", ":")) for s, d in frontier):
        digest.update(encoded.encode()+b"\n")
    return digest.hexdigest()


@dataclass
class Node:
    state: tuple
    domain: Domain
    parent: object = None
    high: object = None


def accepting_record(node, domain, even):
    if domain is None:
        return None
    chain = []
    while node is not None:
        chain.append(node)
        node = node.parent
    chain.reverse()
    lows = [n.state[0] for n in chain]
    highs = [n.high for n in chain[1:]]
    word = highs+list(reversed(lows[:-1] if even else lows))
    assert domain.lower == domain.upper, "the base-rigidity theorem requires a singleton"
    base = domain.lower
    return {"width": len(word), "base_domain": domain.record(),
            "affine_digits_most_first": [d.record() for d in word],
            "center_parity": "even" if even else "odd",
            "symbolic_state_path": [
                {"low_digit": n.state[0].record(), "high_image_digit": n.state[1].record(),
                 "carries": list(n.state[2:])} for n in chain],
            "integer_witness": check_word(base, [d.value(base) for d in word])}


def analyze(maximum_width, state_cap=1000000):
    if type(maximum_width) is not int or maximum_width < 1:
        raise ValueError("positive maximum width required")
    frontier = {(s, Domain()): Node(s, Domain()) for s in starts()}
    accepted, layers = [], []
    started = time.monotonic()
    for depth in range((maximum_width+1)//2):
        width, following, edges = 2*depth+1, {}, 0
        for (state, domain), node in frontier.items():
            record = accepting_record(node, odd_domain(state, domain), False)
            if record is not None:
                accepted.append(record)
            if width+1 > maximum_width:
                continue
            for target, target_domain, low, high, even in transitions(state, domain):
                edges += 1
                target_node = Node(target, target_domain, node, high)
                record = accepting_record(target_node, even, True)
                if record is not None:
                    accepted.append(record)
                following.setdefault((target, target_domain), target_node)
                if len(following) > state_cap:
                    raise RuntimeError("symbolic state cap reached before completing the requested classification")
        layer = {"depth": depth, "odd_core_width": width, "symbolic_states": len(frontier),
                 "symbolic_edges": edges, "next_symbolic_states": len(following),
                 "frontier_sha256": state_digest(frontier),
                 "next_frontier_sha256": state_digest(following),
                 "cumulative_accepting_paths": len(accepted),
                 "elapsed_seconds": time.monotonic()-started}
        layers.append(layer)
        print(json.dumps(layer), flush=True)
        frontier = following
    minimum = {}
    for record in accepted:
        base = record["integer_witness"]["base"]
        minimum[base] = min(minimum.get(base, record["width"]), record["width"])
    sources = ("scripts/parametric_core_bases.py", "scripts/parametric_core_recurrence.py",
               "scripts/search_parametric_core_layers.py")
    return {"status": "exact_all_base_bounded_width_classification", "maximum_core_width": maximum_width,
            "base_cutoff": None, "state_cap": state_cap, "state_cap_reached": False,
            "base_class": "b == 2 modulo 4; other bases excluded by the prior theorem",
            "layers": layers, "accepting_paths": accepted,
            "isolated_bases_and_minimum_widths": dict(sorted(minimum.items())),
            "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
            "scope": "All integer bases and core widths at most the specified bound, for the exact four-half-step equation. Wider cores and other architectures are not classified."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximum-width", type=int, default=15)
    parser.add_argument("--state-cap", type=int, default=1000000)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    output = args.output or ROOT/f"results/parametric_core_layers_width{args.maximum_width}.json"
    data = analyze(args.maximum_width, args.state_cap)
    output.write_text(json.dumps(data, indent=2)+"\n")
    print(json.dumps({"output": str(output), "minimum_widths": data["isolated_bases_and_minimum_widths"]}))


if __name__ == "__main__":
    main()
