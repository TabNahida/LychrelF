"""Certify finite critical-prefix graphs for consecutive raw plateau images.

This explores image languages, not any new trajectory steps. Nested folded
states are interned into a shared topological object DAG to avoid duplicating
the same predecessor subsets at every state and predecessor depth.
"""

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.raw_plateau_images import (
    critical_prefix_graph, one_predecessor_family, raw_plateau_language,
)


class InternedStates:
    def __init__(self):
        self.nodes, self.indices = [], {}

    def add(self, value):
        if value in self.indices:
            return self.indices[value]
        if value is None:
            node = ["n"]
        elif type(value) is int:
            node = ["i", value]
        elif isinstance(value, tuple):
            node = ["t", [self.add(child) for child in value]]
        elif isinstance(value, frozenset):
            node = ["s", sorted(self.add(child) for child in value)]
        else:
            raise TypeError(type(value))
        index = len(self.nodes)
        self.indices[value] = index
        self.nodes.append(node)
        return index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximum-states", type=int, default=50000)
    parser.add_argument("--maximum-seconds", type=float, default=30)
    args = parser.parse_args()
    pool, graphs, summaries = InternedStates(), [], []
    for base in (14, 1634):
        for depth in range(1, 7):
            graph = critical_prefix_graph(raw_plateau_language(base, depth),
                                          maximum_states=args.maximum_states,
                                          maximum_seconds=args.maximum_seconds)
            summaries.append(graph["summary"])
            graphs.append({"summary": graph["summary"],
                           "state_nodes": [pool.add(state) for state in graph["states"]],
                           "initial_states": graph["initial_states"],
                           "edges": [graph["edges"].get(i) for i in range(len(graph["states"]))]})
            print(json.dumps(graph["summary"]), flush=True)
    certificate = {"schema": 1,
                   "encoding": "topological-interned-tuples-and-frozensets-v1",
                   "nodes": pool.nodes, "graphs": graphs}
    certificate_path = ROOT/"results/raw_plateau_carry_depth_certificates.json.gz"
    payload = (json.dumps(certificate, separators=(",", ":"))+"\n").encode()
    certificate_path.write_bytes(gzip.compress(payload, mtime=0))
    examples = []
    for base in (6, 14, 1634):
        for repetitions in (0, 1, 4):
            for drive in (0, 1):
                predecessor, current = one_predecessor_family(base, repetitions, drive)
                examples.append({"base": base, "repetitions": repetitions, "drive": drive,
                                 "first_decisive_inner_depth": 2*repetitions+1,
                                 "predecessor_least_first": predecessor,
                                 "current_least_first": current})
    primary = next(s for s in summaries if s["base"] == 1634 and s["raw_predecessor_depth"] == 6)
    certified = primary["complete"] and primary.get("acyclic", False)
    sources = ("lychrelf/raw_plateau_images.py", "lychrelf/repeated_core_images.py",
               "lychrelf/core_exact_image.py", "lychrelf/core_image_language.py",
               "scripts/probe_raw_plateau_carry_depth.py")
    summary = {
        "schema": 1,
        "status": "complete_critical_prefix_graphs" if all(s["complete"] for s in summaries)
                  else "incomplete_graph_exploration",
        "scope": "Raw consecutive last-digit-one images; no padding saturation and no new orbit steps.",
        "sources_sha256": {path: hashlib.sha256((ROOT/path).read_bytes()).hexdigest() for path in sources},
        "certificate": str(certificate_path.relative_to(ROOT)),
        "certificate_sha256": hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
        "interned_state_nodes": len(pool.nodes),
        "uncompressed_certificate_bytes": len(payload),
        "graphs": summaries,
        "base1634_depth6": primary,
        "decision_depth_convention": "After the initial two folded W pairs, each graph edge imposes one inner V sum s_i=b-1, starting at i=1. A following pair or center can decide at the next depth. An entirely critical interior has no noncritical decisive depth and defaults to drive zero.",
        "theorem_scope": (
            "At base 1634, stable compressed endpoints (b-4,1) in the six-consecutive-raw-plateau-image language have first noncritical inner depth at most "
            +str(primary["first_decisive_inner_depth_bound"])
            +", if such a depth exists; short all-critical interiors have drive zero. This is not an infinite-continuation theorem or an autonomous finite-state update rule."
            if certified else "No finite carry-depth theorem is certified by this run: the primary graph is incomplete or cyclic."),
        "seed_applicability": "F_b(01)=021. A Q_b(1)=021 orbit state at input step t>=5 has six raw plateau predecessors whenever the entire prefix has remained last-digit-one. The bound applies to such states only while their compressed endpoints are (b-4,1).",
        "trajectory_steps_added": 0,
        "base1634_existing_map_cap": 8190,
        "one_predecessor_family": {
            "scope": "Every even base b>=6, repetitions k>=0, and drive d in {0,1}; not claimed seed-reachable or in the six-image language.",
            "predecessor_width": "6+4k", "current_width": "7+4k",
            "first_decisive_inner_depth": "2k+1", "examples": examples},
        "limitations": [
            "The graphs are untrimmed prefix graphs; some states may have no accepted finite completion.",
            "Acyclicity proves an all-width bound but does not prove the observed reachable depth-two bound.",
            "Raw predecessor-depth refinements are not a proof that the sequence of image languages stabilizes.",
            "The actual base-1634 trajectory remains unresolved at the existing 8190-map cap."]}
    (ROOT/"results/raw_plateau_carry_depth.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps({"certificate_nodes": len(pool.nodes),
                      "uncompressed_certificate_bytes": len(payload),
                      "compressed_certificate_bytes": certificate_path.stat().st_size}))


if __name__ == "__main__":
    main()
