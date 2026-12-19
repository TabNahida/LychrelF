"""Build complete critical-prefix certificates after sound branch pruning."""

import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.raw_plateau_acceptance import DEAD, PrunedRawPlateauImage
from lychrelf.raw_plateau_images import critical_prefix_graph
from probe_raw_plateau_carry_depth import InternedStates


def main():
    pool, graphs, summaries = InternedStates(), [], []
    for base, depth in ((14, 6), (1634, 6), (1634, 11)):
        language = PrunedRawPlateauImage(base, depth)
        graph = critical_prefix_graph(language, maximum_states=50000, maximum_seconds=30)
        row = {**graph["summary"], "recursive_reduction_queries": len(language.reduction_records),
               "queries_proving_empty": sum(result is DEAD for result in language.reduction_records.values())}
        summaries.append(row)
        graphs.append({"summary": graph["summary"],
                       "state_nodes": [pool.add(state) for state in graph["states"]],
                       "initial_states": graph["initial_states"],
                       "edges": [graph["edges"].get(i) for i in range(len(graph["states"]))]})
        print(json.dumps(row), flush=True)
    certificate = {"schema": 1, "encoding": "topological-interned-tuples-and-frozensets-v1",
                   "recognizer": "raw-plateau-delayed-branch-pruning-v1",
                   "nodes": pool.nodes, "graphs": graphs}
    target = ROOT/"results/raw_plateau_acceptance_certificates.json.gz"
    payload = (json.dumps(certificate, separators=(",", ":"))+"\n").encode()
    target.write_bytes(gzip.compress(payload, mtime=0))
    sources = ("lychrelf/raw_plateau_acceptance.py", "lychrelf/raw_plateau_images.py",
               "lychrelf/repeated_core_images.py", "lychrelf/core_exact_image.py",
               "lychrelf/core_image_language.py", "scripts/probe_raw_plateau_acceptance.py",
               "scripts/probe_raw_plateau_carry_depth.py", "results/raw_plateau_carry_depth.json",
               "results/raw_plateau_carry_depth_validation.json")
    primary = summaries[1]
    certified = primary["complete"] and primary.get("acyclic", False)
    deeper = summaries[2]
    deeper_certified = deeper["complete"] and deeper.get("acyclic", False)
    result = {
        "schema": 1,
        "status": "complete_pruned_critical_graphs" if all(row["complete"] for row in summaries)
                  else "incomplete_pruned_critical_exploration",
        "scope": "Exact suffix-language preservation by sound recursive branch removal; this is not a complete coaccessibility algorithm.",
        "certificate": str(target.relative_to(ROOT)),
        "certificate_sha256": hashlib.sha256(target.read_bytes()).hexdigest(),
        "sources_sha256": {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
        "interned_nodes": len(pool.nodes), "uncompressed_certificate_bytes": len(payload),
        "graphs": summaries,
        "base1634_six_image_bound": primary.get("first_decisive_inner_depth_bound") if certified else None,
        "base1634_all_critical_compressed_width_bound": 2*primary["maximum_critical_edges"]+4
            if certified else None,
        "base1634_eleven_image_bound": deeper.get("first_decisive_inner_depth_bound")
            if deeper_certified else None,
        "base1634_eleven_image_all_critical_compressed_width_bound": 2*deeper["maximum_critical_edges"]+4
            if deeper_certified else None,
        "theorem_scope": "Stable compressed endpoints (1630,1) in the base-1634 six-consecutive-raw-plateau-image language; a first noncritical inner sum, if present, has depth at most the certified bound. Entirely critical interiors have drive zero. No infinite continuation or depth-two invariant is claimed.",
        "trajectory_steps_added": 0, "existing_base1634_map_cap": 8190,
        "deeper_seed_applicability": "F_b(01)=021 supplies one extra predecessor. A continuing Q_b(1) state at t>=10 has eleven raw plateau predecessors; the stronger bound applies when its compressed endpoints are (1630,1).",
        "exploratory_limits": [
            {"experiment": "unpruned_arbitrary_suffix_bfs_after_two_critical_edges",
             "complete": False, "time_cap_seconds": 20,
             "initial_states": 6, "first_layer_successors": 9828,
             "second_layer_sources_expanded": 798, "second_layer_successors_discovered": 1302338,
             "candidate_pair_transitions_checked": 2626668,
             "inference": "No coaccessibility or emptiness conclusion."},
            {"experiment": "unpruned_random_suffix_walks", "complete": False,
             "random_seed": 163406, "time_cap_seconds": 30, "walks_started": 8117,
             "surviving_pair_steps": 15729, "candidate_pairs_tried": 732398,
             "accepted_witnesses": 0, "inference": "No absence conclusion."},
            {"experiment": "pruned_tail_arbitrary_suffix_bfs", "complete": False,
             "time_cap_seconds": 30, "state_cap": 10000,
             "states_discovered": 11105, "states_expanded": 13, "edges": 11101,
             "stop_reason": "state_cap_after_complete_expansion",
             "inference": "No full coaccessibility classification."},
            {"experiment": "pruned_random_suffix_walks", "complete": False,
             "random_seed": 1634061, "time_cap_seconds": 25, "walks_started": 354,
             "surviving_pair_steps": 1106, "candidate_pairs_tried": 434306,
             "accepted_witnesses": 0, "inference": "No absence conclusion."},
            {"experiment": "stronger_one_extra_pair_survival_inside_each_recursive_obligation",
             "complete": False, "time_cap_seconds": 25,
             "recursive_reduction_queries_at_stop": 76700,
             "original_critical_states_processed": 16,
             "inference": "A more expensive necessary condition; no complete stronger graph certificate."}]}
    (ROOT/"results/raw_plateau_acceptance.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"interned_nodes": len(pool.nodes), "compressed_bytes": target.stat().st_size}))


if __name__ == "__main__":
    main()
