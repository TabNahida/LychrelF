"""Bind saved capped attempts and rerun the rejected local generalization.

This summary does not rerun or promote the incomplete discovery searches.
Their configurations and complete prefixes remain in separate artifacts.
"""

from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from scripts.validate_binary_mixed_pulses import scalar_pair
from scripts.validate_binary_three_clusters import gap_classification


def read(name):
    path = ROOT/"results"/name
    return json.loads(gzip.decompress(path.read_bytes()) if name.endswith(".gz") else path.read_bytes())


def rejected_local_generalization():
    records = []
    for width in range(3, 9):
        @lru_cache(None)
        def pair(state, first):
            return scalar_pair(width, state, first)

        states = {(x, y) for x in range(0, 1 << width, 2)
                  for y in range(1 << (width-1), 1 << width)}
        reachable = {target for state in states for first in (0, 1) for target in pair(state, first)}
        frontier = {target for state in reachable for target in pair(state, 1)}
        for _ in range(2):
            frontier = {target for state in frontier for target in pair(state, 0)}
        pending = list(frontier)
        while pending:
            for target in pair(pending.pop(), 0):
                if target not in frontier:
                    frontier.add(target)
                    pending.append(target)
        for _ in range(2):
            frontier = {target for state in frontier for target in pair(state, 1)}
        records.append({"width": width, "all_even_low_states": len(states),
                        "pair_image_states": len(reachable), "surviving_segment_endpoints": len(frontier)})
    assert [row["surviving_segment_endpoints"] for row in records] == [3, 6, 14, 14, 19, 18]
    return {"relation": "(A union D) D A^{>=2} D^2", "layers": records,
            "scope": "Nonempty local segment controls; no claim that these segments belong to an infinite trajectory. They do not supply an order-independent last-singleton gap theorem."}


def main():
    certificate = read("binary_three_cluster_certificate.json.gz")
    initial = read("binary_three_cluster_initial_probe.json.gz")
    assert initial["status"] == "cap_incomplete" and initial["unexpanded_frontier"]["width"] == 16
    assert initial["unexpanded_frontier"]["cap"] == "macro_edges"
    assert initial["layers"] == certificate["unrestricted_macro_prefix"]["layers"]
    product = read("binary_three_cluster_product_probe.json.gz")
    assert product["status"] == "cap_incomplete" and product["unexpanded_frontier"]["width"] == 20
    assert product["unexpanded_frontier"]["cap"] == "candidate_states"
    assert product["layers"][:13] == certificate["unrestricted_product_prefix"]["layers"]
    specialized = read("binary_three_cluster_specialized_probe.json.gz")
    assert specialized["macro_prefix"] == [1, 0, 1, 0, 1, 1]
    assert specialized["status"] == "cap_incomplete"
    assert specialized["unexpanded_frontier"]["width"] == 18
    assert specialized["unexpanded_frontier"]["cap"] == "macro_edges"
    exploratory_gaps = read("binary_three_cluster_gap_exploration.json")
    for layer, saved in zip(initial["layers"], exploratory_gaps["layers"]):
        checked = gap_classification(layer)
        assert checked["width"] == saved["width"]
        for phase, row in enumerate(checked["phases"]):
            old = saved["phase_statistics"][str(phase)]
            assert old["sources"] == row["sources"]
            assert old["gap1_edges"] == row["gap_one_edges"]
            assert old["gap_ge2_edges"] == row["gap_at_least_two_edges"]
    fixed = read("binary_three_cluster_fixed_gap_probe.json.gz")["runs"]
    assert [(r["double_gap"], r["status"]) for r in fixed] == [
        (4, "candidate_cap"), (5, "width_cap"), (6, "candidate_cap")]
    artifact_names = (
        "binary_three_cluster_initial_probe.json", "binary_three_cluster_initial_probe.json.gz",
        "binary_three_cluster_gap_exploration.json",
        "binary_three_cluster_specialized_probe.json", "binary_three_cluster_specialized_probe.json.gz",
        "binary_three_cluster_specialized_probe_source.txt",
        "binary_three_cluster_product_probe.json", "binary_three_cluster_product_probe.json.gz",
        "binary_three_cluster_fixed_gap_probe.json", "binary_three_cluster_fixed_gap_probe.json.gz",
        "binary_three_cluster_certificate.json.gz")
    sources = ("lychrelf/binary_mixed_pulses.py", "lychrelf/binary_three_cluster_lift.py",
               "lychrelf/binary_overflow_schedule.py", "lychrelf/exterior_block_lift.py",
               "scripts/validate_binary_mixed_pulses.py", "scripts/validate_binary_three_clusters.py",
               "scripts/summarize_binary_three_cluster_exploration.py", "docs/binary-three-cluster-normal-form.md")
    report = {
        "status": "capped_three_cluster_exploration_recorded_without_exclusion",
        "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
        "artifact_sha256": {"results/"+name: sha256((ROOT/"results"/name).read_bytes()).hexdigest()
                            for name in artifact_names},
        "initial_macro_frontier": initial["unexpanded_frontier"],
        "normalized_supermacro_frontier": specialized["unexpanded_frontier"],
        "sparse_product_frontier": product["unexpanded_frontier"],
        "checked_macro_prefix_layers": len(initial["layers"]),
        "checked_product_prefix_layers": 13,
        "checked_exploratory_gap_layers": len(exploratory_gaps["layers"]),
        "fixed_gap_controls": [{"double_gap": row["double_gap"], "status": row["status"],
                                "complete_width": row["layers"][-1]["width"],
                                "retained_states_at_complete_width": len(row["layers"][-1]["retained_indices"]),
                                "frontier": row["unexpanded_frontier"]} for row in fixed],
        "failed_local_generalization": rejected_local_generalization(),
        "historical_supermacro_source_scope": "A mechanical exploratory adaptation of the frozen macro generator. Its inherited docstrings describe the original generator; the inserted prefix [D,A,D,A,D,D] and explicit macro_prefix metadata specify the experiment. It is not imported by the theorem producer or validator.",
        "scope": "Preserve incomplete attempts separately, bind their bytes and sources, and check their shared theorem prefixes. Product widths 16-19 and selected fixed-gap runs are discovery evidence, not premises of the normal-form proof. No larger-width or arbitrary-cluster-count extrapolation is made.",
    }
    (ROOT/"results/binary_three_cluster_exploration.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({key: value for key, value in report.items()
                      if key not in ("source_sha256", "artifact_sha256")}, indent=2))


if __name__ == "__main__":
    main()
