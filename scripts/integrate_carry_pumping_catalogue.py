"""Bind the complete all-repetition classification without rewriting history.

This checks the disjoint template inventory and proof dependency bindings.
The separate mathematical validators establish each component theorem.
"""

from collections import Counter
from hashlib import sha256
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    path = ROOT/name
    return json.loads(gzip.decompress(path.read_bytes()) if name.endswith(".gz") else path.read_text())


def key(row):
    return row["source_row"], row["insertion_depth"], row["cycle_index"]


def main():
    old = read("results/width15_carry_pumping.json")
    raw = read("results/width15_carry_pumping_audit.json.gz")
    source = read("results/parametric_core_layers_width15.json")
    pending = {key(r): r for r in old["unresolved_templates"]}
    assert len(pending) == 15
    groups = {
        "base27026": read("results/base27026_self_loop.json")["resolved_templates"],
        "base51326": [pending[(179, 7, 1023)]],
        "base2_and_1106": read("results/carry_pumping_remainder.json")["resolved_saved_templates"],
    }
    special = groups["base51326"][0]
    expected_prefix = [s["carries"] for s in source["accepting_paths"][179]["symbolic_state_path"]]
    assert special["prefix"] == ["".join(map(str, bits)) for bits in expected_prefix]
    assert special["loop"] == ["11110011"] and special["suffix"] == []
    assert special["parity"] == "odd" and special["original_base"] == 51326
    recurrence = read("results/base51326_self_loop.json")["recurrence"]
    assert recurrence["initial_C"] == [-1, 56727] and recurrence["initial_D"] == [51326, 849838]
    updated = {}
    for label, rows in groups.items():
        for row in rows:
            identity = key(row)
            assert identity in pending and identity not in updated and row == pending[identity]
            updated[identity] = label
    assert set(updated) == set(pending)
    statuses, templates = Counter(), set()
    for ri, depth, ci, status, cutoff, accepted, algebra_id in raw["outcomes"]:
        identity = ri, depth, ci
        assert identity not in templates
        templates.add(identity); statuses[status] += 1
        if status == "repetition_budget":
            assert identity in updated and algebra_id == pending[identity]["algebra_id"]
            assert accepted == pending[identity]["accepted"]
        else:
            assert identity not in updated
            assert status in ("actual_state_loop", "failed_prefix", "norm_proves_only_zero_repetitions")
        if status != "actual_state_loop":
            base = source["accepting_paths"][ri]["base_domain"]["minimum_base"]
            assert accepted == [[0, base]]
    assert dict(statuses) == old["proved_and_unresolved_status_counts"]
    assert len(templates) == old["template_count"] == 245322
    assert statuses == Counter(actual_state_loop=369, failed_prefix=244900,
                               norm_proves_only_zero_repetitions=38, repetition_budget=15)
    dependencies = [
        "results/width15_carry_pumping.json", "results/width15_carry_pumping_audit.json.gz",
        "results/width15_carry_pumping_validation.json", "results/width15_carry_pumping_review.json",
        "results/parametric_core_layers_width15.json",
        "results/base27026_self_loop.json", "results/base27026_self_loop_validation.json",
        "results/base51326_self_loop.json", "results/base51326_self_loop_validation.json",
        "results/carry_pumping_remainder.json", "results/carry_pumping_remainder_validation.json",
        "docs/complete-carry-pumping-catalogue.md", "scripts/integrate_carry_pumping_catalogue.py",
    ]
    # Recheck direct source bindings of every component, without invoking writers.
    checked = 0
    for name in dependencies:
        if not name.endswith(".json"):
            continue
        data = read(name)
        for field, values in data.items():
            if field.endswith("sha256") and isinstance(values, dict):
                for path, expected in values.items():
                    assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
                    checked += 1
    report = {
        "status": "complete_all_repetition_controlled_catalogue_classification",
        "template_count": len(templates), "original_base_at_every_repetition": 369,
        "original_base_only_at_zero_repetitions": 244953, "unresolved_templates": 0,
        "historical_status_counts": dict(statuses),
        "new_proof_partition": {label: [list(key(row)) for row in rows] for label, rows in groups.items()},
        "all_historical_template_identities_checked": len(templates),
        "component_source_bindings_checked": checked,
        "sources_and_artifacts_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in dependencies},
        "conclusion": "No controlled template generates a different accepting base at any repetition count.",
        "scope": "One chosen simple carry cycle repeated at one position of a frozen accepting path, with its original suffix. Arbitrary mixed/nested excursions, other prefixes, and unrestricted carry paths remain open. Component mathematical validators remain separate from this inventory integration.",
    }
    (ROOT/"results/complete_carry_pumping_catalogue.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: report[k] for k in ("status", "template_count", "original_base_at_every_repetition",
                                            "original_base_only_at_zero_repetitions", "unresolved_templates")}))


if __name__ == "__main__":
    main()
