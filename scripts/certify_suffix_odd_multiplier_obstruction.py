"""Certify the exhaustive rational multiplier-route obstruction at seven edges."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.suffix_odd_multipliers import multiplier_coefficients, rational_multiplier_roots

CHECKPOINT = "results/guard_checkpoint_verification.json"
CHECKPOINT_SHA = "cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2"
OUTPUT = "results/suffix_odd_multiplier_obstruction.json"


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    checkpoint = json.loads((ROOT/CHECKPOINT).read_text())
    bindings = []
    for key in ("current_implementation_sha256", "auxiliary_sources_sha256", "configuration_sha256",
                "proof_documents_sha256", "artifacts_sha256"):
        bindings.extend(checkpoint[key].items())
    for key in ("test_summary", "repository_audit", "verification_script", "previous_checkpoint"):
        bindings.append((checkpoint[key], checkpoint[key+"_sha256"]))
    bindings.append((checkpoint["full_test_suite"]["log"], checkpoint["full_test_suite"]["log_sha256"]))
    prior = checkpoint["previous_checkpoint_preservation"]
    bindings.append((prior["manifest"], prior["manifest_sha256"]))
    assert len(bindings) == 864
    for path, expected in bindings:
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    support = json.loads(gzip.decompress((ROOT/"results/suffix_seven_support.json.gz").read_bytes()))
    split = json.loads((ROOT/"results/suffix_seven_split_columns.json").read_text())
    split_columns = {(row["parity"], row["d"]) for row in split["columns"]}
    roots, nonsplit_columns = [], {}
    for batch in support["batches"]:
        parity, (a, c) = batch["parity"], batch["baseline"][:2]
        shift = (2*a+8*c)//15
        columns = {d: (low, int(hx, 16)) for d, low, hx in batch["rows"]}
        for root in rational_multiplier_roots(7, parity):
            d = 4*root["r"]-shift
            low, bits = columns[d]
            row = dict(root, d=d, supported_forms=bits.bit_count())
            assert root["split"] == ((parity, d) in split_columns)
            if root["split"]:
                row["disposition"] = "already_excluded_split_column"
            else:
                C = [a+10*c+16*d, 9*a+26*c+64*d, 49*a+170*c+256*d]
                D = [-2*a-4*c+16*low, -18*a-52*c+64*low, 30*a-84*c+256*low]
                residues = [[C[n] % 3, D[n] % 3] for n in range(3)]
                assert root["multiplier"] == 3 and root["r"] % 3 == 0
                assert residues[root["index_residue"]] == [0, 1]
                row.update({"disposition": "already_forbidden_modulo_three_progression",
                            "initial_C_D_residues_mod3": residues})
                nonsplit_columns[parity, d] = bits.bit_count()
            roots.append(row)
    longer = [row for parity in ("odd", "even") for row in rational_multiplier_roots(9, parity)
              if row["multiplier"] == 5 and not row["split"]]
    counts = {"root_records": len(roots), "already_split_root_records": sum(row["split"] for row in roots),
              "nonsplit_root_records": sum(not row["split"] for row in roots),
              "nonsplit_columns": len(nonsplit_columns),
              "forms_in_affected_nonsplit_columns": sum(nonsplit_columns.values()),
              "odd_forms_in_affected_columns": sum(count for (parity, _), count in nonsplit_columns.items() if parity == "odd"),
              "even_forms_in_affected_columns": sum(count for (parity, _), count in nonsplit_columns.items() if parity == "even"),
              "newly_excluded_all_index_forms": 0,
              "remaining_unresolved_seven_edge_forms": split["counts"]["remaining_seven_edge_forms"]}
    assert (counts["root_records"], counts["already_split_root_records"], counts["nonsplit_columns"],
            counts["forms_in_affected_nonsplit_columns"]) == (44, 34, 10, 353578)
    sources = [CHECKPOINT, "results/suffix_seven_support.json.gz", "results/suffix_seven_support_validation.json",
               "results/suffix_seven_split_columns.json", "results/suffix_seven_split_columns_validation.json",
               "docs/suffix-odd-multiplier-obstruction.md", "lychrelf/suffix_odd_multipliers.py",
               "scripts/certify_suffix_odd_multiplier_obstruction.py", "tests/test_suffix_odd_multipliers.py"]
    report = {"status": "unshifted_rational_odd_multiplier_routes_redundant_through_length_eight",
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "preserved_non_overview_bindings": len(bindings),
              "theorem_scope": "All nonzero rational roots of every unshifted scalar odd Lucas multiplication polynomial at canonical lengths 2 through 8.",
              "seven_edge_denominator_budgets": {"odd": 12, "even": 11},
              "central_root_zero_covered_by_split_theorem_for_every_multiplier": True,
              "polynomial_coefficients": {str(ell): multiplier_coefficients(ell) for ell in range(3, 12, 2)},
              "seven_edge_roots": roots, "counts": counts,
              "length_nine_nonsplit_quintic_possibilities": longer,
              "length_nine_support_or_digit_feasibility_asserted": False,
              "all_possible_factorizations_classified": False,
              "all_nonsplit_seven_edge_forms_excluded": False,
              "divisor_targets_enumerated": 0, "new_modular_orbits_computed": 0,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "counts": counts}))


if __name__ == "__main__":
    main()
