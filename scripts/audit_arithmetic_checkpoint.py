"""Audit the arithmetic checkpoint while preserving all frozen evidence.

The two chronological overviews may evolve. Every other binding from
the parametric checkpoint must remain unchanged. This is a file and
formula integrity audit; mathematical validation is recorded separately.
"""

import argparse
from hashlib import sha256
import json
import subprocess
import sys

import audit_context_checkpoint as previous
import audit_structural_checkpoint as structural
import audit_parametric_checkpoint as parametric
from audit_constructive_checkpoint import NEW_ARTIFACTS as CONSTRUCTIVE_ARTIFACTS

ROOT = previous.ROOT
OUTPUT = "results/arithmetic_repository_audit.json"
NEW_ARTIFACTS = (
    "quotient_outer_family.json", "quotient_core_domain_exploration.json",
    "quotient_core_obstruction.json", "quotient_outer_family_validation.json",
    "quotient_outer_family_review.json",
    "binary_three_cluster_certificate.json.gz", "binary_three_cluster_summary.json",
    "binary_three_cluster_validation.json", "binary_three_cluster_exploration.json",
    "binary_three_cluster_initial_probe.json", "binary_three_cluster_initial_probe.json.gz",
    "binary_three_cluster_specialized_probe.json", "binary_three_cluster_specialized_probe.json.gz",
    "binary_three_cluster_product_probe.json", "binary_three_cluster_product_probe.json.gz",
    "binary_three_cluster_fixed_gap_probe.json", "binary_three_cluster_fixed_gap_probe.json.gz",
    "binary_three_cluster_gap_exploration.json",
    "width15_carry_pumping.json", "width15_carry_pumping_audit.json.gz",
    "width15_carry_pumping_validation.json",
    "width15_carry_pumping_review.json",
    "uniform_buffer_arithmetic.json", "uniform_buffer_arithmetic_exploration.json",
    "uniform_buffer_arithmetic_validation.json",
)
SEPARATE_TARGETS = {
    ("binary_three_cluster_validation.json", "certificate_sha256"):
        "results/binary_three_cluster_certificate.json.gz",
    ("binary_three_cluster_validation.json", "validator_sha256"):
        "scripts/validate_binary_three_clusters.py",
}


def additional_checks(audit, files):
    parametric.additional_checks(audit, files)
    sys.path.insert(0, str(ROOT))
    from lychrelf.uniform_buffer_arithmetic import period_one_problem

    name = "uniform_buffer_arithmetic_exploration.json"
    queries = audit.artifact(name)["period_one_queries"]
    if len(queries) != 12:
        audit.error(name, "expected twelve bounded formulas", len(queries))
    for i, query in enumerate(queries):
        parameters = query["buffer_period_constraint"]
        formula = period_one_problem(parameters["outer"], parameters["center_digit"])["smt2"]
        if sha256(formula.encode()).hexdigest() != query["formula_sha256"]:
            audit.error(name, i, "reconstructed formula hash mismatch")
        audit.text(name+f" reconstructed formula {i}", formula)
        audit.counts["reconstructed_formula_hash_checks"] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    audit, files = previous.Audit(), previous.repository_files()
    audit.scan_files(files)
    previous.SEPARATE_TARGETS.update(structural.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(parametric.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(SEPARATE_TARGETS)
    old_names = previous.old_source_checks(audit)
    names = (old_names+list(previous.NEW_ARTIFACTS)+list(CONSTRUCTIVE_ARTIFACTS)
             +list(structural.NEW_ARTIFACTS)+list(parametric.NEW_ARTIFACTS)
             +list(NEW_ARTIFACTS))
    previous.current_bindings(audit, names)
    additional_checks(audit, files)
    previous.PREVIOUS = "results/parametric_checkpoint_verification.json"
    preservation = previous.previous_manifest_checks(audit)
    if preservation["bindings_checked"] != 448:
        audit.error("previous parametric manifest", "expected 448 frozen bindings", preservation)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT,
                          capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "arithmetic_repository_audit_passed" if not audit.errors else "arithmetic_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_parametric_manifest": preservation,
        "current_implementation_sha256": {name: audit.digest(name) for name in implementation},
        "configuration_sha256": {name: audit.digest(name) for name in ("pyproject.toml", ".gitignore")},
        "new_artifacts_checked": list(NEW_ARTIFACTS),
        "binding_ledger": audit.bindings,
        "git_diff_check_passed": diff.returncode == 0,
        "legacy_whitespace_exceptions": audit.legacy_whitespace_exceptions,
        "errors": audit.errors,
        "scope": "File integrity, Python/JSON syntax, English-script/control/whitespace screening, local-link existence, reconstructed formula hashes, and preservation of all previous frozen bindings. Mathematical validation and tests are separate. Nested word/frontier hashes describe mathematical states; they are checked by mathematical validators, not treated as file bindings.",
        "audit_implementations_sha256": {name: audit.digest(name) for name in (
            "scripts/audit_context_checkpoint.py", "scripts/audit_constructive_checkpoint.py",
            "scripts/audit_structural_checkpoint.py", "scripts/audit_parametric_checkpoint.py",
            "scripts/audit_arithmetic_checkpoint.py")},
        "count_scope": "Files present at audit time; the final arithmetic checkpoint manifest may be created afterward.",
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
