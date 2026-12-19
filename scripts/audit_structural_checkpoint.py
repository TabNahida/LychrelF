"""Audit the structural checkpoint without rewriting earlier evidence.

Preserve every frozen constructive-checkpoint binding except the two
chronological overviews. Mathematical validators and tests are separate.
"""

import argparse
from hashlib import sha256
import json
import subprocess

import audit_context_checkpoint as previous
from audit_constructive_checkpoint import NEW_ARTIFACTS as CONSTRUCTIVE_ARTIFACTS

ROOT = previous.ROOT
OUTPUT = "results/structural_repository_audit.json"
NEW_ARTIFACTS = (
    "bounded_core_smt_initial_exploration.json",
    "bounded_core_smt_followup_exploration.json",
    "bounded_core_smt_validation.json",
    "base2906_core_search.json", "base2906_shell_family.json",
    "base2906_shell_family_validation.json", "base2906_independent_review.json",
    "branch_core_codecs.json", "branch_core_codec_validation.json",
    "branch_core_codec_review.json",
    "binary_multi_extra_overflow.json.gz", "binary_multi_extra_overflow_summary.json",
    "binary_multi_extra_overflow_validation.json", "binary_multiple_overflow_review.json",
    "raw_plateau_history.json", "raw_plateau_history_exploration.json",
    "raw_plateau_history_validation.json",
)
SEPARATE_TARGETS = {
    ("branch_core_codec_validation.json", "certificate_sha256"): "results/branch_core_codecs.json",
    ("branch_core_codec_validation.json", "source_sha256"): "results/core_constructor_obstructions.json.gz",
    ("binary_multi_extra_overflow_validation.json", "certificate_sha256"): "results/binary_multi_extra_overflow.json.gz",
    ("binary_multi_extra_overflow_validation.json", "validator_sha256"): "scripts/validate_binary_multi_extra_overflow.py",
}


def additional_checks(audit, files):
    name = "binary_single_extra_overflow.json"
    small = audit.artifact(name)["small_case_validation"]
    audit.bind(name, "small_case_validation/certificate_sha256", small["certificate"],
               small["certificate_sha256"], "additional_current_bindings")
    name = "bounded_core_smt_queries.json.gz"
    rows = audit.artifact(name)
    if len(rows) != 8:
        audit.error(name, "expected eight saved formulas", len(rows))
    for i, row in enumerate(rows):
        actual = sha256(row["formula_source"].encode()).hexdigest()
        if row["formula_sha256"] != actual:
            audit.error(name, i, "embedded formula hash mismatch")
        audit.counts["embedded_source_hash_checks"] += 1
    name = "raw_plateau_history.json"
    witness = audit.artifact(name)["P12_witness"]
    audit.bind(name, "P12_witness/formula_sha256", "results/raw_plateau_history_P12.smt2",
               witness["formula_sha256"], "additional_current_bindings")
    for path in files:
        if path.suffix == ".smt2":
            audit.text(str(path.relative_to(ROOT)), path.read_text())
            audit.counts["smt2_text_files_checked"] += 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    audit, files = previous.Audit(), previous.repository_files()
    audit.scan_files(files)
    previous.SEPARATE_TARGETS.update(SEPARATE_TARGETS)
    old_names = previous.old_source_checks(audit)
    names = old_names+list(previous.NEW_ARTIFACTS)+list(CONSTRUCTIVE_ARTIFACTS)+list(NEW_ARTIFACTS)
    previous.current_bindings(audit, names)
    additional_checks(audit, files)
    previous.PREVIOUS = "results/constructive_checkpoint_verification.json"
    preservation = previous.previous_manifest_checks(audit)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT, capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "structural_repository_audit_passed" if not audit.errors else "structural_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_constructive_manifest": preservation,
        "current_implementation_sha256": {name: audit.digest(name) for name in implementation},
        "configuration_sha256": {name: audit.digest(name) for name in ("pyproject.toml", ".gitignore")},
        "binding_ledger": audit.bindings,
        "git_diff_check_passed": diff.returncode == 0,
        "legacy_whitespace_exceptions": audit.legacy_whitespace_exceptions,
        "errors": audit.errors,
        "scope": "File integrity, syntax, English-script/control/whitespace screening, local-link existence, embedded formula hashes, and preservation of all previous frozen bindings. Mathematical validation and tests are separate.",
        "audit_implementations_sha256": {
            name: audit.digest(name) for name in (
                "scripts/audit_context_checkpoint.py", "scripts/audit_constructive_checkpoint.py",
                "scripts/audit_structural_checkpoint.py")},
        "count_scope": "Files present at audit time; the final structural checkpoint manifest may be created afterward."
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
