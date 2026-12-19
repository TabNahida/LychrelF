"""Audit primitive conics, six-edge support, offset arithmetic, and flexible returns.

Earlier evidence remains frozen apart from README and the chronological
experiment log. Mathematical validation and the full test suite are separate.
"""

import argparse
import json
import subprocess

import audit_context_checkpoint as previous
import audit_structural_checkpoint as structural
import audit_parametric_checkpoint as parametric
import audit_arithmetic_checkpoint as arithmetic
import audit_lifting_checkpoint as lifting
import audit_excursion_checkpoint as excursion
import audit_acceleration_checkpoint as acceleration
import audit_obstruction_checkpoint as obstruction
import audit_nondegeneracy_checkpoint as nondegeneracy
import audit_sieve_checkpoint as sieve
import audit_frontier_checkpoint as frontier
from audit_constructive_checkpoint import NEW_ARTIFACTS as CONSTRUCTIVE_ARTIFACTS

ROOT = previous.ROOT
OUTPUT = "results/extension_repository_audit.json"
NEW_ARTIFACTS = (
    "suffix_primitive_conics.json", "suffix_primitive_conics_validation.json",
    "suffix_six_support.json.gz", "suffix_six_support_validation.json",
    "joint_offset_arithmetic.json", "joint_offset_arithmetic_validation.json",
    "binary_flexible_returns_certificate.json.gz", "binary_flexible_returns_validation.json",
)
SEPARATE_TARGETS = {
    ("binary_flexible_returns_validation.json", "certificate_sha256"):
        "results/binary_flexible_returns_certificate.json.gz",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    audit, files = previous.Audit(), previous.repository_files()
    audit.scan_files(files)
    for module in (structural, parametric, arithmetic, lifting, excursion, acceleration, obstruction, nondegeneracy, sieve, frontier):
        previous.SEPARATE_TARGETS.update(module.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(SEPARATE_TARGETS)
    names = previous.old_source_checks(audit)+list(previous.NEW_ARTIFACTS)+list(CONSTRUCTIVE_ARTIFACTS)
    for module in (structural, parametric, arithmetic, lifting, excursion, acceleration, obstruction, nondegeneracy, sieve, frontier):
        names += list(module.NEW_ARTIFACTS)
    previous.current_bindings(audit, names+list(NEW_ARTIFACTS))
    certificate = audit.artifact("binary_middle_recurrence_certificate.json")
    audit.mapping("binary_middle_recurrence_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_variable_returns_certificate.json")
    audit.mapping("binary_variable_returns_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_waiting_loops_certificate.json")
    audit.mapping("binary_waiting_loops_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_completed_returns_certificate.json")
    audit.mapping("binary_completed_returns_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_flexible_returns_certificate.json.gz")
    audit.mapping("binary_flexible_returns_certificate.json.gz", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    lifting.additional_checks(audit, files)
    excursion.seed_format_check(audit)
    previous.PREVIOUS = "results/frontier_checkpoint_verification.json"
    preservation = previous.previous_manifest_checks(audit)
    if preservation["bindings_checked"] != 735:
        audit.error("previous frontier manifest", "expected 735 frozen bindings", preservation)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT,
                          capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "extension_repository_audit_passed" if not audit.errors else "extension_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_frontier_manifest": preservation,
        "current_implementation_sha256": {name: audit.digest(name) for name in implementation},
        "configuration_sha256": {name: audit.digest(name) for name in ("pyproject.toml", ".gitignore")},
        "new_artifacts_checked": list(NEW_ARTIFACTS), "binding_ledger": audit.bindings,
        "git_diff_check_passed": diff.returncode == 0,
        "legacy_whitespace_exceptions": audit.legacy_whitespace_exceptions,
        "errors": audit.errors,
        "scope": "File integrity, Python/JSON syntax, English-script/control/whitespace screening, local links, reconstructed formula hashes, prior compressed seed format, and preservation of 735 frozen bindings. Mathematical proofs, independent validators, and tests remain separate evidence.",
        "audit_implementations_sha256": {name: audit.digest(name) for name in (
            "scripts/audit_context_checkpoint.py", "scripts/audit_constructive_checkpoint.py",
            "scripts/audit_structural_checkpoint.py", "scripts/audit_parametric_checkpoint.py",
            "scripts/audit_arithmetic_checkpoint.py", "scripts/audit_lifting_checkpoint.py",
            "scripts/audit_excursion_checkpoint.py", "scripts/audit_acceleration_checkpoint.py",
            "scripts/audit_obstruction_checkpoint.py", "scripts/audit_nondegeneracy_checkpoint.py", "scripts/audit_sieve_checkpoint.py", "scripts/audit_frontier_checkpoint.py", "scripts/audit_extension_checkpoint.py")},
        "count_scope": "Files present at audit time; the final extension manifest may be created afterward.",
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
