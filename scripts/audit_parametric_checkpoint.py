"""Audit the parametric checkpoint without rewriting frozen evidence.

Replay earlier file bindings and the structural manifest, allowing only
the two chronological overviews to change. Mathematical validators and
the full test suite remain separate verification steps.
"""

import argparse
import json
import subprocess

import audit_context_checkpoint as previous
import audit_structural_checkpoint as structural
from audit_constructive_checkpoint import NEW_ARTIFACTS as CONSTRUCTIVE_ARTIFACTS

ROOT = previous.ROOT
OUTPUT = "results/parametric_repository_audit.json"
NEW_ARTIFACTS = (
    "parametric_core_bases_width11.json", "parametric_core_base_validation.json",
    "parametric_core_layers_width15.json", "parametric_core_layers_validation.json",
    "parametric_core_layers_review.json", "parametric_discovered_shell_family.json",
    "parametric_discovered_shell_validation.json",
    "base2906_carry_structure.json", "base2906_carry_structure_validation.json",
    "uniform_plateau_buffers.json", "uniform_plateau_buffers_discovery.json",
    "uniform_plateau_buffers_validation.json", "uniform_plateau_buffers_review.json",
    "binary_mixed_pulses.json.gz", "binary_mixed_pulses_summary.json",
    "binary_mixed_pulses_validation.json", "binary_mixed_pulse_review.json",
)
SEPARATE_TARGETS = {
    ("uniform_plateau_buffers_discovery.json", "formula_sha256"):
        "results/uniform_plateau_buffers_P11.smt2",
    ("binary_mixed_pulses_validation.json", "certificate_sha256"):
        "results/binary_mixed_pulses.json.gz",
    ("binary_mixed_pulses_validation.json", "validator_sha256"):
        "scripts/validate_binary_mixed_pulses.py",
}


def additional_checks(audit, files):
    """Preserve embedded formula checks and bind the new nested formula."""
    structural.additional_checks(audit, files)
    name = "uniform_plateau_buffers.json"
    witness = audit.artifact(name).get("small_witness", {})
    audit.bind(name, "small_witness/formula_sha256",
               "results/uniform_plateau_buffers_P11.smt2",
               witness.get("formula_sha256"), "additional_current_bindings")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true",
                        help="Run a preflight without writing the audit artifact.")
    args = parser.parse_args()
    audit, files = previous.Audit(), previous.repository_files()
    audit.scan_files(files)
    previous.SEPARATE_TARGETS.update(structural.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(SEPARATE_TARGETS)
    old_names = previous.old_source_checks(audit)
    names = (old_names+list(previous.NEW_ARTIFACTS)+list(CONSTRUCTIVE_ARTIFACTS)
             +list(structural.NEW_ARTIFACTS)+list(NEW_ARTIFACTS))
    previous.current_bindings(audit, names)
    additional_checks(audit, files)
    previous.PREVIOUS = "results/structural_checkpoint_verification.json"
    preservation = previous.previous_manifest_checks(audit)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT,
                          capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "parametric_repository_audit_passed" if not audit.errors else "parametric_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_structural_manifest": preservation,
        "current_implementation_sha256": {name: audit.digest(name) for name in implementation},
        "configuration_sha256": {name: audit.digest(name) for name in ("pyproject.toml", ".gitignore")},
        "new_artifacts_checked": list(NEW_ARTIFACTS),
        "binding_ledger": audit.bindings,
        "git_diff_check_passed": diff.returncode == 0,
        "legacy_whitespace_exceptions": audit.legacy_whitespace_exceptions,
        "errors": audit.errors,
        "scope": "File integrity, syntax, English-script/control/whitespace screening, local-link existence, embedded formula hashes, and preservation of all previous frozen bindings. Mathematical validation and tests are separate. Nested frontier digests describe reconstructed mathematical states and are checked by their mathematical validators, not treated as external file bindings here.",
        "audit_implementations_sha256": {
            name: audit.digest(name) for name in (
                "scripts/audit_context_checkpoint.py", "scripts/audit_constructive_checkpoint.py",
                "scripts/audit_structural_checkpoint.py", "scripts/audit_parametric_checkpoint.py")},
        "count_scope": "Files present at audit time; this report and the final parametric checkpoint manifest may be created afterward.",
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({key: value for key, value in report.items()
                      if key not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
