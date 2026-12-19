"""Audit the lifting checkpoint while preserving all frozen evidence.

The two chronological overviews may evolve. Every other binding from
the arithmetic checkpoint must remain unchanged. This is a file and
formula integrity audit; mathematical validation is recorded separately.
"""

import argparse
import json
import subprocess

import audit_context_checkpoint as previous
import audit_structural_checkpoint as structural
import audit_parametric_checkpoint as parametric
import audit_arithmetic_checkpoint as arithmetic
from audit_constructive_checkpoint import NEW_ARTIFACTS as CONSTRUCTIVE_ARTIFACTS

ROOT = previous.ROOT
OUTPUT = "results/lifting_repository_audit.json"
NEW_ARTIFACTS = (
    "base27026_self_loop.json", "base27026_self_loop_validation.json",
    "base51326_self_loop.json", "base51326_self_loop_validation.json",
    "dyadic_core_sieve.json", "dyadic_core_sieve_validation.json",
    "dyadic_core_sieve_initial_exploration.json", "dyadic_core_sieve_exploration.json",
    "dyadic_core_sieve_review.json",
    "carry_pumping_remainder.json", "carry_pumping_remainder_validation.json",
    "complete_carry_pumping_catalogue.json",
    "binary_zero_buffer_certificate.json", "binary_zero_buffer_validation.json",
    "binary_zero_buffer_review.json",
)
SEPARATE_TARGETS = {
    ("binary_zero_buffer_validation.json", "certificate_sha256"):
        "results/binary_zero_buffer_certificate.json",
    ("binary_zero_buffer_validation.json", "validator_sha256"):
        "scripts/validate_binary_zero_buffer.py",
}


def additional_checks(audit, files):
    arithmetic.additional_checks(audit, files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    audit, files = previous.Audit(), previous.repository_files()
    audit.scan_files(files)
    previous.SEPARATE_TARGETS.update(structural.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(parametric.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(arithmetic.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(SEPARATE_TARGETS)
    old_names = previous.old_source_checks(audit)
    names = (old_names+list(previous.NEW_ARTIFACTS)+list(CONSTRUCTIVE_ARTIFACTS)
             +list(structural.NEW_ARTIFACTS)+list(parametric.NEW_ARTIFACTS)
             +list(arithmetic.NEW_ARTIFACTS)+list(NEW_ARTIFACTS))
    previous.current_bindings(audit, names)
    additional_checks(audit, files)
    previous.PREVIOUS = "results/arithmetic_checkpoint_verification.json"
    preservation = previous.previous_manifest_checks(audit)
    if preservation["bindings_checked"] != 500:
        audit.error("previous arithmetic manifest", "expected 500 frozen bindings", preservation)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT,
                          capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "lifting_repository_audit_passed" if not audit.errors else "lifting_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_arithmetic_manifest": preservation,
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
            "scripts/audit_arithmetic_checkpoint.py", "scripts/audit_lifting_checkpoint.py")},
        "count_scope": "Files present at audit time; the final lifting checkpoint manifest may be created afterward.",
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
