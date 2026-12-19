"""Audit the constructive checkpoint while preserving the context checkpoint.

Reuse the existing file, link, and hash checks without invoking its writer.
Only README.md and docs/experiments.md are allowed to change from the
previous manifest. Mathematical validators and tests are separate.
"""

import argparse
import json
import subprocess

import audit_context_checkpoint as previous

ROOT = previous.ROOT
OUTPUT = "results/constructive_repository_audit.json"
NEW_ARTIFACTS = (
    "quantitative_core_base_bounds.json", "quantitative_core_base_bound_validation.json",
    "core_base_bound_review.json", "base146_core_codec.json",
    "base146_core_codec_validation.json", "base146_core_codec_review.json",
    "raw_plateau_completion.json", "raw_plateau_completion_validation.json",
    "raw_plateau_completion_exploration.json", "raw_plateau_completion_review.json",
    "binary_single_extra_overflow.json", "binary_single_extra_overflow_review.json",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    audit = previous.Audit()
    files = previous.repository_files()
    audit.scan_files(files)
    old_names = previous.old_source_checks(audit)
    previous.current_bindings(audit, old_names+list(previous.NEW_ARTIFACTS)+list(NEW_ARTIFACTS))
    name = "binary_single_extra_overflow.json"
    small = audit.artifact(name)["small_case_validation"]
    audit.bind(name, "small_case_validation/certificate_sha256", small["certificate"],
               small["certificate_sha256"], "additional_current_bindings")
    previous.PREVIOUS = "results/context_checkpoint_verification.json"
    preservation = previous.previous_manifest_checks(audit)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT, capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "constructive_repository_audit_passed" if not audit.errors else "constructive_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_context_manifest": preservation,
        "current_implementation_sha256": {name: audit.digest(name) for name in implementation},
        "configuration_sha256": {name: audit.digest(name) for name in ("pyproject.toml", ".gitignore")},
        "binding_ledger": audit.bindings,
        "git_diff_check_passed": diff.returncode == 0,
        "legacy_whitespace_exceptions": audit.legacy_whitespace_exceptions,
        "errors": audit.errors,
        "scope": "File integrity, syntax, English-script/control/whitespace screening, local-link existence, and preservation of all previous frozen bindings. Mathematical validation and tests are separate.",
        "audit_implementation": "scripts/audit_context_checkpoint.py",
        "audit_implementation_sha256": audit.digest("scripts/audit_context_checkpoint.py"),
        "count_scope": "Files present at audit time; the final constructive checkpoint manifest may be created afterward."
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
