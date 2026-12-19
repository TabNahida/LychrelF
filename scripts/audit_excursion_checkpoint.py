"""Audit the excursion checkpoint without rewriting earlier evidence.

Only README and the chronological experiment log may change among old
bindings. Mathematical proofs and full-suite checks remain separate.
"""

import argparse
import gzip
import json
import subprocess

import audit_context_checkpoint as previous
import audit_structural_checkpoint as structural
import audit_parametric_checkpoint as parametric
import audit_arithmetic_checkpoint as arithmetic
import audit_lifting_checkpoint as lifting
from audit_constructive_checkpoint import NEW_ARTIFACTS as CONSTRUCTIVE_ARTIFACTS

ROOT = previous.ROOT
OUTPUT = "results/excursion_repository_audit.json"
NEW_ARTIFACTS = (
    "sieved_core_layers_width17.json", "terminal_core_layers_width17.json",
    "terminal_core_layers_validation.json", "terminal_core_serial_validation_attempt.json",
    "terminal_core_centers_review.json",
    "base4073906_shell_family.json", "base4073906_shell_validation.json",
    "base4073906_shell_review.json",
    "mixed_carry_words.json", "mixed_carry_words_audit.json.gz",
    "mixed_carry_words_validation.json",
    "dyadic_hierarchy.json", "dyadic_hierarchy_validation.json", "dyadic_hierarchy_review.json",
    "binary_buffer_return_certificate.json", "binary_buffer_return_validation.json",
    "binary_buffer_return_review.json",
)
SEPARATE_TARGETS = {}
ARCHIVED_FILES = (
    "results/terminal_core_serial_validator_source.txt",
    "results/terminal_core_serial_validation.log",
    "results/base4073906_seed_digits.txt.gz",
)


def seed_format_check(audit):
    """Screen the compressed digit text without converting the giant integer."""
    name = "results/base4073906_seed_digits.txt.gz"
    count = 0
    try:
        with gzip.open(ROOT/name, "rb") as source:
            for count, line in enumerate(source, 1):
                if (not line.endswith(b"\n") or not line[:-1].isdigit()
                        or not 0 <= int(line) < 4073906):
                    audit.error(name, count, "invalid base digit line")
                    break
        if count != 1583958:
            audit.error(name, "unexpected seed digit count", count)
    except (OSError, ValueError) as error:
        audit.error(name, "cannot read seed digit archive", str(error))
    audit.counts["gzip_seed_digit_lines_checked"] = count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    audit, files = previous.Audit(), previous.repository_files()
    audit.scan_files(files)
    for module in (structural, parametric, arithmetic, lifting):
        previous.SEPARATE_TARGETS.update(module.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(SEPARATE_TARGETS)
    old_names = previous.old_source_checks(audit)
    names = (old_names+list(previous.NEW_ARTIFACTS)+list(CONSTRUCTIVE_ARTIFACTS)
             +list(structural.NEW_ARTIFACTS)+list(parametric.NEW_ARTIFACTS)
             +list(arithmetic.NEW_ARTIFACTS)+list(lifting.NEW_ARTIFACTS)
             +list(NEW_ARTIFACTS))
    previous.current_bindings(audit, names)
    lifting.additional_checks(audit, files)
    seed_format_check(audit)
    previous.PREVIOUS = "results/lifting_checkpoint_verification.json"
    preservation = previous.previous_manifest_checks(audit)
    if preservation["bindings_checked"] != 542:
        audit.error("previous lifting manifest", "expected 542 frozen bindings", preservation)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT,
                          capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "excursion_repository_audit_passed" if not audit.errors else "excursion_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_lifting_manifest": preservation,
        "current_implementation_sha256": {name: audit.digest(name) for name in implementation},
        "configuration_sha256": {name: audit.digest(name) for name in ("pyproject.toml", ".gitignore")},
        "archived_files_sha256": {name: audit.digest(name) for name in ARCHIVED_FILES},
        "new_artifacts_checked": list(NEW_ARTIFACTS),
        "binding_ledger": audit.bindings,
        "git_diff_check_passed": diff.returncode == 0,
        "legacy_whitespace_exceptions": audit.legacy_whitespace_exceptions,
        "errors": audit.errors,
        "scope": "File integrity, Python/JSON syntax, English-script/control/whitespace screening, local links, reconstructed formula hashes, compressed seed digit format, and preservation of 542 previous frozen bindings. Mathematical validation and tests are separate; word/frontier fingerprints are not file bindings.",
        "audit_implementations_sha256": {name: audit.digest(name) for name in (
            "scripts/audit_context_checkpoint.py", "scripts/audit_constructive_checkpoint.py",
            "scripts/audit_structural_checkpoint.py", "scripts/audit_parametric_checkpoint.py",
            "scripts/audit_arithmetic_checkpoint.py", "scripts/audit_lifting_checkpoint.py",
            "scripts/audit_excursion_checkpoint.py")},
        "count_scope": "Files present at audit time; the final excursion checkpoint manifest may be created afterward.",
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
